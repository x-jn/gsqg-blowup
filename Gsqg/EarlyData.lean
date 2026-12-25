module

public import Gsqg.EarlyStability
public import Gsqg.EarlyGraph
public import Gsqg.ExteriorPotential
public import Gsqg.ExteriorJets
public import Gsqg.ClockContinuity

@[expose] public section

/-!
# The physical data for §5.11, Steps 1 and 5

On a fixed strip the Gevrey cutoff has finite order and compact
frequency support. We first prove continuity of the synthesized
exterior velocity in the natural jet topology. The rough field is
only evaluated on separated bands. Its product with the early
cutoff extends continuously across the intervening region.
-/

noncomputable section
open Set Filter MeasureTheory Topology
namespace Gsqg.EarlyData

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
  {α D B C d R M γ c₁ L : ℝ}

section Smooth
open ExteriorSmooth
variable {N j : ℕ} {Ξ : ℝ} {χ : ℝ → ℝ} {G : P → Jets}

private theorem integral_compact {F : P → ℝ → ℂ} {b : ℝ → ℝ}
    (h : Continuous F.uncurry) (hb : Integrable b) (hm : ∀ p ξ, ‖F p ξ‖ ≤ b ξ) :
    Continuous (fun p => ∫ ξ, F p ξ) := by
  refine continuous_of_dominated (F := F) ?_ (fun p => Eventually.of_forall (hm p)) hb ?_
  · intro p
    exact (h.comp ((continuous_const (y := p)).prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards with ξ
    exact h.comp (show Continuous (fun p : P => (p,ξ)) from continuous_id.prodMk continuous_const)

theorem synthesis {g : P → ℝ → ℂ} {x : P → ℝ}
    (hχ : Cut Ξ χ) (hx : Continuous x)
    (hg : Continuous (fun p : P × ℝ => hat (g p.1) p.2))
    {A : ℝ} (hb : ∀ p ξ, ‖hat (g p) ξ‖ ≤ A) :
    Continuous (fun p => low χ (g p) (x p)) := by
  let F (p : P) (ξ : ℝ) := wave (x p) ξ * cutHat χ (g p) ξ
  have hF : Continuous F.uncurry := by
    have hw : Continuous (fun p : P × ℝ => wave (x p.1) p.2) := by unfold wave; fun_prop
    exact hw.mul ((hχ.continuous.comp continuous_snd).ofReal.mul hg)
  let I := Icc (-(2*Ξ)) (2*Ξ)
  have hi : Integrable (I.indicator (fun _ => A)) :=
    (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc
  refine integral_compact hF hi ?_
  intro p ξ
  by_cases hξ : ξ ∈ I
  · rw [indicator_of_mem hξ]
    simp only [norm_mul,norm_wave,one_mul]
    exact (hχ.norm_le _ _).trans (hb p ξ)
  · have he : 2*Ξ ≤ |ξ| := le_of_not_gt fun h => hξ (abs_le.mp h.le)
    simp [cutHat,hχ.outside ξ he,hξ]

omit [FirstCountableTopology P] in
theorem family_bound (hG : Family C B d R N G) (hj : j ≤ N) {n : ℕ} (hn : n ≤ 1)
    (p : P) (ξ : ℝ) :
    ‖hat (iteratedDeriv n (G p j)) ξ‖ ≤ 2*R*C*B*ratio C d N^(j+n) := by
  have h := hG.data p
  have hN := h.size
  rw [(h.slice j hj).moment,norm_mul,norm_pow,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs]
  exact (h.gevrey j hj).moment_le (h.slice j hj) h.pos h.C_nonneg h.B_nonneg h.d_pos
    (by omega : j+n ≤ 2*N) ξ

theorem synthesis_deriv {x : P → ℝ} (hG : Family C B d R N G)
    (hχ : Cut Ξ χ) (hx : Continuous x) (hj : j ≤ N) :
    Continuous (fun p => deriv (low χ (G p j)) (x p)) := by
  simp_rw [(low_deriv hχ ((hG.data _).slice j hj) _).deriv]
  have hb := family_bound hG hj (n := 1) le_rfl
  simp only [iteratedDeriv_one] at hb
  refine synthesis hχ hx ?_ hb
  simp_rw [Slice.hat_deriv ((hG.data _).slice j hj)]
  exact (continuous_const.mul continuous_snd.ofReal).mul (hG.joint_hat hj)

theorem sharp_continuous {x y : P → ℝ} (hG : Family C B d R N G)
    (hχ : Cut Ξ χ) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun p => deriv (fun v : ℝ => sharp N χ (G p) (x p) v) (y p)) ∧
    Continuous (fun p => deriv (fun v => sharp N χ (G p) v (y p)) (x p)) := by
  constructor
  · have hd (p : P) := ((series_deriv N (fun j => low χ (G p j) (x p))
      (y p : ℂ)).comp_ofReal).deriv
    unfold sharp
    simp_rw [hd,series]
    refine continuous_finsetSum _ fun j hj => ?_
    have hb := family_bound hG (j := j+1) (Finset.mem_range.mp hj) (n := 0) (Nat.zero_le _)
    simp only [iteratedDeriv_zero] at hb
    exact ((hy.ofReal.pow j).div_const _).mul
      (synthesis hχ hx (hG.joint_hat (q := j+1) (Finset.mem_range.mp hj)) hb)
  · simp_rw [sharp_dx (hG.data _) hχ,series]
    refine continuous_finsetSum _ fun j hj => ?_
    exact ((hy.ofReal.pow j).div_const _).mul
      (synthesis_deriv hG hχ hx (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
open StripProjection

theorem smooth_continuous {q : P → Class α D C d R} {x : P → Point}
    (hR : 2 ≤ R) (hd : 0 < d) (hdR : d ≤ R) (hD : 0 < D) (hC : 1 ≤ C)
    (hM : 1 ≤ M) (hq : Continuous q) (hx : Continuous x) :
    Continuous (fun z => ExteriorPotential.velocity (q z) M (x z)) := by
  have hc := zero_lt_one.trans_le (ExteriorPotential.const_ge hC)
  have hm := zero_lt_one.trans_le hM
  have hχ := window_cut (show 0 < bandwidth (ExteriorPotential.constant C) M D by
    unfold bandwidth; positivity)
  have hG := ExteriorPotential.family hq hR hd hdR hD hC (order_bounds hM).1
  obtain ⟨hy,hx'⟩ := sharp_continuous hG hχ hx.fst hx.snd
  apply (Continuous.prodMk (Complex.continuous_re.comp hy).neg (Complex.continuous_re.comp hx')).congr
  intro z
  exact (ExteriorPotential.velocity_eq (q := q z) hR hd hdR hD hC hM (x z).1 (x z).2).symm

end Smooth

section Rough
open ExteriorGaussian

/-- Only the values on the two open bands are used. No regularity
in the support of the L¹ source is implicit in this definition. -/
def rough (α : ℝ) (θ : Source) (x : Point) : Point :=
  (-Partials.dy (ExteriorJets.potential α θ) x, Partials.dx (ExteriorJets.potential α θ) x)

theorem rough_continuous {θ : P → Source} {x : P → Point}
    (hα : 0 < α) (ha : α < 1) (hγ : γ ≤ 1/16) (hR : 0 ≤ R)
    (hθ : Continuous θ) (hh : ∀ z, Rough R γ c₁ L (θ z))
    (hx : Continuous x) (hb : ∀ z, |(x z).2| ∈ Icc (1/2:ℝ) (3/2)) :
    Continuous (fun z => rough α (θ z) (x z)) := by
  have hd := ExteriorJets.continuous_partials hα ha hx.fst hx.snd hθ
    (fun z => (hh z).mass hγ hR) (fun z => (hh z).in_slab hγ) hb
  exact (hd 0 1).neg.prodMk (hd 1 0)

/-- The same vertical cutoff is used for every datum. At each
point outside the two bands it is zero on a neighborhood. -/
theorem cut_continuous {θ : P → Source} {x : P → Point}
    (hα : 0 < α) (ha : α < 1) (hγ : γ ≤ 1/16) (hR : 0 ≤ R)
    (hθ : Continuous θ) (hh : ∀ z, Rough R γ c₁ L (θ z))
    (hx : Continuous x) :
    Continuous (fun z => EarlyGraph.cutoff (x z) • rough α (θ z) (x z)) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases h : x z ∈ EarlyGraph.region
  · let U := x ⁻¹' EarlyGraph.region
    have hu : IsOpen U := EarlyGraph.region_open.preimage hx
    have hr : ContinuousOn (fun p => rough α (θ p) (x p)) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact rough_continuous hα ha hγ hR (hθ.comp continuous_subtypeVal)
        (fun p => hh p.val) (hx.comp continuous_subtypeVal)
        (fun p => Ioo_subset_Icc_self p.property)
    exact (EarlyGraph.cutoff_smooth.continuous.comp hx).continuousAt.smul
      (hr.continuousAt (hu.mem_nhds h))
  · apply (show ContinuousAt (fun _ => (0:Point)) z from continuousAt_const).congr
    filter_upwards [hx.continuousAt.eventually (EarlyGraph.cutoff_off (x z) h)] with y hy
    simp [show EarlyGraph.cutoff (x y) = 0 from hy]

end Rough

open EarlyKernel (Domain)
open EarlyHigher (Time)
open ExteriorGaussian (Source Rough)
open TimeChange (longitudinal transverse)
open StripProjection (Class)
open MovingFrame (Mat Frame)
open EarlyStability (State Valid)

variable {X : Type*} [TopologicalSpace X] {T H f Q : ℝ}
  {A : X → ℝ → Mat} {F : ∀ x, Frame T (A x)}
  {t : X → ℝ} {b₀ : X → ℝ → ℝ}
  {q : X × Time T → Class α D C d R} {θ : X × Time T → Source}

/-- Fixed scales, projected smooth field in the topology of all its
jets on the box, and rough field with its L¹ topology. -/
structure Data (M γ c₁ L : ℝ) (q : X × Time T → Class α D C d R)
    (θ : X × Time T → Source) : Prop where
  alpha : 0 < α
  upper : α < 1
  radius : 2 ≤ R
  cutoff : 0 < d
  size : d ≤ R
  pos : 0 < D
  const : 1 ≤ C
  exponent : 1 ≤ M
  gap : γ ≤ 1/16
  regular : Continuous q
  source : Continuous θ
  support : ∀ p, Rough R γ c₁ L (θ p)

def exterior (M : ℝ) (q : X × Time T → Class α D C d R)
    (θ : X × Time T → Source) (p : X × Time T) (z : Point) :=
  EarlyGraph.cutoff z • ExteriorPotential.velocity (q p) M z +
    EarlyGraph.cutoff z • rough α (θ p) z

def smoothPart (M : ℝ) (q : X × Time T → Class α D C d R)
    (ht : ∀ x, t x ∈ Icc 0 T) (x : X) (p : Domain (t x)) :=
  ExteriorPotential.velocity (q (x,EarlyStability.incl (ht x).2 p.1)) M p.2

def roughPart (α : ℝ) (θ : X × Time T → Source)
    (ht : ∀ x, t x ∈ Icc 0 T) (x : X) (p : Domain (t x)) :=
  rough α (θ (x,EarlyStability.incl (ht x).2 p.1)) p.2

def state (M H : ℝ) (F : ∀ x, Frame T (A x)) (q : X × Time T → Class α D C d R)
    (θ : X × Time T → Source) (ht : ∀ x, t x ∈ Icc 0 T)
    (w : ∀ x, Domain (t x) → ℝ) (x : X) : State (t x) :=
  ⟨ClockContinuity.vel α H F x,longitudinal (F x),transverse (F x),
    EarlyFinal.cut EarlyGraph.cutoff (smoothPart M q ht x) +
      EarlyFinal.cut EarlyGraph.cutoff (roughPart α θ ht x),w x⟩

variable {ht : ∀ x, t x ∈ Icc 0 T} {w : ∀ x, Domain (t x) → ℝ}
    {u : ℕ → X} {x : X}

omit [TopologicalSpace X] in
theorem read_exterior (M H : ℝ) (F : ∀ x, Frame T (A x))
    (q : X × Time T → Class α D C d R) (θ : X × Time T → Source)
    (ht : ∀ x, t x ∈ Icc 0 T) (w : ∀ x, Domain (t x) → ℝ)
    (x : X) {r} (hr : r ∈ Icc 0 (t x)) (z : Point) :
    EarlyTransport.read (state M H F q θ ht w x).V r z =
      exterior M q θ (x,⟨r,hr.1,hr.2.trans (ht x).2⟩) z := by
  rw [EarlyTransport.read_at _ ⟨r,hr⟩]
  rfl


section Limits
variable [FirstCountableTopology X]

omit [FirstCountableTopology X] in
theorem Data.joint (h : Data M γ c₁ L q θ) {p : P → X × Time T} {z : P → Point}
    (hp : Continuous p) (hz : Continuous z) :
    Continuous (fun i => exterior M q θ (p i) (z i)) := by
  have hs := smooth_continuous h.radius h.cutoff h.size h.pos h.const h.exponent
    (h.regular.comp hp) hz
  have hr := cut_continuous h.alpha h.upper h.gap (by linarith [h.radius] : 0 ≤ R)
    (h.source.comp hp) (fun i => h.support (p i)) hz
  exact ((EarlyGraph.cutoff_smooth.continuous.comp hz).smul hs).add hr

theorem Data.uniform (h : Data M γ c₁ L q θ) (hu : Tendsto u atTop (𝓝 x)) (r : ℝ) :
    TendstoUniformly
      (fun n (p : Time T × EarlyStability.Ball r) => exterior M q θ (u n,p.1) p.2)
      (fun p : Time T × EarlyStability.Ball r => exterior M q θ (x,p.1) p.2) atTop := by
  let Y := Time T × EarlyStability.Ball r
  let f : C(X × Y, Point) := ⟨_,
    h.joint (p := fun i : X × Y => (i.1,i.2.1)) (z := fun i => i.2.2.val)
      (continuous_fst.prodMk continuous_snd.fst) continuous_snd.snd.subtypeVal⟩
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp ((f.curry.continuous.tendsto x).comp hu)

theorem Data.coefficients (h : Data M γ c₁ L q θ)
    (hl : ClockContinuity.Limits α H f Q F b₀ t u x atTop)
    (hu : Tendsto u atTop (𝓝 x)) (ht : ∀ y, t y ∈ Icc 0 T) (w : ∀ y, Domain (t y) → ℝ) :
    EarlyStability.Coefficients (state M H F q θ ht w x) (fun n => state M H F q θ ht w (u n)) := by
  intro r δ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl.ν _ hδ,
    Metric.tendstoUniformlyOn_iff.mp hl.χ _ hδ,
    Metric.tendstoUniformlyOn_iff.mp hl.shear _ hδ,
    Metric.tendstoUniformly_iff.mp (h.uniform hu r) _ hδ] with n hn hc hs he v hv
  have ha : v ∈ Icc 0 (t x) := ⟨hv.1,hv.2.trans (min_le_left _ _)⟩
  have hb : v ∈ Icc 0 (t (u n)) := ⟨hv.1,hv.2.trans (min_le_right _ _)⟩
  have hv' : v ∈ Icc 0 T := ⟨ha.1,ha.2.trans (ht x).2⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact (Real.dist_eq _ _).symm.trans_le (hn _ hv').le
  · exact (Real.dist_eq _ _).symm.trans_le (hc _ hv').le
  · exact (Real.dist_eq _ _).symm.trans_le (hs _ hv').le
  · intro z hz
    rw [read_exterior _ _ _ _ _ _ _ _ ha,read_exterior _ _ _ _ _ _ _ _ hb]
    exact (dist_eq_norm _ _).symm.trans_le
      (he (⟨v,hv'⟩,⟨z,mem_closedBall_zero_iff.mpr hz⟩)).le

end Limits

variable {m : ℕ} {ρ : ℝ → ℝ} {l c C₀ : ℝ}

def kernel (α d : ℝ) (ρ : ℝ → ℝ) :=
  Kernel.velocity (Kernel.potential α (HeatKernel.coefficient α) ρ d⁻¹)

/-- The predecessor estimates, with a common bound on the slow
background. The terminal and solution norms themselves can vary. -/
structure Solved (m : ℕ) (l c B C₀ M H f : ℝ) (ρ : ℝ → ℝ)
    (F : ∀ x, Frame T (A x)) (q : X × Time T → Class α D C d R)
    (θ : X × Time T → Source) (ht : ∀ x, t x ∈ Icc 0 T) (w : ∀ x, Domain (t x) → ℝ) : Prop where
  order : 2 ≤ m
  size : 0 ≤ l
  positive : 0 < c
  frame : ∀ x, EarlyFinal.Frame l C₀ (t x) (ClockContinuity.vel α H F x)
    (longitudinal (F x)) (transverse (F x)) (ClockContinuity.lam f F x)
  bounded : ∀ x, EarlyTensor.BddJet m (StripTimes.epsilon l) (state M H F q θ ht w x).V
  solution : ∀ x, ∃ b z, EarlyTensor.BddJet m B b ∧
    EarlyFinal.Solution m l c (kernel α d ρ)
      (ClockContinuity.vel α H F x) (longitudinal (F x)) (transverse (F x)) EarlyGraph.cutoff
      (smoothPart M q ht x) (roughPart α θ ht x) b z (w x)
  even : ∀ x, ∀ t' : Time (t x), ∀ z, w x (t',-z) = w x (t',z)

namespace Solved
variable (h : Solved m l c B C₀ M H f ρ F q θ ht w)
include h

omit [TopologicalSpace X] in
theorem slice (x : X) :
    StripMollify.Slice (EarlyTransport.read (state M H F q θ ht w x).w 0) := by
  let u : Time (t x) := ⟨0,left_mem_Icc.mpr (ht x).1⟩
  have he : EarlyTransport.read (state M H F q θ ht w x).w 0 = fun z => w x (u,z) :=
    funext fun z => EarlyTransport.read_at (w x) u z
  rw [he]
  obtain ⟨_,_,_,hs⟩ := h.solution x
  obtain ⟨_,hw⟩ := hs.bounded
  refine ⟨(hw.slice u).of_le (by exact_mod_cast (show 1 ≤ m from le_trans (by norm_num) h.order)),
    h.even x u,fun y => (hs.profile u y).1,?_,?_⟩
  · intro y hy
    exact (hs.profile u y).2.1 (by linarith)
  · intro y hy
    exact (hs.profile u y).2.2 (by linarith)

theorem uniform_valid (hf : ClockContinuity.Fields α H f F)
    (hu : Tendsto u atTop (𝓝 x)) :
    ∃ K, Valid K (kernel α d ρ) (state M H F q θ ht w x) ∧
      ∀ n, Valid K (kernel α d ρ) (state M H F q θ ht w (u n)) := by
  let S := insert x (range u)
  have hS : IsCompact S := hu.isCompact_insert_range
  have hj : IsCompact (S ×ˢ (univ : Set (Time T))) := hS.prod isCompact_univ
  obtain ⟨K₁,h₁⟩ := hj.exists_bound_of_continuousOn hf.speed.continuousOn
  obtain ⟨K₂,h₂⟩ := hj.exists_bound_of_continuousOn hf.frame.chi.continuousOn
  obtain ⟨K₃,h₃⟩ := hj.exists_bound_of_continuousOn hf.frame.shear.continuousOn
  let K := max (4+B) (max K₁ (max K₂ K₃))
  have hb (y : X) (hy : y ∈ S) :
      Valid K (kernel α d ρ) (state M H F q θ ht w y) := by
    obtain ⟨b,z,hb,hs⟩ := h.solution y
    refine EarlyStability.valid_of_solution h.size h.positive h.order (h.frame y)
      hs hb (h.bounded y) (le_max_left _ _) ?_
    intro r
    let p : X × Time T := (y,EarlyStability.incl (ht y).2 r)
    have hp : p ∈ S ×ˢ univ := ⟨hy,mem_univ _⟩
    exact ⟨(h₁ _ hp).trans (le_max_of_le_right (le_max_left _ _)),
      (h₂ _ hp).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
      (h₃ _ hp).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩
  exact ⟨K,hb x (mem_insert _ _),fun n => hb (u n) (mem_insert_of_mem _ (mem_range_self n))⟩

end Solved

section Outputs
open EarlyStability (Stitched Late Plateau gradient)
variable [FirstCountableTopology X]
    {U : X → ℝ → Point → ℝ} {e a : ℝ}

def initial (R e a : ℝ) (w : ∀ x, Domain (t x) → ℝ) (x : X) :=
  StripMollify.initial R e a (EarlyTransport.read (w x) 0)

def matrix (α d : ℝ) (ρ : ℝ → ℝ) (T : ℝ) (U : X → ℝ → Point → ℝ) (x : X) :=
  gradient ρ α d T (U x)

set_option maxHeartbeats 600000 in
/-- Exactly the two sequential limits in (S5), at a fixed scale.
The data enter through the projected jets, the L¹ sources and the
physical clock. The late input involves only the late restrictions. -/
theorem outputs
    (hd : Data M γ c₁ L q θ) (hs : Solved m l c B C₀ M H f ρ F q θ ht w)
    (hρ : ContDiff ℝ 2 ρ) (hr : ∀ x, 1 ≤ |x| → ρ x = 0)
    (hc : ClockContinuity.Coefficients α H f Q F b₀ t) (hf : 0 < f)
    (hp : ∀ y, Plateau T (U y)) (hu : Tendsto u atTop (𝓝 x))
    (st : ∀ y, Stitched (state M H F q θ ht w y) T (U y))
    (hl : Late (st x) (fun n => st (u n)))
    (he : 0 < e) (ha : 0 < a) :
    (∀ k, TendstoUniformly (fun n => iteratedFDeriv ℝ k (initial R e a w (u n)))
      (iteratedFDeriv ℝ k (initial R e a w x)) atTop) ∧
    TendstoUniformly (fun n => matrix α d ρ T U (u n)) (matrix α d ρ T U x) atTop := by
  have hh := hc.limits hf ht hu
  have hco := hd.coefficients hh hu ht w
  obtain ⟨K,hv,hv'⟩ := hs.uniform_valid hc.physical hu
  obtain ⟨_,hg⟩ := EarlyStability.kernel (κ := HeatKernel.coefficient α)
    hd.alpha hd.upper hρ (fun y hy => hr y hy.le) hd.cutoff
  refine ⟨?_,hl.gradient hρ hr hd.alpha hd.upper hd.cutoff hv hv' hh.joining hco (hp x)
    (fun n => hp (u n))⟩
  intro k
  exact EarlyStability.mollified hg hv hv' (ht x).1 (fun n => (ht (u n)).1) hh.joining hco
    (hl.join hh.joining) (hs.slice x) (fun n => hs.slice (u n))
    (by linarith [hd.radius]) ha he k

set_option maxHeartbeats 600000 in
/-- The fixed compact support is common to the family. The topology
on its jets is the product over all orders of the uniform topologies. -/
theorem continuous_outputs
    (hd : Data M γ c₁ L q θ) (hs : Solved m l c B C₀ M H f ρ F q θ ht w)
    (hρ : ContDiff ℝ 2 ρ) (hr : ∀ x, 1 ≤ |x| → ρ x = 0)
    (hc : ClockContinuity.Coefficients α H f Q F b₀ t) (hf : 0 < f)
    (hp : ∀ y, Plateau T (U y))
    (st : ∀ y, Stitched (state M H F q θ ht w y) T (U y))
    (hl : ∀ (u : ℕ → X) x, Tendsto u atTop (𝓝 x) → Late (st x) (fun n => st (u n)))
    (he : 0 < e) (ha : 0 < a) :
    (∀ z, Continuous fun x => initial R e a w x z) ∧
    (∀ k, Continuous fun x => (UniformFun.ofFun (iteratedFDeriv ℝ k (initial R e a w x)))) ∧
    Continuous fun x => UniformFun.ofFun (matrix α d ρ T U x) := by
  have hh := fun (u : ℕ → X) x (hu : Tendsto u atTop (𝓝 x)) =>
    outputs hd hs hρ hr hc hf hp hu st (hl u x hu) he ha
  refine ⟨?_,?_,?_⟩
  · intro z
    rw [continuous_iff_seqContinuous]
    intro u x hu
    have hj := (((hh u x hu).1 0).tendsto_at z)
    have h₁ := ((continuousMultilinearCurryFin0 ℝ Point ℝ).continuous.tendsto
      (iteratedFDeriv ℝ 0 (initial R e a w x) z)).comp hj
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using h₁
  · intro k
    rw [continuous_iff_seqContinuous]
    intro u x hu
    exact UniformFun.tendsto_iff_tendstoUniformly.mpr ((hh u x hu).1 k)
  · rw [continuous_iff_seqContinuous]
    intro u x hu
    exact UniformFun.tendsto_iff_tendstoUniformly.mpr (hh u x hu).2

end Outputs
end Gsqg.EarlyData
