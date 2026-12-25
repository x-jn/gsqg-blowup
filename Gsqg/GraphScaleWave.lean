module

public import Gsqg.FirstWaveInitial
public import Gsqg.GraphScaleLinear
public import Gsqg.GraphScaleSum

@[expose] public section

/-!
# The actual frozen wave in the scale comparison (nl:lam, part c)

The factor two in the amplitude condition pays for a second horizontal
weight at every vertical order. At first order it saves a factor of two
in the mass, since every nonzero wave coefficient has positive degree.
The cutoff and scale comparisons are made on the same compatible jets.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Gsqg.GraphFront Topology ENNReal ContDiff
namespace Gsqg.GraphScaleWave

open Weighted (Front both)
open WaveResolvent (Space Bounds costAll)
open WaveCoefficients (Coeff window)
open WaveBootstrap (weight weight_nonneg shift)
open WaveSummation (series joint)
open WavePhysical (grid)
open VerticalJet (Jet domain component)
open AnalyticGraph (mass IsGraph dX)
open TruncatedDrift (Window)
open GraphScaleSeries (Change error)

variable {α f l R ρ r H μ C D K L : ℝ} {m : ℕ} {M : ℕ → ℝ}
  {F : Front} {he : F.ε ≤ 1/10} {ha : 0 < α} {h1 : α < 1}
  {hf : 0 ≤ f} {e : Space F 0}

/-- Wave coefficients with the physical vertical domain and integer
Fourier grid used in the graph estimates. -/
def data (F : Front) (m : ℕ) (u : ℤ → Space F m) : ℝ → Jet (domain F.ε) m :=
  Mixed.assemble 0 (fun k => SlowProjection.front F m (u k))

theorem data_int (u : ℤ → Space F m) (k : ℤ) :
    data F m u k = SlowProjection.front F m (u k) := Mixed.assemble_int ..

theorem data_off (u : ℤ → Space F m) {k : ℝ} (hk : k ∉ range Mixed.integers) :
    data F m u k = 0 := by simp [data,Mixed.assemble,hk]

theorem strong (u : ℤ → Space F m) : StronglyMeasurable (data F m u) := by
  have hc : ContinuousOn (data F m u) (range Mixed.integers)ᶜ :=
    (continuousOn_const (c := (0 : Jet (domain F.ε) m))).congr (fun _ hk => data_off u hk)
  exact hc.stronglyMeasurable_of_countable_compl
    (by rw [compl_compl]; exact countable_range _)

theorem data_gap {u : ℤ → Space F m} (hz : u 0 = 0) (k : ℝ) (hk : |k| < 1) :
    data F m u k = 0 := by
  by_cases hm : k ∈ range Mixed.integers
  · obtain ⟨i,rfl⟩ := hm
    rw [Mixed.integers_apply] at hk ⊢
    have he : i = 0 := by
      by_contra h
      exact hk.not_ge (by exact_mod_cast Int.one_le_abs h)
    rw [data_int,he,hz,map_zero]
  · exact data_off _ hm

theorem joint_grid (h : 0 ≤ f) (p : ℕ) (ρ : ℝ) (k : ℤ) :
    Wiener.joint p ρ f k = ENNReal.ofReal (Real.exp (ρ * |(k:ℝ)|) * weight f k ^ p) := by
  rw [Wiener.joint,Wiener.analytic,Wiener.horizontal,ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_pow (weight_nonneg h k),weight,ENNReal.ofReal_add zero_le_one
      (mul_nonneg h (abs_nonneg _)),ENNReal.ofReal_one]

section Majorant

variable {Z : Coeff (Space F m)}

/-- A degree-wise estimate before either infinite sum. -/
theorem mass_le (h : 0 ≤ f) (hr : 0 ≤ r) (hle : r ≤ R)
    (hs : Summable (joint (weight f) Z R)) (p : ℕ)
    (hb : ∀ n k, Z n k ≠ 0 →
      Real.exp (ρ * |(k:ℝ)|) * weight f k ^ p * r^n ≤ K * (R^n * weight f k)) :
    mass grid p ρ f (data F m (series Z r)) ≤
      ENNReal.ofReal (K * ∑' q, joint (weight f) Z R q) := by
  let g := fun k : ℤ => Real.exp (ρ * |(k:ℝ)|) * weight f k ^ p
  have hg (k : ℤ) : 0 ≤ g k := mul_nonneg (Real.exp_pos _).le (pow_nonneg (weight_nonneg h k) _)
  have hmode (k : ℤ) : g k * ‖series Z r k‖ ≤ K * ∑' n, joint (weight f) Z R (n,k) := by
    have hsk := FirstWaveInitial.radial h hr hle hs k
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsk) (hg k)).trans ?_
    rw [← tsum_mul_left,← tsum_mul_left]
    apply Summable.tsum_le_tsum _ (hsk.mul_left _) ((hs.prod_symm.prod_factor k).mul_left _)
    intro n
    by_cases hn : Z n k = 0
    · simp [joint,hn]
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hr _),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hb n k hn) (norm_nonneg _)).trans_eq (by
      simp only [joint,mul_assoc]; rfl)
  have hmaj := hs.prod_symm.prod.mul_left K
  have hpos (k : ℤ) := mul_nonneg (hg k) (norm_nonneg (series Z r k))
  have hsum := Summable.of_nonneg_of_le hpos hmode hmaj
  have hfull := hsum.tsum_le_tsum hmode hmaj
  have heq := (show Summable (Function.uncurry (fun n k => joint (weight f) Z R (n,k))) from hs).tsum_comm
  rw [tsum_mul_left,heq,← hs.tsum_prod] at hfull
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hfull)
  rw [mass,grid,Mixed.atoms,lintegral_sum_measure,ENNReal.ofReal_tsum_of_nonneg hpos hsum]
  apply le_of_eq
  apply tsum_congr
  intro k
  rw [lintegral_dirac,Mixed.integers_apply,← ofReal_norm,data_int,
    LinearIsometryEquiv.norm_map,joint_grid h,ENNReal.ofReal_mul (hg k),mul_comm]

theorem scale_le (hr : 0 ≤ r) (hρ : 0 ≤ ρ) : r ≤ 2 * Real.exp ρ * r := by
  exact le_mul_of_one_le_left hr (by linarith [Real.one_le_exp hρ])

theorem exp_degree (hr : 0 ≤ r) (hρ : 0 ≤ ρ) {k : ℤ} {n : ℕ} (hk : k ∈ window n) :
    Real.exp (ρ * |(k:ℝ)|) * r^n ≤ (Real.exp ρ * r)^n := by
  have h' : |(k:ℝ)| ≤ n := by exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp hk)
  rw [mul_pow,← Real.exp_natCast_mul]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left h' hρ).trans_eq (mul_comm ..))) (pow_nonneg hr _)

end Majorant

section Wave

variable (s : WaveHigh.Series F he ha h1 f μ hf e) (hb : Bounds F ha h1 f μ C M)

def graph (m : ℕ) (r : ℝ) := data F (m+1) (series (s.Z m) r)

theorem graph_gap (m : ℕ) (r k : ℝ) (hk : |k| < 1) : graph s m r k = 0 :=
  data_gap (by simp [series,(s.formal m).mean]) k hk

/-- Cost of the full norm at doubled radius, including the seed. -/
def fullCost (F : Front) (ha : 0 < α) (h1 : α < 1) (H K : ℝ) (m : ℕ) :=
  2 * (1+H) * costAll F ha h1 (m+1) + 2*K

theorem fullCost_nonneg (F : Front) (ha : 0 < α) (h1 : α < 1)
    (hh : 0 ≤ H) (hk : 0 ≤ K) (m : ℕ) : 0 ≤ fullCost F ha h1 H K m := by
  have hp := WaveResolvent.costAll_pos F ha h1 (m+1)
  unfold fullCost
  positivity

include hb in
theorem full_cost (hH : f ≤ H) (hk : 0 ≤ K)
    (hm : μ ∈ Ioc (0:ℝ) 1) (hr : R ∈ Icc (0:ℝ) μ)
    (ht : WaveRadius.Bound (shift (s.A m)) (shift (s.B m)) μ R K) :
    Summable (joint (weight f) (s.Z m) R) ∧
    (∑' q, joint (weight f) (s.Z m) R q) ≤ fullCost F ha h1 H K m * R := by
  let J := joint (weight f) (s.Z m) R
  have hrow (n : ℕ) (k : ℤ) (hk : k ∉ window n) : J (n,k) = 0 := by
    have hz : s.Z m n k = 0 := by by_contra h; exact hk (s.support hb m n h)
    simp [J,joint,hz]
  have heq (n : ℕ) : (∑' k, J (n,k)) = R^n * (s.A m n + s.B m n) := by
    rw [tsum_eq_sum (hrow n)]
    simp only [J,joint,← Finset.mul_sum]
    exact congrArg (R^n * ·) (WaveCoefficients.split_mass ..)
  have hj : Summable J := FirstWaveInitial.absolute hf hr.1 (s.support hb m) ht
  refine ⟨hj,?_⟩
  change (∑' q, J q) ≤ _
  rw [hj.tsum_prod, hj.prod.tsum_eq_zero_add,
    ((summable_nat_add_iff 1).mpr hj.prod).tsum_eq_zero_add,heq,heq]
  have hz : s.A m 0 + s.B m 0 = 0 := by
    change WaveCoefficients.A _ _ _ + WaveCoefficients.B _ _ _ = _
    rw [← WaveCoefficients.split_mass]
    simp [WaveCoefficients.X,WaveCoefficients.mass,(s.formal m).start]
  have hsum : (∑' n : ℕ, ∑' k, J (n+2,k)) =
      (∑' n : ℕ, R^(n+2) * shift (s.A m) n) + ∑' n : ℕ, R^(n+2) * shift (s.B m) n := by
    rw [← ht.resonant.1.tsum_add ht.outer.1]
    apply tsum_congr
    intro n
    rw [heq,mul_add]
    rfl
  have hquad : R^2 ≤ R := by rw [sq]; exact mul_le_of_le_one_left hr.1 (hr.2.trans hm.2)
  have hcub : K*(μ^2)⁻¹*R^3 ≤ K*R := by
    have hpos := hm.1
    rw [show K*(μ^2)⁻¹*R^3 = K*(R^2*R/μ^2) by ring]
    apply mul_le_mul_of_nonneg_left _ hk
    rw [div_le_iff₀ (by positivity),mul_comm R]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1 hr.2 _) hr.1
  rw [hz,mul_zero,zero_add,pow_one,s.first_outer,add_zero,hsum]
  unfold fullCost
  linarith [mul_le_mul_of_nonneg_left (s.seed_limits hH m).2 hr.1,ht.resonant.2,
    ht.outer.2,mul_le_mul_of_nonneg_left hquad hk]

include hb in
theorem small_mass (h : WavePhysical.Solves F he ha h1 f μ hf R (s.Z 0))
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hle : 2 * Real.exp ρ * r ≤ R) :
    mass grid 1 ρ f (graph s 0 r) ≤ 1/64 := by
  obtain ⟨hs,hb'⟩ := h.coefficients.weight_sum _ ⟨by positivity,hle⟩
  apply le_trans (mass_le (ρ := ρ) (K := 1/2) hf hr (scale_le hr hρ) hs 1 _)
  · have hl := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb'
      (by norm_num : (0:ℝ) ≤ 1/2))
    exact hl.trans (by
      rw [show (1:ℝ)/2*(1/32) = 1/64 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num),
        ENNReal.ofReal_one,ENNReal.ofReal_ofNat])
  · intro n k hn
    have hdeg : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
      intro hzero
      simp [hzero,(s.formal 0).start] at hn)
    have hk := exp_degree hr hρ (s.support hb 0 n hn)
    have he : (2:ℝ) ≤ 2^n := le_self_pow₀ (by norm_num) (by omega)
    rw [pow_one,show 2 * Real.exp ρ * r = 2 * (Real.exp ρ * r) by ring,mul_pow]
    have hw := weight_nonneg hf k
    calc
      _ = Real.exp (ρ * |(k:ℝ)|) * r^n * weight f k := by ring
      _ ≤ (Real.exp ρ * r)^n * weight f k := mul_le_mul_of_nonneg_right hk hw
      _ ≤ 1/2 * (2 * (Real.exp ρ * r)^n * weight f k) := by linarith
      _ ≤ _ := by gcongr

def cost (F : Front) (ha : 0 < α) (h1 : α < 1) (H K : ℝ) (m : ℕ) :=
  2 * (1+H) * fullCost F ha h1 H K m

theorem cost_nonneg (F : Front) (ha : 0 < α) (h1 : α < 1)
    (hh : 0 ≤ H) (hk : 0 ≤ K) (m : ℕ) : 0 ≤ cost F ha h1 H K m :=
  mul_nonneg (by positivity) (fullCost_nonneg F ha h1 hh hk m)

include hb in
theorem mass_two (hH : f ≤ H) (hk : 0 ≤ K)
    (hm : μ ∈ Ioc (0:ℝ) 1) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hle : 2 * Real.exp ρ * r ≤ μ)
    (ht : WaveRadius.Bound (shift (s.A m)) (shift (s.B m)) μ (2 * Real.exp ρ * r) K) :
    mass grid 2 ρ f (graph s m r) ≤ ENNReal.ofReal (cost F ha h1 H K m * Real.exp ρ * r) := by
  obtain ⟨hs,hu⟩ := full_cost s hb hH hk hm ⟨by positivity,hle⟩ ht
  have hH0 := hf.trans hH
  apply le_trans (mass_le (ρ := ρ) (K := 1+H) hf hr (scale_le hr hρ) hs 2 _)
  · apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1+H)).trans_eq (by unfold cost; ring)
  · intro n k hn
    have hw := weight_nonneg hf k
    have hk' : k ∈ window n := s.support hb m n hn
    have hk : |(k:ℝ)| ≤ n := by exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp hk')
    have hp : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have hw' : weight f k ≤ (1+H)*2^n := by
      rw [weight,add_mul,one_mul]
      exact add_le_add (one_le_pow₀ (by norm_num)) (mul_le_mul hH (hk.trans hp)
        (abs_nonneg _) hH0)
    rw [show 2 * Real.exp ρ * r = 2 * (Real.exp ρ * r) by ring,mul_pow]
    calc
      _ = Real.exp (ρ * |(k:ℝ)|) * r^n * weight f k * weight f k := by ring
      _ ≤ (Real.exp ρ * r)^n * ((1+H)*2^n) * weight f k :=
        mul_le_mul_of_nonneg_right (mul_le_mul (exp_degree hr hρ hk') hw' hw (by positivity)) hw
      _ = _ := by ring

/-- Restrict the jet in its own vertical domain before synthesizing. -/
def project {j : ℕ} (h : j ≤ m) (u : ℝ → Jet (domain F.ε) m) :=
  fun k => ModeVarying.lower h (u k)

theorem project_strong {j : ℕ} (h : j ≤ m) {u : ℝ → Jet (domain F.ε) m}
    (hu : StronglyMeasurable u) : StronglyMeasurable (project (F := F) h u) :=
  (ModeVarying.lower h).continuous.comp_stronglyMeasurable hu

theorem cut_project {j : ℕ} (h : j ≤ m) {u : ℝ → Jet (domain F.ε) m}
    (hu : StronglyMeasurable u) (hl : 0 ≤ f) (ρ : ℝ) :
    GraphTameHigh.cut grid ρ f j u = mass grid 1 ρ f (project (F := F) h u) := by
  rw [← GraphTameHigh.cut_top hl (project_strong (F := F) h hu).aestronglyMeasurable]
  unfold GraphTameHigh.cut
  congr 1
  funext k
  unfold GraphTameHigh.weight project
  congr 2
  exact Finset.sum_congr rfl fun i hi => congrArg norm
    (ModeVarying.lower_component h (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (u k)).symm

theorem project_front {j : ℕ} (h : j ≤ m) (u : Space F m) :
    ModeVarying.lower h (SlowProjection.front F m u) =
    SlowProjection.front F j (GraphFront.lower F h u) := by
  have he {E B : Set ℝ} [CompactSpace E] [CompactSpace B]
      (he : E = B) (w : Jet E m) :
      ModeVarying.lower h (SlowProjection.reindex he m w) =
      SlowProjection.reindex he j (ModeVarying.lower h w) := by subst B; rfl
  exact he (SlowProjection.both_eq F) u

include hb in
theorem restrict_wave (hs : Summable (joint (weight f) (s.Z m) R))
    (hr : 0 ≤ r) (hr' : r ≤ R) :
    project (F := F) (show 1 ≤ m+1 by omega) (graph s m r) = graph s 0 r := by
  funext k
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨i,rfl⟩ := hk
    rw [Mixed.integers_apply]
    unfold project graph
    rw [data_int,data_int,project_front,
      FirstWaveInitial.compatibility s hb m hs hr hr' i]
  · unfold project graph
    rw [data_off _ hk,data_off _ hk,map_zero]

/-- Hypotheses for both comparisons, with the physical wave identified
on the complete vertical domain. -/
structure Input (f ρ B : ℝ) (u : ℝ → Jet (domain F.ε) (m+1)) : Prop where
  strong : StronglyMeasurable u
  finite : IsGraph grid 2 ρ f u
  small : GraphTameHigh.cut grid ρ f 1 u ≤ 1/64
  bound : mass grid 2 ρ f u ≤ ENNReal.ofReal B
  real : GraphIncrement.RealGraph grid u
  gap : ∀ k, |k| < 1 → u k = 0

include hb in
theorem input (hH : f ≤ H) (hk : 0 ≤ K) (hm : μ ∈ Ioc (0:ℝ) 1)
    (hR : R ≤ μ) (h : WavePhysical.Solves F he ha h1 f μ hf R (s.Z 0))
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hle : 2 * Real.exp ρ * r ≤ R)
    (ht : WaveRadius.Bound (shift (s.A m)) (shift (s.B m)) μ (2 * Real.exp ρ * r) K) :
    Input (F := F) f ρ (cost F ha h1 H K m * Real.exp ρ * r) (graph s m r) ∧
    ∀ x (y : domain F.ε), WavePhysical.wave (s.Z 0) r x y =
      GraphIncrement.profile (StarProduct.synth grid (graph s m r) x) y := by
  have hB := mass_two s hb hH hk hm hr hρ (hle.trans hR) ht
  have hsg : StronglyMeasurable (graph s m r) := strong _
  have hG : IsGraph grid 2 ρ f (graph s m r) :=
    ⟨hsg.aestronglyMeasurable,hB.trans_lt ENNReal.ofReal_lt_top⟩
  have hsmall := small_mass s hb h hr hρ hle
  have hs := FirstWaveInitial.absolute hf (by positivity : 0 ≤ 2 * Real.exp ρ * r)
    (s.support hb m) ht
  have heq := restrict_wave s hb hs hr (scale_le hr hρ)
  have hr' : r ∈ Icc (0:ℝ) R := ⟨hr,(scale_le hr hρ).trans hle⟩
  have he (x : ℝ) (y : domain F.ε) : WavePhysical.wave (s.Z 0) r x y =
      GraphIncrement.profile (StarProduct.synth grid (graph s m r) x) y := by
    rw [(h.graph r hr' x y).2.1]
    change GraphIncrement.profile (StarProduct.synth grid (graph s 0 r) x) y = _
    rw [← heq]
    unfold project
    rw [StarProduct.synth_map _ (hG.integrable hρ)]
    rfl
  refine ⟨⟨hsg,hG,?_,hB,?_,graph_gap s m r⟩,he⟩
  · rw [cut_project (F := F) (by omega : 1 ≤ m+1) hsg hf,heq]
    exact hsmall
  · intro x y hy
    rw [← he x ⟨y,hy⟩]
    exact (h.graph r hr' x ⟨y,hy⟩).2.2

end Wave

section Compare

variable {u : ℝ → Jet (domain F.ε) (m+1)} {B η : ℝ}

/-- The actual signed front and the infinite-cutoff planar kernel. -/
def profile (F : Front) (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (hf : 0 ≤ f) (m : ℕ) : GraphTameHigh.Profile (domain F.ε) (m+1) where
  α := α
  c := HeatKernel.coefficient α
  ε := F.ε
  L := f
  χ := fun _ => 1
  w := GraphFront.signed F
  positive := ha
  upper := h1
  scale := hf
  small := F.small.1
  bound := he
  shape := LevelVelocity.domain_eq F.ε
  nonneg := (HeatKernel.coefficient_pos ha h1).le
  order := Nat.succ_pos _
  cutoff := measurable_const
  cutoff_bound := fun _ => by simp
  regular := (GraphFront.smooth_signed F).of_le (by simp)
  support y hy := by
    have hn : y ∉ both F := by rwa [SlowProjection.both_eq]
    simp [GraphFront.signed,Weighted.p,GraphFront.phi_out F hn]

def lower (u : ℝ → Jet (domain F.ε) (m+1)) := project (F := F) (Nat.le_succ m) u

theorem Input.lower_graph (h : Input (F := F) f ρ B u) (hf : 0 ≤ f) :
    IsGraph grid 1 ρ f (lower (F := F) u) ∧ mass grid 1 ρ f (lower (F := F) u) ≤ ENNReal.ofReal B := by
  have hl := GraphTameHigh.cut_mono (μ := grid) (ρ := ρ) hf (Nat.le_succ m) u
  rw [cut_project (F := F) (Nat.le_succ m) h.strong hf,
    GraphTameHigh.cut_top hf h.strong.aestronglyMeasurable] at hl
  have hB := (hl.trans (AnalyticGraph.mass_mono (by decide : 1 ≤ 2) le_rfl _ _ _)).trans h.bound
  exact ⟨⟨(project_strong (F := F) (Nat.le_succ m) h.strong).aestronglyMeasurable,
    hB.trans_lt ENNReal.ofReal_lt_top⟩,hB⟩

/-- A genuine coefficient field for the scaled linear difference. -/
def Linear (ε f ρ B : ℝ) (m : ℕ) (g : ℝ → ℝ → ℂ) :=
  ∃ U : ℝ → Jet (domain ε) m, IsGraph grid 0 ρ f U ∧
    (∀ k (y : domain ε), VerticalJet.coord (domain ε) m 0 (U k) y = g k y) ∧
    mass grid 0 ρ f U ≤ ENNReal.ofReal B

theorem linear (hf : 0 ≤ f) (hc : 0 ≤ C) (hη : 0 ≤ η)
    (h : Input (F := F) f ρ (B * Real.exp ρ * r) u) {g : ℝ → ℝ → ℂ}
    (he : GraphScaleLinear.Estimate grid ρ f (C * η) (lower (F := F) u) g) :
    Linear F.ε f ρ (C * B * η * Real.exp ρ * r) m g := by
  obtain ⟨hg,hb⟩ := h.lower_graph hf
  obtain ⟨U,hU,hEq,hM⟩ := he.finite hg
  refine ⟨U,hU,hEq,hM.trans ?_⟩
  apply le_trans (mul_le_mul' le_rfl hb)
  rw [← ENNReal.ofReal_mul (mul_nonneg hc hη)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

def nonlinearCost (F : Front) (α B L : ℝ) (m : ℕ) :=
  (GraphScaleSeries.constant α (HeatKernel.coefficient α) (GraphFront.signed F) m L).toReal *
    B^2 * (1+B)^m

/-- The two diagonal operator series with bound for their scaled
derivative difference, evaluated on the same input density. -/
def Nonlinear (F : Front) (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (hf : 0 ≤ f) (l ρ B : ℝ) {χ : ℝ → ℝ} {b : ℝ} (hχ : Change χ b)
    (u : ℝ → Jet (domain F.ε) (m+1)) : Prop :=
  ∃ (hu : StronglyMeasurable u) (hl : 0 ≤ l) (G H : ℝ → Jet (domain F.ε) m),
    GraphScaleSum.Sums (profile F he ha h1 hf m) grid ρ hu hl hχ G H ∧
    IsGraph grid 0 ρ f (dX f G - dX l H) ∧
    mass grid 0 ρ f (dX f G - dX l H) ≤ ENNReal.ofReal B

private theorem pay {J A : ℝ≥0∞} (hJ : J < ⊤) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hr : 0 ≤ r) (hr' : Real.exp ρ * r ≤ 1) (hA : A ≤ ENNReal.ofReal (B * Real.exp ρ * r)) :
    J * ENNReal.ofReal η * A^2 * (1+A)^m ≤
      ENNReal.ofReal (J.toReal * B^2 * (1+B)^m * η * Real.exp (2*ρ) * r^2) := by
  have hb : A ≤ ENNReal.ofReal B :=
    hA.trans (ENNReal.ofReal_le_ofReal (by rw [mul_assoc]; exact mul_le_of_le_one_right hB hr'))
  calc
    _ ≤ J * ENNReal.ofReal η * (ENNReal.ofReal (B * Real.exp ρ * r))^2 *
          (1+ENNReal.ofReal B)^m := by gcongr
    _ = _ := by
      conv_lhs => lhs; lhs; lhs; rw [← ENNReal.ofReal_toReal hJ.ne]
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one hB,← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity),two_mul,Real.exp_add]
      congr 1
      ring

theorem nonlinear (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hf : 0 ≤ f)
    (hc : |l-f| ≤ f/2) (hL : 0 < L) (hL' : L ≤ f)
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hr' : Real.exp ρ * r ≤ 1)
    (h : Input (F := F) f ρ (B * Real.exp ρ * r) u)
    {χ : ℝ → ℝ} {b : ℝ} (hχ : Change χ b) :
    Nonlinear F he ha h1 hf l ρ
      (nonlinearCost F α B L m * (|l-f| + error α b) * Real.exp (2*ρ) * r^2) hχ u := by
  obtain ⟨hl,G,H,hg,hi,hM⟩ := GraphScaleSum.nl_lam_c (profile F he ha h1 hf m)
    WaveAtomGraph.strip hρ h.strong h.finite h.small rfl hχ hL hL' (l := l) hc
  have hn : 0 ≤ error α b := Real.rpow_nonneg hχ.nonneg _
  exact ⟨h.strong,hl,G,H,hg,hi,hM.trans (pay (GraphScaleSeries.constant_finite ..)
    (add_nonneg (abs_nonneg _) hn) hB hr hr' h.bound)⟩

end Compare

/-- Both comparisons in Lemma 3.20(c). The same jet is used on both
sides. A is the linear constant and J the nonlinear one. -/
structure Comparison (F : Front) (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (hf : 0 ≤ f) {χ : ℝ → ℝ} (hχ : Window χ) (L B A J ρ r : ℝ)
    (u : ℝ → Jet (domain F.ε) (m+1)) : Prop where
  input : Input (F := F) f ρ (B * Real.exp ρ * r) u
  uncut : ∀ l, |l-f| ≤ f/2 →
    Linear F.ε f ρ (A * |l-f| * Real.exp ρ * r) m
      (fun k => GraphScaleLinear.uncut α f l k (Weighted.p F) (lower (F := F) u k)) ∧
    Nonlinear F he ha h1 hf l ρ (J * |l-f| * Real.exp (2*ρ) * r^2)
      GraphScaleSeries.uncut u
  finite : ∀ l, |l-f| ≤ f/2 → ∀ d : ℝ, ∀ hd : 8 ≤ d, 4 * L⁻¹^2 ≤ d →
    Linear F.ε f ρ (A * (|l-f| + d^(-1-α)) * Real.exp ρ * r) m
      (fun k => GraphScaleLinear.output χ α d f l k (Weighted.p F) (lower (F := F) u k)) ∧
    Nonlinear F he ha h1 hf l ρ (J * (|l-f| + d^(-1-α)) * Real.exp (2*ρ) * r^2)
      (GraphScaleSeries.finite hχ hd) u

/-- All constants are fixed before the scale f, the analytic radius ρ
and the amplitude r. -/
theorem compare (F : Front) (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    {χ : ℝ → ℝ} (hχ : Window χ) (hs : ContDiff ℝ ∞ χ) (hen : ∀ x, χ (-x) = χ x)
    (hL : 0 < L) {B : ℝ} (hB : 0 ≤ B) (m : ℕ) :
    ∃ A J : ℝ, 0 ≤ A ∧ 0 ≤ J ∧
      ∀ {f ρ r : ℝ} (hf : 0 ≤ f) (u : ℝ → Jet (domain F.ε) (m+1)),
        L ≤ f → 0 ≤ ρ → 0 ≤ r → Real.exp ρ * r ≤ 1 →
        Input (F := F) f ρ (B * Real.exp ρ * r) u →
        Comparison F he ha h1 hf hχ L B A J ρ r u := by
  obtain ⟨c,hc,hlin⟩ := GraphScaleLinear.nl_lam_c_linear (KernelProfile.Signed.front F he)
    hχ hs hen ha h1 hL m
  refine ⟨c*B,nonlinearCost F α B L m,mul_nonneg hc.le hB,
    by unfold nonlinearCost; positivity,?_⟩
  intro f ρ r hf u hLf hρ hr hr' h
  have hg (k : ℝ) (hk : |k| < 1) : lower (F := F) u k = 0 := by
    unfold lower project
    rw [h.gap k hk,map_zero]
  have hl (l : ℝ) (hlf : |l-f| ≤ f/2) :=
    hlin grid ρ hLf hlf (lower (F := F) u)
      (project_strong (F := F) (Nat.le_succ m) h.strong) hg
  constructor
  · exact h
  · intro l hlf
    refine ⟨linear hf hc.le (abs_nonneg _) h (hl l hlf).1,?_⟩
    have ht := nonlinear he ha h1 hf hlf hL hLf hB hρ hr hr' h GraphScaleSeries.uncut
    rw [GraphScaleSeries.error_zero ha,add_zero] at ht
    exact ht
  · intro l hlf d hd hd'
    have hd0 : 0 ≤ d := by linarith
    exact ⟨linear hf hc.le (add_nonneg (abs_nonneg _) (Real.rpow_nonneg hd0 _))
      h ((hl l hlf).2 d hd hd'),nonlinear he ha h1 hf hlf hL hLf hB hρ hr hr' h
      (GraphScaleSeries.finite hχ hd)⟩

/-- Same actual wave and same constants for every order throughout the
left neighborhood of the critical frequency. -/
def Concludes (F : Front) (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    {χ : ℝ → ℝ} (hχ : Window χ) (L : ℝ) (B A J : ℕ → ℝ) (R : ℝ)
    {e : Space F 0} (s : WaveHigh.Series F he ha h1 f μ hf e) :=
  ∀ (m : ℕ) (ρ r : ℝ), 0 ≤ ρ → 0 ≤ r → 2 * Real.exp ρ * r ≤ R →
    Comparison F he ha h1 hf hχ L (B m) (A m) (J m) ρ r (graph s m r) ∧
    ∀ x (y : domain F.ε), WavePhysical.wave (s.Z 0) r x y =
      GraphIncrement.profile (StarProduct.synth grid (graph s m r) x) y


/-- Lemma 3.20(c) on the physical family in Proposition 3.18, including
finite and infinite cutoffs and the endpoint of the analytic radius. -/
theorem nl_lam_wave (ha : 0 < α) (h1 : α < 1)
    {χ : ℝ → ℝ} (hχ : Window χ) (hs : ContDiff ℝ ∞ χ) (hen : ∀ x, χ (-x) = χ x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Front, F.ε ≤ ε → ∀ h : CriticalBand.Thin α F,
      let H := CriticalWindow.critical ha h1 h 0
      ∃ he : F.ε ≤ 1/10, ∃ D : ℝ, ∃ B A J : ℕ → ℝ,
        WaveRadius.radius D ∈ Ioc (0:ℝ) 1 ∧ (∀ m, 0 ≤ B m ∧ 0 ≤ A m ∧ 0 ≤ J m) ∧
        ∀ᶠ f in 𝓝[<] H,
          let μ := WaveSpectrum.rate F ha h1 f
          f ∈ Ico (3/4*H) H ∧ μ ∈ Ioc (0:ℝ) 1 ∧
          ∃ hf : 0 < f, ∃ e, WavePhase.Symmetric F e ∧
            ∃ s : WaveHigh.Series F he ha h1 f μ hf.le e,
              WavePhysical.Solves F he ha h1 f μ hf.le (WaveRadius.radius D * μ) (s.Z 0) ∧
              Concludes F he ha h1 hχ (3/4*H) B A J (WaveRadius.radius D * μ) s := by
  obtain ⟨ε,hε,hw⟩ := WavePhysical.family ha h1
  refine ⟨ε,hε,?_⟩
  intro F hF h H
  have hH : 0 < H := (CriticalWindow.critical_spec ha h1 h le_rfl).pos
  obtain ⟨he,C,M,D,K,_,hc,hK,hfamily⟩ := hw F hF h
  let B := fun m => cost F ha h1 H (K m) m
  have hB (m : ℕ) : 0 ≤ B m := cost_nonneg F ha h1 hH.le (hK m) m
  have hL : 0 < 3/4*H := by positivity
  choose A J hA hJ hcmp using fun m => compare F he ha h1 hχ hs hen hL (hB m) m
  refine ⟨he,D,B,A,J,hc,fun m => ⟨hB m,hA m,hJ m⟩,?_⟩
  filter_upwards [hfamily] with f hfr
  obtain ⟨hf',hm,hb,hf,e,hsym,s,ht,hsol⟩ := hfr
  refine ⟨hf',hm,hf,e,hsym,s,hsol,?_⟩
  intro m ρ r hρ hr hle
  have hR := mul_le_of_le_one_left hm.1.le hc.2
  have ht' := ht m (2 * Real.exp ρ * r) ⟨by positivity,hle⟩
  obtain ⟨hi,heq⟩ := input s hb hf'.2.le (hK m) hm hR hsol hr hρ hle ht'
  have hr' : Real.exp ρ * r ≤ 1 := by linarith [hle.trans (hR.trans hm.2)]
  exact ⟨hcmp m hf.le _ hf'.1 hρ hr hr' hi,heq⟩

end Gsqg.GraphScaleWave
