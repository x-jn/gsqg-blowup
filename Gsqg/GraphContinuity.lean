module

public import Gsqg.JetCompact
public import Gsqg.GraphInitial
public import Gsqg.EvolutionContinuity
public import Gsqg.Exceptional

@[expose] public section

/-!
# Dependence of the selected graph on the data, Lemma 4.8

The space here is the actual vertical jet space on the two faces. The
generator uses the heat kernel of Lemma 2.1. We implement the selection in
the graph coordinates, identify its energy image, and use the integral
comparison on moving closed intervals. Constants are local in the positive
frequency. The source norm in the time-Lipschitz assertion is the essential
supremum, with no continuity assumption on a representative of the source.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
open Gsqg.Weighted (Front both H Pair)
open Gsqg.GraphFront Gsqg.GraphEnergy Gsqg.GraphInitial
open Gsqg.EvolutionContinuity

namespace Gsqg.GraphContinuity

abbrev Space (F : Front) (m : ℕ) := VerticalJet.Jet (both F) m

section Initial

variable (F : Front) (m : ℕ)

/-- The real-linear embedding suited to the time evolution. -/
def lift : Space F m →L[ℝ] Pair F := (iota F m).restrictScalars ℝ

theorem lift_injective : Function.Injective (lift F m) := iota_injective F m

/-- The exchange map in the graph space is multiplication by the sign. -/
def swapLinear : Space F m →ₗ[ℂ] Space F m where
  toFun := twist F m
  map_add' x y := by
    apply iota_injective F m
    simp only [twist_energy, map_add]
  map_smul' c x := by
    apply iota_injective F m
    simp only [RingHom.id_apply, map_smul, twist_energy]

def swap : Space F m →L[ℝ] Space F m :=
  ((swapLinear F m).mkContinuous 1 (fun x => by
    rw [one_mul]
    exact (norm_twist F m x).le)).restrictScalars ℝ

/-- The pairing of the two graph functions is precisely the pullback of
the indefinite bracket under ι. -/
def formLinear : Space F m →ₗ[ℝ] Space F m →ₗ[ℝ] ℂ where
  toFun x := {
    toFun y := Indefinite.bracket (Indefinite.flat (H F)) (lift F m x) (lift F m y)
    map_add' y z := by simp only [Indefinite.bracket, map_add, inner_add_right]
    map_smul' c y := by
      rw [map_smul, RingHom.id_apply, Indefinite.bracket, Indefinite.bracket,
        RCLike.real_smul_eq_coe_smul (K := ℂ) c (lift F m y), inner_smul_real_right]
  }
  map_add' x y := by
    ext z
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Indefinite.bracket, map_add, inner_add_left]
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change Indefinite.bracket _ (lift F m (c • x)) _ =
      c • Indefinite.bracket _ (lift F m x) _
    rw [map_smul, Indefinite.bracket, Indefinite.bracket,
      RCLike.real_smul_eq_coe_smul (K := ℂ) c (lift F m x), map_smul, inner_smul_real_left]

def form : Space F m →L[ℝ] Space F m →L[ℝ] ℂ :=
  (formLinear F m).mkContinuous₂ (‖lift F m‖ * ‖lift F m‖) (by
    intro x y
    refine (norm_inner_le_norm (𝕜 := ℂ) ((Indefinite.flat (H F)).op (lift F m x))
      (lift F m y)).trans ?_
    rw [flat_norm]
    refine (mul_le_mul ((lift F m).le_opNorm x) ((lift F m).le_opNorm y)
      (norm_nonneg _) (by positivity)).trans_eq ?_
    ring)

theorem form_apply (x y : Space F m) :
    form F m x y = Indefinite.bracket (Indefinite.flat (H F)) (iota F m x) (iota F m y) := rfl

/-- Initial direction of the wave in Proposition 4.6. -/
def waveMap : Space F m →L[ℝ] Space F m := Complex.I • swap F m

theorem waveMap_apply (x : Space F m) :
    iota F m (waveMap F m x) =
      Complex.I • (Indefinite.flat (H F)).op (iota F m x) := by
  change iota F m (Complex.I • twist F m x) = _
  rw [map_smul, twist_energy]

end Initial

set_option maxHeartbeats 600000

section Parameters

variable (F : Front) (m : ℕ) {α : ℝ} (hα : 0 < α) (h1 : α < 1)

/-- A compact parameter box at one positive frequency, after freezing the
common scales. The lower endpoint is strictly positive. -/
def box (δ M : ℝ) := (Icc δ M) ×ˢ (Icc (0 : ℝ) M)

set_option synthInstance.maxHeartbeats 120000 in
theorem operator_continuous {δ : ℝ} (hd : 0 < δ) (M : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => graphOperator F hα h1 m p.1 p.2) (box δ M) := by
  have hc : ContinuousOn (fun r : ℝ => (kernel hα h1 r).restrict GraphExistence.Window)
      (Icc δ M) :=
    kernel_continuousOn hα h1 (fun _ ht => hd.trans_le ht.1) continuousOn_id
  have hk := hc.comp (continuous_fst.continuousOn (s := box δ M)) (fun _ ht => ht.1)
  have hf := ((VerticalJet.prodCLM (both F) m).continuous.comp
    (field_continuous F m hα h1)).comp (continuous_snd (X := ℝ))
  exact (ContinuousLinearMap.continuous_restrictScalars ℝ).comp_continuousOn
    ((continuousOn_const.mul (Complex.continuous_ofReal.comp continuous_fst).continuousOn).smul
      (((GraphExistence.convolveJetCLM (both_local F) (VerticalJet.prodCLM _ _ (profile F m))
        (GraphExistence.flat_prod (profile_flat F m))).continuous.comp_continuousOn hk).sub
        hf.continuousOn))

private theorem compact_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ M : ℝ} {f : ℝ × ℝ → E →L[ℝ] E} (hf : ContinuousOn f (box δ M)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ box δ M, ‖f p‖ ≤ K := by
  have hc : IsCompact (box δ M) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn hf
  exact ⟨max 0 K, le_max_left _ _, fun p hp => (hK p hp).trans (le_max_right _ _)⟩

theorem operator_bounded {δ : ℝ} (hd : 0 < δ) (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ box δ M, ‖graphOperator F hα h1 m p.1 p.2‖ ≤ K :=
  compact_bound (E := Space F m) (f := fun p => graphOperator F hα h1 m p.1 p.2)
    (operator_continuous F m hα h1 hd M)

def operatorBound {δ : ℝ} (hd : 0 < δ) (M : ℝ) :=
  Classical.choose (operator_bounded F m hα h1 hd M)

end Parameters

/-- Time coefficients confined to the box at the given frequency.
The actual physical frequency is κ(t) = λ(t) k. -/
structure Coeff (δ M s b : ℝ) where
  κ : ℝ → ℝ
  B : ℝ → ℝ
  positive : 0 < δ
  contκ : ContinuousOn κ (Icc s b)
  contB : ContinuousOn B (Icc s b)
  inside : ∀ t ∈ Icc s b, (κ t, B t) ∈ box δ M

/-- Essential boundedness suffices, without a choice of point values. -/
structure Forcing (F : Front) (m : ℕ) (U s b : ℝ) where
  N : ℝ → Space F m
  nonneg : 0 ≤ U
  measurable : AEStronglyMeasurable N (volume.restrict (Ioc s b))
  bound : ∀ᵐ t ∂volume.restrict (Ioc s b), ‖N t‖ ≤ U

variable {F : Front} {m : ℕ} {α δ M U s b a τ : ℝ} (hα : 0 < α) (h1 : α < 1)

def op (F : Front) (m : ℕ) (d : Coeff δ M s b) (t : ℝ) :=
  graphOperator F hα h1 m (d.κ t) (d.B t)

def force (d : Coeff δ M s b) (N : ℝ → Space F m) (t : ℝ) :=
  (Complex.I * (d.κ t : ℂ)) • N t

private theorem cont_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : Coeff δ M s b) {f : ℝ × ℝ → E →L[ℝ] E} (hf : ContinuousOn f (box δ M)) :
    ContinuousOn (fun t => f (d.κ t,d.B t)) (Icc s b) :=
  hf.comp (d.contκ.prodMk d.contB) d.inside

theorem Coeff.op_cont (d : Coeff δ M s b) (F : Front) (m : ℕ) :
    ContinuousOn (op hα h1 F m d) (Icc s b) :=
  cont_comp (E := Space F m) d (f := fun p => graphOperator F hα h1 m p.1 p.2)
    (operator_continuous F m hα h1 d.positive M)

theorem Coeff.positiveκ (d : Coeff δ M s b) (t : ℝ) (ht : t ∈ Icc s b) : 0 < d.κ t :=
  d.positive.trans_le (d.inside t ht).1.1

theorem Coeff.nonnegativeB (d : Coeff δ M s b) (t : ℝ) (ht : t ∈ Icc s b) : 0 ≤ d.B t :=
  (d.inside t ht).2.1

theorem Coeff.force_meas (d : Coeff δ M s b) (h : Forcing F m U s b) :
    AEStronglyMeasurable (force d h.N) (volume.restrict (Ioc s b)) := by
  have hc : ContinuousOn (fun t => Complex.I * (d.κ t : ℂ)) (Ioc s b) :=
    continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (d.contκ.mono Ioc_subset_Icc_self))
  exact (hc.aestronglyMeasurable measurableSet_Ioc).smul h.measurable

theorem Coeff.force_bound (d : Coeff δ M s b) (h : Forcing F m U s b) :
    ∀ᵐ t ∂volume.restrict (Ioc s b), ‖force d h.N t‖ ≤ M * U := by
  filter_upwards [h.bound, ae_restrict_mem measurableSet_Ioc] with t ht hr
  have h' := Ioc_subset_Icc_self hr
  rw [force, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (d.positiveκ t h')]
  exact mul_le_mul (d.inside t h').1.2 ht (norm_nonneg _)
    ((d.nonnegativeB t h').trans (d.inside t h').2.2)

theorem Coeff.op_bound (d : Coeff δ M s b) (F : Front) (m : ℕ) (t : ℝ) (ht : t ∈ Icc s b) :
    ‖op hα h1 F m d t‖ ≤ operatorBound F m hα h1 d.positive M :=
  (Classical.choose_spec
    (operator_bounded F m hα h1 d.positive M)).2 (d.κ t,d.B t) (d.inside t ht)

theorem Coeff.bounds (d : Coeff δ M s b) (h : Forcing F m U s b) (hs : s ≤ b) :
    Bounds s b (operatorBound F m hα h1 d.positive M) (M * U) (op hα h1 F m d)
      (force d h.N) where
  op_nonneg := (Classical.choose_spec (operator_bounded F m hα h1 d.positive M)).1
  src_nonneg := mul_nonneg ((d.inside s (left_mem_Icc.mpr hs)).2.1.trans
    (d.inside s (left_mem_Icc.mpr hs)).2.2) h.nonneg
  op_cont := d.op_cont hα h1 F m
  src_meas := d.force_meas h
  op_bound := d.op_bound hα h1 F m
  src_bound := d.force_bound h

theorem Forcing.integrable (h : Forcing F m U s b) (hs : s ≤ b) :
    IntervalIntegrable h.N volume s b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
  exact Integrable.mono' (integrableOn_const (C := U) (s := Ioc s b)
    (μ := volume) (by simp [Real.volume_Ioc])) h.measurable h.bound

def Coeff.until (d : Coeff δ M s b) (ht : τ ≤ b) : Coeff δ M s τ where
  κ := d.κ
  B := d.B
  positive := d.positive
  contκ := d.contκ.mono (Icc_subset_Icc le_rfl ht)
  contB := d.contB.mono (Icc_subset_Icc le_rfl ht)
  inside t hr := d.inside t ⟨hr.1,hr.2.trans ht⟩

variable {N : ℝ → Space F m}

/-- The strong integral solution on the graph space, for arbitrary
prescription time and a time L¹ source. -/
def solve (d : Coeff δ M s b) (hN : IntervalIntegrable N volume s b)
    (ht : τ ∈ Icc s b) (x : Space F m) : ℝ → Space F m :=
  Classical.choose (GraphFront.exists_unique F m hα h1 d.positiveκ d.contκ d.contB hN ht x)

theorem solve_graph (d : Coeff δ M s b) (hN : IntervalIntegrable N volume s b)
    (ht : τ ∈ Icc s b) (x : Space F m) :
    GraphFront.Solution F m hα h1 d.κ d.B N s b τ x (solve hα h1 d hN ht x) :=
  (Classical.choose_spec
    (GraphFront.exists_unique F m hα h1 d.positiveκ d.contκ d.contB hN ht x)).1

theorem solve_mild (d : Coeff δ M s b) (hN : IntervalIntegrable N volume s b)
    (ht : τ ∈ Icc s b) (x : Space F m) :
    Indefinite.Mild (op hα h1 F m d) (force d N) s b τ x (solve hα h1 d hN ht x) :=
  (GraphExistence.solves_iff_mild (d.op_cont hα h1 F m)
    (GraphExistence.source_integrable (ht.1.trans ht.2) d.contκ hN) ht).mp
      (solve_graph hα h1 d hN ht x)

theorem solve_energy (d : Coeff δ M s b) (hN : IntervalIntegrable N volume s b)
    (ht : τ ∈ Icc s b) (x : Space F m) :
    GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (d.κ t) (d.B t))
      (source F m d.κ N) s b τ (iota F m x) (fun t => iota F m (solve hα h1 d hN ht x t)) :=
  to_energy d.positiveκ d.nonnegativeB (solve_graph hα h1 d hN ht x)

def forward (d : Coeff δ M s b) (hN : IntervalIntegrable N volume s b)
    (hs : s ≤ b) (x : Space F m) : ℝ → Space F m :=
  solve hα h1 d hN (left_mem_Icc.mpr hs) x

theorem forward_solution (d : Coeff δ M s b) (hN : IntervalIntegrable N volume s b)
    (hs : s ≤ b) (x : Space F m) :
    EvolutionContinuity.Solution s b (op hα h1 F m d) (force d N) x (forward hα h1 d hN hs x) :=
  let h := solve_mild hα h1 d hN (left_mem_Icc.mpr hs) x
  ⟨h.1,h.2⟩

theorem force_zero (d : Coeff δ M s b) :
    force d (fun _ => (0 : Space F m)) = (fun _ => 0) := by
  funext t
  rw [force, smul_zero]

def auxiliary (d : Coeff δ M s b) (ht : τ ∈ Icc s b) (x : Space F m) : ℝ → Space F m :=
  solve hα h1 (d.until ht.2) (N := fun _ => 0) intervalIntegrable_const (right_mem_Icc.mpr ht.1) x

theorem auxiliary_solution (d : Coeff δ M s b) (ht : τ ∈ Icc s b) (x : Space F m) :
    TerminalSolution s τ (op hα h1 F m d) (fun _ => 0) x (auxiliary hα h1 d ht x) := by
  have h := solve_mild hα h1 (d.until ht.2) (N := fun _ => 0) intervalIntegrable_const
    (right_mem_Icc.mpr ht.1) x
  rw [force_zero] at h
  refine ⟨h.1, ?_⟩
  intro t hr
  have he := h.2 t hr
  rw [intervalIntegral.integral_symm t τ, ← sub_eq_add_neg] at he
  exact he

/-- The energy trace is precisely the nonzero branch of Definition 4.3. -/
theorem trace_energy (d : Coeff δ M s b) (Y : ℝ → Space F m) (N : ℝ → Space F m) :
    iota F m (selectedInitial (lift F m) (swap F m) (form F m) s τ Y (force d N)) =
      (-(∫ t in s..τ, Indefinite.bracket (Indefinite.flat (H F)) (iota F m (Y t))
        (source F m d.κ N t))) •
        ((‖iota F m (Y s)‖ ^ 2)⁻¹ • (Indefinite.flat (H F)).op (iota F m (Y s))) := by
  have h : ∀ (c : ℝ) (x : Space F m), iota F m (c • x) = c • iota F m x :=
    fun c x => map_smul (lift F m) c x
  have hw : ∀ x, iota F m (swap F m x) = (Indefinite.flat (H F)).op (iota F m x) :=
    twist_energy F m
  simp only [selectedInitial, form_apply, force, map_smul, h, hw, source]
  rfl



/-- All three branches are solved by the same strong graph equation. -/
def initial (d : Coeff δ M s b) (N : ℝ → Space F m)
    (ht : τ ∈ Icc s b) (x : Space F m) : Space F m :=
  selectedInitial (lift F m) (swap F m) (form F m) s τ (auxiliary hα h1 d ht x) (force d N)

def selected (d : Coeff δ M s b) (hN : IntervalIntegrable N volume s b)
    (ht : τ ∈ Icc s b) (x : Space F m) : ℝ → Space F m :=
  forward hα h1 d hN (ht.1.trans ht.2) (initial hα h1 d N ht x)

theorem selected_energy (d : Coeff δ M s b) (hN : IntervalIntegrable N volume s b)
    (ht : τ ∈ Icc s b) (x : Space F m) :
    let Y t := iota F m (auxiliary hα h1 d ht x t)
    let ℱ := source F m d.κ N
    let J := Indefinite.flat (H F)
    GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (d.κ t) (d.B t))
      ℱ s b s ((-(∫ t in s..τ, Indefinite.bracket J (Y t) (ℱ t))) •
        ((‖Y s‖ ^ 2)⁻¹ • J.op (Y s))) (fun t => iota F m (selected hα h1 d hN ht x t)) := by
  have h := solve_energy hα h1 d hN (left_mem_Icc.mpr (ht.1.trans ht.2))
    (initial hα h1 d N ht x)
  unfold initial at h
  rw [trace_energy] at h
  exact h

def rawWave (d : Coeff δ M s b) (ht : τ ∈ Icc s b) (x : Space F m) : ℝ → Space F m :=
  forward hα h1 d (N := fun _ => 0) intervalIntegrable_const (ht.1.trans ht.2)
    (waveMap F m (auxiliary hα h1 d ht x s))

theorem rawWave_solution (d : Coeff δ M s b) (ht : τ ∈ Icc s b) (x : Space F m) :
    EvolutionContinuity.Solution s b (op hα h1 F m d) (fun _ => 0)
      (waveMap F m (auxiliary hα h1 d ht x s)) (rawWave hα h1 d ht x) := by
  have h := forward_solution hα h1 d (N := fun _ => 0) intervalIntegrable_const
    (ht.1.trans ht.2) (waveMap F m (auxiliary hα h1 d ht x s))
  rw [force_zero] at h
  exact h

section Moving

variable {sn : ℕ → ℝ} {dn : ∀ n, Coeff δ M (sn n) b} {d : Coeff δ M s b}
    {hn : ∀ n, Forcing F m U (sn n) b} {h : Forcing F m U s b}
    {x : Space F m} {xn : ℕ → Space F m}

/-- Even pointwise convergence of the parameters in the common box
suffices, with the left endpoint excluded. -/
structure Varies (dn : ∀ n, Coeff δ M (sn n) b) (d : Coeff δ M s b) : Prop where
  time : Tendsto sn atTop (𝓝 s)
  freq : ∀ t ∈ Ioc s b, Tendsto (fun n => (dn n).κ t) atTop (𝓝 (d.κ t))
  drift : ∀ t ∈ Ioc s b, Tendsto (fun n => (dn n).B t) atTop (𝓝 (d.B t))

private theorem cont_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Varies dn d) {f : ℝ × ℝ → E →L[ℝ] E} (hf : ContinuousOn f (box δ M))
    (t : ℝ) (ht : t ∈ Ioc s b) :
    Tendsto (fun n => f ((dn n).κ t,(dn n).B t)) atTop (𝓝 (f (d.κ t,d.B t))) := by
  have h : Tendsto (fun n => ((dn n).κ t,(dn n).B t)) atTop
      (𝓝[box δ M] (d.κ t,d.B t)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(v.freq t ht).prodMk_nhds (v.drift t ht), ?_⟩
    filter_upwards [v.time.eventually (gt_mem_nhds ht.1)] with n hr
    exact (dn n).inside t ⟨hr.le,ht.2⟩
  exact (hf _ (d.inside t (Ioc_subset_Icc_self ht))).tendsto.comp h

theorem Varies.op (v : Varies dn d) (F : Front) (m : ℕ) (t : ℝ) (ht : t ∈ Ioc s b) :
    Tendsto (fun n => op hα h1 F m (dn n) t) atTop (𝓝 (op hα h1 F m d t)) :=
  cont_param (E := Space F m) v (f := fun p => graphOperator F hα h1 m p.1 p.2)
    (operator_continuous F m hα h1 d.positive M) t ht

theorem Varies.forcing (v : Varies dn d)
    (hN : ∀ᵐ r ∂volume.restrict (Ioc s b), Tendsto (fun n => (hn n).N r) atTop (𝓝 (h.N r))) :
    ∀ᵐ r ∂volume.restrict (Ioc s b),
      Tendsto (fun n => force (dn n) (hn n).N r) atTop (𝓝 (force d h.N r)) := by
  filter_upwards [hN, ae_restrict_mem measurableSet_Ioc] with r h' hr
  exact (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
    (v.freq r hr))).smul h'

/-- Lemma 4.8(ii) for the zero trace branch. -/
theorem stable_zero (v : Varies dn d) (hm : ∀ n, sn n ∈ Icc a b) (hs : s ∈ Icc a b)
    (hN : ∀ᵐ r ∂volume.restrict (Ioc s b), Tendsto (fun n => (hn n).N r) atTop (𝓝 (h.N r))) :
    StableFamily a b (fun n => extend (sn n) (forward hα h1 (dn n)
      ((hn n).integrable (hm n).2) (hm n).2 0))
      (extend s (forward hα h1 d (h.integrable hs.2) hs.2 0)) :=
  zero_branch_stable
    (fun n => forward_solution hα h1 (dn n) ((hn n).integrable (hm n).2) (hm n).2 0)
    (forward_solution hα h1 d (h.integrable hs.2) hs.2 0)
    (fun n => (dn n).bounds hα h1 (hn n) (hm n).2) (d.bounds hα h1 h hs.2)
    hm hs v.time (v.op hα h1 F m) (v.forcing hN)

/-- Lemma 4.8(ii) for both auxiliary terminal times, using actual
generators on the two faces and graph traces of the energy selection. -/
theorem stable_selected (v : Varies dn d) (ht : τ ≤ b)
    (hm : ∀ n, sn n ∈ Icc a τ) (hs : s ∈ Icc a τ)
    (hx : Tendsto xn atTop (𝓝 x)) (hx0 : x ≠ 0)
    (hN : ∀ᵐ r ∂volume.restrict (Ioc s b), Tendsto (fun n => (hn n).N r) atTop (𝓝 (h.N r))) :
    StableFamily a b (fun n => extend (sn n) (selected hα h1 (dn n)
      ((hn n).integrable ((hm n).2.trans ht)) ⟨(hm n).2,ht⟩ (xn n)))
      (extend s (selected hα h1 d (h.integrable (hs.2.trans ht)) ⟨hs.2,ht⟩ x)) :=
  selected_branch_stable (lift F m) (lift_injective F m) (swap F m) (form F m) ht
    (fun n => auxiliary_solution hα h1 (dn n) ⟨(hm n).2,ht⟩ (xn n))
    (auxiliary_solution hα h1 d ⟨hs.2,ht⟩ x)
    (fun n => forward_solution hα h1 (dn n) ((hn n).integrable ((hm n).2.trans ht))
      ((hm n).2.trans ht) _)
    (forward_solution hα h1 d (h.integrable (hs.2.trans ht)) (hs.2.trans ht) _)
    (fun n => (dn n).bounds hα h1 (hn n) ((hm n).2.trans ht))
    (d.bounds hα h1 h (hs.2.trans ht)) hm hs v.time hx hx0 (v.op hα h1 F m) (v.forcing hN)

theorem Coeff.homogeneous (d : Coeff δ M s b) (F : Front) (m : ℕ) :
    Bounds s b (operatorBound F m hα h1 d.positive M) 0 (op hα h1 F m d) (fun _ => 0) where
  op_nonneg := (Classical.choose_spec (operator_bounded F m hα h1 d.positive M)).1
  src_nonneg := le_rfl
  op_cont := d.op_cont hα h1 F m
  src_meas := aestronglyMeasurable_const
  op_bound := d.op_bound hα h1 F m
  src_bound := Eventually.of_forall fun _ => (norm_zero).le

/-- The wave at frequency one. The real functional is the fixed terminal
coefficient and the scalar is the prescribed value in Proposition 4.6. -/
theorem stable_wave (v : Varies dn d) (ht : τ ≤ b)
    (hm : ∀ n, sn n ∈ Icc a τ) (hs : s ∈ Icc a τ)
    (hx : Tendsto xn atTop (𝓝 x)) (q : Space F m →L[ℝ] ℝ) (c : ℝ)
    (hd : q (rawWave hα h1 d ⟨hs.2,ht⟩ x b) ≠ 0)
    (hdn : ∀ n, q (rawWave hα h1 (dn n) ⟨(hm n).2,ht⟩ (xn n) b) ≠ 0) :
    let Wn n := rawWave hα h1 (dn n) ⟨(hm n).2,ht⟩ (xn n)
    let W := rawWave hα h1 d ⟨hs.2,ht⟩ x
    StableFamily a b (fun n => extend (sn n) (fun t => (c / q (Wn n b)) • Wn n t))
      (extend s (fun t => (c / q (W b)) • W t)) ∧
      (∀ n, q ((c / q (Wn n b)) • Wn n b) = c) ∧ q ((c / q (W b)) • W b) = c :=
  wave_stable (waveMap F m) q c ht
    (fun n => auxiliary_solution hα h1 (dn n) ⟨(hm n).2,ht⟩ (xn n))
    (auxiliary_solution hα h1 d ⟨hs.2,ht⟩ x)
    (fun n => rawWave_solution hα h1 (dn n) ⟨(hm n).2,ht⟩ (xn n))
    (rawWave_solution hα h1 d ⟨hs.2,ht⟩ x)
    (fun n => (dn n).homogeneous hα h1 F m) (d.homogeneous hα h1 F m)
    hm hs v.time hx (v.op hα h1 F m) hd hdn

end Moving



section Branch

open Exceptional

/-- The trace for all branches, including the early terminal time. Only
one of the two terminal vectors is used for each pair of data and mode. -/
def branchTrace (d : Coeff δ M s b) (N : ℝ → Space F m)
    (ht : τ ∈ Icc s b) (x : Space F m) : Branch → Space F m
  | .zeroInitial => 0
  | .terminalZero => initial hα h1 d N (right_mem_Icc.mpr (ht.1.trans ht.2)) x
  | .terminalEarly => initial hα h1 d N ht x

def selector (d : Coeff δ M s b) (hN : IntervalIntegrable N volume s b)
    (ht : τ ∈ Icc s b) (x : Space F m) (D : Parameters) (k : ℝ) : ℝ → Space F m :=
  forward hα h1 d hN (ht.1.trans ht.2) (branchTrace hα h1 d N ht x (D.branch k))

variable {sn : ℕ → ℝ} {dn : ∀ n, Coeff δ M (sn n) b} {d : Coeff δ M s b}
    {hn : ∀ n, Forcing F m U (sn n) b} {h : Forcing F m U s b}
    {x : Space F m} {xn : ℕ → Space F m}

theorem initial_tendsto (v : Varies dn d) (ht : τ ≤ b)
    (hm : ∀ n, sn n ∈ Icc a τ) (hs : s ∈ Icc a τ)
    (hx : Tendsto xn atTop (𝓝 x)) (hx0 : x ≠ 0)
    (hN : ∀ᵐ r ∂volume.restrict (Ioc s b), Tendsto (fun n => (hn n).N r) atTop (𝓝 (h.N r))) :
    Tendsto (fun n => initial hα h1 (dn n) (hn n).N ⟨(hm n).2,ht⟩ (xn n))
      atTop (𝓝 (initial hα h1 d h.N ⟨hs.2,ht⟩ x)) :=
  selectedInitial_tendsto (lift F m) (lift_injective F m) (swap F m) (form F m) ht
    (fun n => auxiliary_solution hα h1 (dn n) ⟨(hm n).2,ht⟩ (xn n))
    (auxiliary_solution hα h1 d ⟨hs.2,ht⟩ x)
    (fun n => (dn n).bounds hα h1 (hn n) ((hm n).2.trans ht))
    (d.bounds hα h1 h (hs.2.trans ht)) hm hs v.time hx hx0 (v.op hα h1 F m) (v.forcing hN)

/-- Spectral inputs to Lemma 4.8(ii) on the eventually selected branch.
The extra derivative is needed only for terminal data. -/
structure TerminalLimit (xn : ℕ → Space F m) (x : Space F m) : Prop where
  bounded : ∃ C : ℝ, ∀ n, ∃ y : Space F (m+1),
      ‖y‖ ≤ C ∧ GraphFront.lower F (Nat.le_succ m) y = xn n
  energy : Tendsto (fun n => iota F m (xn n)) atTop (𝓝 (iota F m x))
  nonzero : iota F m x ≠ 0

theorem TerminalLimit.graph (H : TerminalLimit xn x) : Tendsto xn atTop (𝓝 x) :=
  JetCompact.tendsto_of_energy F m x xn H.bounded H.energy

theorem TerminalLimit.graph_ne (H : TerminalLimit xn x) : x ≠ 0 :=
  fun he => H.nonzero (he.symm ▸ map_zero (iota F m))

/-- Lemma 4.8(ii), with the branch allowed to change along the sequence.
An arbitrary finite prefix of the sequence is included in the common
Lipschitz constant. No terminal hypotheses are used on the zero branch. -/
theorem stable_selector (v : Varies dn d) (ht : τ ≤ b)
    (hm : ∀ n, sn n ∈ Icc a τ) (hs : s ∈ Icc a τ)
    (hN : ∀ᵐ r ∂volume.restrict (Ioc s b), Tendsto (fun n => (hn n).N r) atTop (𝓝 (h.N r)))
    {D : Parameters} {Dn : ℕ → Parameters} {k : ℝ} (hk : 0 < k) (hreg : k ∉ D.exceptional)
    (hcut : Tendsto (fun n => (Dn n).k₁) atTop (𝓝 D.k₁))
    (hrate : Tendsto (fun n => (Dn n).σ k) atTop (𝓝 (D.σ k)))
    (hg : Tendsto (fun n => (Dn n).h) atTop (𝓝 D.h))
    (hstretch : Tendsto (fun n => (Dn n).stretchE) atTop (𝓝 D.stretchE))
    (hκ : Tendsto (fun n => (Dn n).κe) atTop (𝓝 D.κe))
    (hx : D.branch k ≠ .zeroInitial → TerminalLimit xn x) :
    StableFamily a b
      (fun n => extend (sn n) (selector hα h1 (dn n)
        ((hn n).integrable ((hm n).2.trans ht)) ⟨(hm n).2,ht⟩ (xn n) (Dn n) k))
      (extend s (selector hα h1 d (h.integrable (hs.2.trans ht)) ⟨hs.2,ht⟩ x D k)) := by
  have hm' : ∀ n, sn n ∈ Icc a b := fun n => ⟨(hm n).1,(hm n).2.trans ht⟩
  have hs' : s ∈ Icc a b := ⟨hs.1,hs.2.trans ht⟩
  have hbranch := branch_eventually (F := Dn) hk hreg tendsto_const_nhds
    hcut hrate hg hstretch hκ
  let Xn n r := branchTrace hα h1 (dn n) (hn n).N ⟨(hm n).2,ht⟩ (xn n) r
  let X r := branchTrace hα h1 d h.N ⟨hs.2,ht⟩ x r
  have hX : Tendsto (fun n => Xn n ((Dn n).branch k)) atTop (𝓝 (X (D.branch k))) := by
    refine Tendsto.congr' (f₁ := fun n => Xn n (D.branch k))
      (hbranch.mono fun n hn' => congrArg (Xn n) hn'.symm) ?_
    cases he : D.branch k with
    | zeroInitial => exact tendsto_const_nhds
    | terminalZero =>
      have hv := hx (by rw [he]; intro h'; cases h')
      exact initial_tendsto hα h1 v le_rfl hm' hs' hv.graph hv.graph_ne hN
    | terminalEarly =>
      have hv := hx (by rw [he]; intro h'; cases h')
      exact initial_tendsto hα h1 v ht hm hs hv.graph hv.graph_ne hN
  have hfn := fun n => forward_solution hα h1 (dn n) ((hn n).integrable (hm' n).2)
    (hm' n).2 (Xn n ((Dn n).branch k))
  have hf := forward_solution hα h1 d (h.integrable hs'.2) hs'.2 (X (D.branch k))
  have hbn := fun n => (dn n).bounds hα h1 (hn n) (hm' n).2
  have hb := d.bounds hα h1 h hs'.2
  exact ⟨uniform_convergence hfn hf hbn hb hm' hs' v.time hX (v.op hα h1 F m) (v.forcing hN),
    uniform_lipschitz hfn hf hbn hb hm' hs' hX⟩

end Branch



section Physical

/-- The bounded stretch and shear on one physical time interval. The
endpoints of their ranges can depend on the fixed scales. -/
structure Slab (l U s b : ℝ) where
  stretch : ℝ → ℝ
  shear : ℝ → ℝ
  positive : 0 < l
  stretch_cont : ContinuousOn stretch (Icc s b)
  shear_cont : ContinuousOn shear (Icc s b)
  stretch_bounds : MapsTo stretch (Icc s b) (Icc l U)
  shear_bounds : MapsTo shear (Icc s b) (Icc 0 U)

variable {l lo hi k : ℝ}

/-- Uniform parameter box on any compact subinterval of positive modes. -/
def Slab.atMode (w : Slab l U s b) (hl : 0 < lo) (hk : k ∈ Icc lo hi) :
    Coeff (l * lo) (max U (U * hi)) s b where
  κ t := w.stretch t * k
  B := w.shear
  positive := mul_pos w.positive hl
  contκ := w.stretch_cont.mul continuousOn_const
  contB := w.shear_cont
  inside t ht := by
    have ht₁ := w.stretch_bounds ht
    have ht₂ := w.shear_bounds ht
    have hu := w.positive.le.trans (ht₁.1.trans ht₁.2)
    exact ⟨⟨mul_le_mul ht₁.1 hk.1 hl.le (w.positive.le.trans ht₁.1),
      (mul_le_mul ht₁.2 hk.2 (hl.le.trans hk.1) hu).trans (le_max_right _ _)⟩,
      ht₂.1, ht₂.2.trans (le_max_left _ _)⟩

theorem Slab.varies {sn kn : ℕ → ℝ} {wn : ∀ n, Slab l U (sn n) b} {w : Slab l U s b}
    (hlo : 0 < lo) (hkn : ∀ n, kn n ∈ Icc lo hi) (hk : k ∈ Icc lo hi)
    (hsn : Tendsto sn atTop (𝓝 s)) (hkn' : Tendsto kn atTop (𝓝 k))
    (hstretch : ∀ t ∈ Ioc s b, Tendsto (fun n => (wn n).stretch t) atTop (𝓝 (w.stretch t)))
    (hB : ∀ t ∈ Ioc s b, Tendsto (fun n => (wn n).shear t) atTop (𝓝 (w.shear t))) :
    Varies (fun n => (wn n).atMode hlo (hkn n)) (w.atMode hlo hk) :=
  ⟨hsn, fun t ht => (hstretch t ht).mul hkn', hB⟩

end Physical

end Gsqg.GraphContinuity
