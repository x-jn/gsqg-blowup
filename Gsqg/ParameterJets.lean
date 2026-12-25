module

public import Gsqg.SlowContinuous
public import Gsqg.VariableBounds

@[expose] public section

/-!
# Parameter paths for every order of the vertical Leibniz formula

In Remark 3.2 each distribution of derivatives can have a different pair
of free slots. Take input suprema inside the frequency integrals, but
use the actual scale and profiles at a common time in the output bound.
Push the true jet on a compact exhaustion. Uniqueness of the set integrals
identifies each coordinate with the corresponding finite sum of pushed
modes simultaneously in time and order.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Gsqg.ParameterJets

open VerticalJet (Jet component)
open ModeLeibniz (degree_le plus minus)
open Multilinear (weight mode majorant strip phase)
open CauchyKernel (coefficient)
open Push (FrequencyMeasure Represents represents_of_tests)
open VariableBounds (PathOutput StarPath composite)

set_option maxHeartbeats 850000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 120000

variable {n m : ℕ} {T : Type*} [TopologicalSpace T] {E : Set ℝ}
    [CompactSpace E] {μ : Measure ℝ}

abbrev Index (n r : ℕ) :=
  ↥(Finset.piAntidiag (Finset.univ : Finset (Option (Fin n))) r)

def order {r : ℕ} (a : Index n r) (i : Fin n) := a.val (some i)

def multiplicity {r : ℕ} (a : Index n r) : ℂ := Nat.multinomial Finset.univ a.val

theorem total {r : ℕ} (a : Index n r) : (∑ j, a.val j) = r :=
  (Finset.mem_piAntidiag.mp a.property).1

theorem degree (r : Fin (m+1)) (a : Index n r.val) (j : Option (Fin n)) :
    a.val j ≤ m :=
  (degree_le _ _).trans ((total a).trans_le (Nat.le_of_lt_succ r.isLt))

structure Input (T : Type*) [TopologicalSpace T] (E : Set ℝ) [CompactSpace E] (n m : ℕ) where
  base : ModeIntegral.Family (Fin n) E m
  lam : T → ℝ
  A : T → Fin n → ℝ → Jet E m
  positive : ∀ t, 0 ≤ lam t
  scale : Continuous lam
  continuous : ∀ i k, Continuous (fun t => A t i k)
  measurable : ∀ t i, StronglyMeasurable (A t i)

namespace Input

variable (P : Input T E n m)

def atTime (t : T) : ModeIntegral.Family (Fin n) E m :=
  { P.base with
    lambda := P.lam t
    A := P.A t
    scale := P.positive t
    measurable := P.measurable t }

def jet (k : Fin n → ℝ) : C(T,Jet E m) :=
  ⟨fun t => (P.atTime t).coefficientJet 0 k,
    SlowContinuous.continuous P.atTime (fun _ => k)
      (α := P.base.α) (χ := P.base.χ) (c := P.base.c) (q := P.base.q)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      P.scale continuous_const (fun i => P.continuous i _)⟩

def height (r : Fin (m+1)) (a : Index n r.val) : C(E,ℂ) :=
  ⟨fun y => iteratedDeriv (a.val none) P.base.q y,
    (P.base.regular.continuous_iteratedDeriv _ (Nat.cast_le.mpr
      (degree r a none))).comp continuous_subtypeVal⟩

def kernel (r : Fin (m+1)) (a : Index n r.val) :=
  coefficient (Fintype.card (Fin n)-1) P.base.α P.base.c P.base.χ
    (iteratedDeriv (a.val none) P.base.q)

def amplitudes (r : Fin (m+1)) (a : Index n r.val) (t : T) :=
  KernelFubini.scalar (m := fun _ => m) (P.A t) (order a)

def size (d : Fin n → ℕ) (s : Finset (Fin n)) (t : T) :=
  KernelFubini.size (m := fun _ => m) (P.A t) d s

theorem size_continuous (d : Fin n → ℕ) (s : Finset (Fin n)) (i : Fin n) (k : ℝ) :
    Continuous fun t => P.size d s t i k := by
  unfold size KernelFubini.size KernelFubini.amplitude
  apply Continuous.add ((component E m (d i)).continuous.comp (P.continuous i k)).norm
  by_cases hi : i ∈ s
  · simp only [KernelFubini.slope,ite_eq_left hi]
    exact ((component E m (d i+1)).continuous.comp (P.continuous i k)).norm
  · simp only [KernelFubini.slope,ite_eq_right hi]
    exact continuous_const

theorem size_measurable (d : Fin n → ℕ) (s : Finset (Fin n)) (i : Fin n) (t : T) :
    Measurable (P.size d s t i) := by
  unfold size KernelFubini.size KernelFubini.amplitude
  have h (j : ℕ) : Measurable (fun k => ‖component E m j (P.A t i k)‖) :=
    ((component E m j).continuous.comp_stronglyMeasurable (P.measurable t i)).norm.measurable
  by_cases hi : i ∈ s
  · simp only [KernelFubini.slope,ite_eq_left hi]
    exact (h _).add (h _)
  · simp only [KernelFubini.slope,ite_eq_right hi,norm_zero,add_zero]
    exact h _

/-- Each input index of total degree at most m occurs in a top-order term,
with the remaining derivatives placed on q. -/
structure Domain (μ : Measure ℝ) where
  slots : (Fin n → ℕ) → Finset (Fin n)
  g : (Fin n → ℕ) → Fin n → ℝ → ℝ
  free : ∀ d, (∑ i, d i) ≤ m → (slots d).card + 2 = Fintype.card (Fin n)
  order_lt : ∀ d, (∑ i, d i) ≤ m → ∀ i ∈ slots d, d i < m
  major : ∀ d, (∑ i, d i) ≤ m → ∀ i k t,
    weight (slots d) (P.lam t) (P.size d (slots d) t) i k ≤ g d i k
  finite : ∀ d, (∑ i, d i) ≤ m → ∀ i, Integrable (g d i) μ

variable (H : P.Domain μ)

theorem order_sum (r : Fin (m+1)) (a : Index n r.val) : (∑ i, order a i) ≤ m := by
  have h := total a
  rw [Fintype.sum_option] at h
  unfold order
  exact (Nat.le_add_left ..).trans (h.trans_le (Nat.le_of_lt_succ r.isLt))

theorem inputs (r : Fin (m+1)) (a : Index n r.val) (t : T) :
    ∀ y ∈ E, Multilinear.Inputs μ (H.slots (order a)) (P.lam t) y E
      (P.amplitudes r a t) (P.size (order a) (H.slots (order a)) t) := by
  let d := order a
  let s := H.slots d
  have hd := order_sum r a
  have hg : KernelFubini.Geometry E (plus P.base.ε) (minus P.base.ε) :=
    KernelFubini.geometry_intervals P.base.small P.base.upper rfl rfl P.base.shape
  have hi (i : Fin n) : Integrable
      (fun k => weight s (P.lam t) (P.size d s t) i k) μ := by
    apply (H.finite d hd i).mono'
    · have hm := P.size_measurable d s i t
      apply Measurable.aestronglyMeasurable
      by_cases h : i ∈ s <;> simp only [weight,h,↓reduceIte] <;> fun_prop
    · refine ae_of_all _ fun k => ?_
      have hn : 0 ≤ weight s (P.lam t) (P.size d s t) i k := by
        have h := P.positive t
        unfold weight size KernelFubini.size
        split <;> positivity
      rw [Real.norm_of_nonneg hn]
      exact H.major d hd i k t
  refine KernelFubini.inputs (m := fun _ => m) (P.A t) d hg (H.free d hd)
    (H.order_lt d hd) (P.positive t) (P.measurable t) ?_ ?_
  · intro i h
    change i ∉ s at h
    simpa only [weight,size,KernelFubini.size,KernelFubini.amplitude,KernelFubini.slope,
      ite_eq_right h,norm_zero,add_zero] using hi i
  · intro i h
    change i ∈ s at h
    simpa only [weight,size,KernelFubini.size,KernelFubini.amplitude,KernelFubini.slope,
      ite_eq_left h] using hi i

variable [Nonempty T]

theorem family (r : Fin (m+1)) (a : Index n r.val) :
    VariableBounds.Family μ (H.slots (order a)) E P.base.α (P.base.c * ‖P.height r a‖)
      (P.kernel r a) P.lam (P.amplitudes r a) (P.size (order a) (H.slots (order a)))
      (H.g (order a)) := by
  have hq := P.base.regular.continuous_iteratedDeriv _ (Nat.cast_le.mpr (degree r a none))
  have hs : ∀ y ∉ E, iteratedDeriv (a.val none) P.base.q y = 0 :=
    fun _ hy => P.base.support_iterated (degree r a none) hy
  have hb (y : ℝ) : ‖iteratedDeriv (a.val none) P.base.q y‖ ≤ ‖P.height r a‖ := by
    by_cases hy : y ∈ E
    · exact (P.height r a).norm_coe_le_norm ⟨_,hy⟩
    rw [hs _ hy,norm_zero]
    exact norm_nonneg _
  refine ⟨P.base.alpha_pos,P.base.alpha_lt,P.scale,P.inputs H r a,?_,?_,?_,
    H.major _ (order_sum r a),H.finite _ (order_sum r a)⟩
  · intro y hy
    exact CauchyKernel.coefficient_bound_card P.base.alpha_pos P.base.alpha_lt P.base.nonneg
      P.base.cutoff P.base.cutoff_bound hq hb hs (P.inputs H r a (Classical.arbitrary T) y hy)
  · intro i k
    rw [continuousOn_iff_continuous_domRestrict]
    let f := fun z : ↥(univ ×ˢ E : Set (T × ℝ)) =>
      component E m (order a i) (P.A z.val.1 i k)
    have hf : Continuous f := ((component E m (order a i)).continuous.comp
      (P.continuous i k)).comp (continuous_fst.comp continuous_subtypeVal)
    have hv : Continuous (fun z : ↥(univ ×ˢ E : Set (T × ℝ)) => (⟨z.val.2,z.property.2⟩ : E)) :=
      (continuous_snd.comp continuous_subtypeVal).subtype_mk _
    apply (hf.eval hv).congr
    intro z
    exact (ModeContinuity.ext_apply _ z.property.2).symm
  · intro z
    exact (CauchyKernel.coefficient_continuous _ _ _ _ hq z).continuousOn

variable [SigmaFinite μ] [SecondCountableTopology T]

omit [SigmaFinite μ] in
theorem branch (r : Fin (m+1)) (a : Index n r.val) (k : Fin n → ℝ) (t : T) (y : E) :
    (P.family H r a).modes k t y = (P.atTime t).term a.val 0 k y := by
  change mode (P.kernel r a y) (P.lam t) y (P.amplitudes r a t) k = _
  have he : P.amplitudes r a t = fun i u => Compactness.rep
      (component E m (a.val (some i)) ((P.atTime t).A i u)) := by
    funext i u
    exact KernelFubini.ext_eq_rep _
  rw [he,ModeIntegral.Family.term,Multilinear.spectral,mul_zero,phase,Complex.ofReal_zero,
    mul_zero,Complex.exp_zero,one_mul]
  rfl

omit [SigmaFinite μ] in
theorem coordinate (k : Fin n → ℝ) (t : T) (r : Fin (m+1)) :
    component E m r.val (P.jet k t) =
      ∑ a : Index n r.val, multiplicity a • (P.family H r a).modes k t := by
  ext y
  change component E m r.val ((P.atTime t).coefficientJet 0 k) y = _
  rw [(P.atTime t).coefficientJet_leibniz (Nat.le_of_lt_succ r.isLt), ← Finset.sum_attach,
    sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_apply,smul_eq_mul,P.branch H]
  rfl

variable [T2Space T]
local instance compactPiece (K : CompactExhaustion T) (j : ℕ) : CompactSpace (K j) :=
  isCompact_iff_compactSpace.mp (K.isCompact j)
local notation "μₙ" => Measure.pi (fun _ : Fin n => μ)

include P in
omit [Nonempty T] [T2Space T] [SecondCountableTopology T] in
theorem nonempty : Nonempty E := by
  exact ⟨⟨1,P.base.shape.ge (Or.inl
    ⟨by linarith [P.base.small],by linarith [P.base.small]⟩)⟩⟩

theorem mode_integrable (K : CompactExhaustion T) (j : ℕ)
    (r : Fin (m+1)) (a : Index n r.val) :
    Integrable (fun k => ((P.family H r a).modes k).restrict (K j)) μₙ := by
  let W := P.family H r a
  let u := H.g (order a)
  let q := P.base.c * ‖P.height r a‖ * 8 ^ Fintype.card (Fin n) *
    ∫ z, majorant P.base.α z ∂strip
  have hc := P.base.nonneg
  have hq : 0 ≤ q := mul_nonneg (by positivity) (integral_nonneg (Multilinear.majorant_nonneg _))
  have hfin : ∀ i, Integrable (u i) μ := W.integrable
  refine ((Integrable.fin_nat_prod hfin).mul_const q).mono' (W.modes_measurable K j) ?_
  refine ae_of_all _ fun k => ?_
  obtain ⟨y₀⟩ := P.nonempty
  have hpos (t : T) (i : Fin n) : 0 ≤ weight (H.slots (order a)) (P.lam t)
      (P.size (order a) (H.slots (order a)) t) i (k i) := by
    have h := W.weight_bounds t y₀ i (k i)
    exact h.1.trans h.2.1
  have hg : 0 ≤ ∏ i, u i (k i) :=
    Finset.prod_nonneg fun i _ => (hpos (Classical.arbitrary T) i).trans (W.sup _ _ _)
  apply (ContinuousMap.norm_le _ (mul_nonneg hg hq)).mpr
  intro t
  apply (ContinuousMap.norm_le _ (mul_nonneg hg hq)).mpr
  intro y
  exact (Multilinear.mode_estimate 0 W.alpha_pos W.alpha_lt (W.inputs t.val y y.property)
    (W.kernel y y.property) k).2.trans (mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod₀ (fun i _ => hpos t.val i) (fun i _ => W.sup i _ _)) hq)

include H in
theorem coordinate_integrable (K : CompactExhaustion T) (j : ℕ) (r : Fin (m+1)) :
    Integrable (fun k => (component E m r.val).compLeftContinuous ℂ (K j)
      ((P.jet k).restrict (K j))) μₙ := by
  have heq : (fun k => (component E m r.val).compLeftContinuous ℂ (K j)
      ((P.jet k).restrict (K j))) =
      fun k => ∑ a : Index n r.val, multiplicity a •
        ((P.family H r a).modes k).restrict (K j) := by
    funext k
    apply ContinuousMap.ext
    intro t
    rw [sum_apply]
    exact P.coordinate H k t.val r
  rw [heq]
  exact integrable_finsetSum Finset.univ (f := fun a k => multiplicity a •
    ((P.family H r a).modes k).restrict (K j)) fun a _ =>
    (P.mode_integrable H K j r a).smul (multiplicity a)

include H in
/-- Integrate in the uniform topology on each compact parameter piece,
retaining the compatibility constraints between adjacent derivatives. -/
theorem jet_integrable (K : CompactExhaustion T) (j : ℕ) :
    Integrable (fun k => (P.jet k).restrict (K j)) μₙ := by
  let L := (component E m 0).compLeftContinuous ℂ (K j)
  let R := (component E m m).compLeftContinuous ℂ (K j)
  let M := fun k => (P.jet k).restrict (K j)
  have hL : Integrable (fun k => L (M k)) μₙ := P.coordinate_integrable H K j 0
  have hR : Integrable (fun k => R (M k)) μₙ := P.coordinate_integrable H K j (Fin.last m)
  obtain ⟨C,hC,hb⟩ := ModeIntegral.interpolation P.base.shape P.base.small m
  have hu (u : C(K j,Jet E m)) : ‖u‖ ≤ C * (‖L u‖ + ‖R u‖) := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    exact (hb (u t)).trans (mul_le_mul_of_nonneg_left
      (add_le_add ((L u).norm_coe_le_norm t) ((R u).norm_coe_le_norm t)) hC)
  have hanti : AntilipschitzWith ⟨2*C,by positivity⟩
      (fun u : C(K j,Jet E m) => (L u,R u)) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro u v
    rw [dist_eq_norm,dist_eq_norm]
    refine (hu (u-v)).trans ?_
    simp only [map_sub,Prod.mk_sub_mk,Prod.norm_def]
    set a := ‖L u - L v‖
    set b := ‖R u - R v‖
    change C*(a+b) ≤ 2*C*max a b
    linarith only [mul_le_mul_of_nonneg_left (le_max_left a b) hC,
      mul_le_mul_of_nonneg_left (le_max_right a b) hC]
  have h := hanti.isEmbedding (L.continuous.prodMk R.continuous)
  refine ((hL.norm.add hR.norm).const_mul C).mono' ?_ (ae_of_all _ fun k => hu (M k))
  exact h.aestronglyMeasurable_comp_iff.mp (hL.1.prodMk hR.1)

structure Pushed (K : CompactExhaustion T) (G : ℝ → C(T,Jet E m)) : Prop where
  compact : ∀ j, Integrable (fun k => (G k).restrict (K j)) μ
  regions : ∀ j, Represents μ (fun k => (P.jet k).restrict (K j))
    (fun k => (G k).restrict (K j))
  integral : ∀ t, Integrable (fun k => G k t) μ
  tests : ∀ t, ∀ φ : ℝ → ℂ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
    (∫ k, φ (∑ i, k i) • P.jet k t ∂μₙ) = ∫ x, φ x • G x t ∂μ

include H in
theorem push (hm : FrequencyMeasure μ) (K : CompactExhaustion T) :
    ∃ G : ℝ → C(T,Jet E m), P.Pushed (μ := μ) K G := by
  have hi := P.jet_integrable H K
  have hS : Measurable (fun k : Fin n → ℝ => ∑ i, k i) := by fun_prop
  choose G ho ht _ using fun j => Push.push hS (hm.map_sum_ac n) (hi j)
  have hr := fun j => represents_of_tests (ht j)
  obtain ⟨X,hX⟩ := Push.glue K P.jet G hi ho hr
  have hcomp (j : ℕ) : Integrable (fun k => (X k).restrict (K j)) μ := by
    apply (ho j).congr
    filter_upwards [hX] with k hk using (hk j).symm
  refine ⟨X,hcomp,?_,?_,?_⟩
  · intro j s hs
    refine Eq.trans (integral_congr_ae ?_) (hr j s hs)
    filter_upwards [ae_restrict_of_ae hX] with k hk using hk j
  · intro t
    obtain ⟨j,hj⟩ := K.exists_mem t
    exact (ContinuousMap.evalCLM ℂ (M := Jet E m) (⟨t,hj⟩ : K j)).integrable_comp (hcomp j)
  · intro t φ hφ hb
    obtain ⟨j,hj⟩ := K.exists_mem t
    let u : K j := ⟨t,hj⟩
    have hM : Integrable (fun k => φ (∑ i, k i) • (P.jet k).restrict (K j)) μₙ :=
      (hi j).bdd_smul (φ := fun k : Fin n → ℝ => φ (∑ i, k i)) 1
        (hφ.comp hS).aestronglyMeasurable (ae_of_all _ fun k => hb _)
    have hN : Integrable (fun k => φ k • G j k) μ :=
      (ho j).bdd_smul (φ := φ) 1 hφ.aestronglyMeasurable (ae_of_all _ hb)
    have he := congrArg (fun f : C(K j,Jet E m) => f u) (ht j φ hφ hb)
    rw [ContinuousMap.integral_apply hM u,ContinuousMap.integral_apply hN u] at he
    refine he.trans (integral_congr_ae ?_)
    filter_upwards [hX] with k hk
    rw [← hk j]
    rfl

variable {P} {K : CompactExhaustion T} {G : ℝ → C(T,Jet E m)}

omit [Nonempty T] [SigmaFinite μ] [SecondCountableTopology T] [T2Space T] in
theorem Pushed.inversion (h : P.Pushed (μ := μ) K G) (t : T) (x : ℝ) :
    (∫ k, (P.atTime t).coefficientJet x k ∂μₙ) =
      ∫ k, phase (k*x) • G k t ∂μ := by
  have he := h.tests t (fun k => phase (k*x)) (by unfold phase; fun_prop)
    (fun _ => (Multilinear.norm_phase _).le)
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards with k
  simp [jet,ModeIntegral.Family.coefficientJet,phase]

abbrev Terms (n m : ℕ) (T : Type*) [TopologicalSpace T] (E : Set ℝ) :=
  ∀ r : Fin (m+1), Index n r.val → ℝ → C(T,C(E,ℂ))

variable {H : P.Domain μ} {V : Terms n m T E}

theorem Pushed.equal_at (h : P.Pushed (μ := μ) K G)
    (out : ∀ r a, PathOutput μ (P.family H r a).modes (V r a))
    (t : T) (r : Fin (m+1)) :
    ∀ᵐ x ∂μ, component E m r.val (G x t) =
      ∑ a : Index n r.val, multiplicity a • V r a x t := by
  let L := component E m r.val
  obtain ⟨j,hj⟩ := K.exists_mem t
  have hi : Integrable (fun k => P.jet k t) μₙ := by
    exact (ContinuousMap.evalCLM ℂ (M := Jet E m) (⟨t,hj⟩ : K j)).integrable_comp
      (P.jet_integrable H K j)
  have ho (a : Index n r.val) :
      Integrable (fun x => multiplicity a • V r a x t) μ :=
    ((out r a).output t).smul (multiplicity a)
  have hv (a : Index n r.val) :
      Integrable (fun k => multiplicity a • (P.family H r a).modes k t) μₙ :=
    ((out r a).input t).smul (multiplicity a)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L.integrable_comp (h.integral t))
    (integrable_finsetSum Finset.univ (f := fun a x => multiplicity a • V r a x t)
      (fun a _ => ho a)) ?_
  intro s hs _
  have hr := represents_of_tests (h.tests t)
  change (∫ x in s, L (G x t) ∂μ) = _
  rw [L.integral_comp_comm (h.integral t).integrableOn,hr s hs,← L.integral_comp_comm hi.integrableOn]
  simp only [L,P.coordinate H]
  rw [integral_finsetSum _ (fun a _ => (hv a).integrableOn),
      integral_finsetSum _ (fun a _ => (ho a).integrableOn)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_smul,integral_smul,represents_of_tests ((out r a).tests t) s hs]

theorem Pushed.equal (h : P.Pushed (μ := μ) K G)
    (out : ∀ r a, PathOutput μ (P.family H r a).modes (V r a)) :
    ∀ᵐ x ∂μ, ∀ t : T, ∀ r : Fin (m+1), component E m r.val (G x t) =
      ∑ a : Index n r.val, multiplicity a • V r a x t := by
  have hcount := ae_all_iff.mpr fun r =>
    ae_all_iff.mpr fun j => h.equal_at out (TopologicalSpace.denseSeq T j) r
  filter_upwards [hcount] with x hx
  intro t r
  have hc : Continuous fun t : T =>
      ∑ a : Index n r.val, multiplicity a • V r a x t :=
    continuous_finsetSum _ fun a _ => (V r a x).continuous.const_smul (multiplicity a)
  have he := (TopologicalSpace.denseRange_denseSeq T).equalizer
    ((component E m r.val).continuous.comp (G x).continuous) hc (funext (hx r))
  exact congrFun he t

abbrev Factors (n m : ℕ) (T : Type*) [TopologicalSpace T] :=
  ∀ r : Fin (m+1), Index n r.val → Fin n → ℝ → C(T,ℝ)

abbrev Bounds (n m : ℕ) (T : Type*) [TopologicalSpace T] :=
  ∀ r : Fin (m+1), Index n r.val → ℝ → C(T,ℝ)

/-- Choose one representative for the jet, and a continuous representative
for every term and every pointwise convolution. All the inequalities in
`simultaneous` have exactly the same exceptional set of frequencies. -/
structure Result (P : Input T E n m) (H : P.Domain μ) (K : CompactExhaustion T)
    (j₀ : Fin n) (G : ℝ → C(T,Jet E m)) (V : Terms n m T E)
    (w : Factors n m T) (R : Bounds n m T) : Prop where
  pushed : P.Pushed (μ := μ) K G
  modes : ∀ r a, PathOutput μ (P.family H r a).modes (V r a)
  compact : ∀ r a j, Integrable (fun x => (V r a x).restrict (K j)) μ
  factors : ∀ r a i k t, w r a i k t =
    (if j₀ = i then P.base.c * ‖P.height r a‖ * 8^n *
      ∫ z, majorant P.base.α z ∂strip else 1) *
        weight (H.slots (order a)) (P.lam t) (P.size (order a) (H.slots (order a)) t) i k
  star : ∀ r a, StarPath μ (w r a) (R r a)
  simultaneous : ∀ᵐ x ∂μ, ∀ t : T, ∀ r : Fin (m+1),
    (∀ a, ‖V r a x t‖ ≤ R r a x t) ∧
    component E m r.val (G x t) =
      ∑ a : Index n r.val, multiplicity a • V r a x t ∧
    ‖component E m r.val (G x t)‖ ≤
      ∑ a : Index n r.val, ‖multiplicity a‖ * R r a x t
  weighted : ∀ r a (d : ℕ) (A ρ : T → ℝ) (U : Fin n → T → ℝ),
    (∀ t, 0 ≤ ρ t) → (∀ i t, 0 ≤ U i t) → (∀ t, A t ≤ ∏ i, U i t) →
    (∫⁻ x, composite d P.lam A ρ (fun k =>
      ⟨fun t => ‖V r a k t‖, (V r a k).continuous.norm⟩) x ∂μ) ≤
        ∏ i, ∫⁻ x, composite d P.lam (U i) ρ (w r a i) x ∂μ

theorem nl_param (P : Input T E n m) (H : P.Domain μ)
    (hm : FrequencyMeasure μ) (K : CompactExhaustion T) (j₀ : Fin n) :
    ∃ G V w R, Result P H K j₀ G V w R := by
  have : Nonempty E := P.nonempty
  obtain ⟨G,hG⟩ := P.push H hm K
  choose V hV hK using fun r a => (P.family H r a).mode_path hm K
  choose w R hw hs hb hW using fun r a =>
    (P.family H r a).mode_estimates (hV r a) hm K j₀
      (P.size_continuous _ _) (P.size_measurable _ _)
  refine ⟨G,V,w,R,hG,hV,hK,hw,hs,?_,hW⟩
  have he := hG.equal hV
  have hall := ae_all_iff.mpr fun r => ae_all_iff.mpr fun a => hb r a
  filter_upwards [he,hall] with x hx hx'
  intro t r
  refine ⟨fun a => hx' r a t,hx t r,?_⟩
  rw [hx t r]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hx' r a t) (norm_nonneg _)

/- A bound on the supremum in time is initially an almost-everywhere
bound. There are countably many derivative distributions. Delete just
one measurable null set from all the inputs before forming the modes.
This preserves each horizontal Fourier integral and permits pointwise
use of the input bounds in VariableBounds.Family. -/

def mask (P : Input T E n m) (s : Set ℝ) (hs : MeasurableSet s) : Input T E n m where
  base := P.base
  lam := P.lam
  A t i := s.indicator (P.A t i)
  positive := P.positive
  scale := P.scale
  measurable t i := (P.measurable t i).indicator hs
  continuous i k := by
    by_cases hk : k ∈ s
    · simp only [Set.indicator_of_mem hk]
      exact P.continuous _ _
    · simp only [Set.indicator_of_notMem hk]
      exact continuous_const

omit [Nonempty T] [T2Space T] [SecondCountableTopology T] [SigmaFinite μ] in
theorem jet_congr {P Q : Input T E n m} (hb : Q.base = P.base) (hl : Q.lam = P.lam)
    (k : Fin n → ℝ) (hA : ∀ i t, Q.A t i (k i) = P.A t i (k i)) :
    Q.jet k = P.jet k := by
  apply ContinuousMap.ext
  intro t
  have he : (Q.atTime t).base k = (P.atTime t).base k := by
    funext y
    simp only [ModeIntegral.Family.base,ModeLeibniz.Data.M,ModeIntegral.Family.data,
      atTime,hb,hl,hA]
  apply VerticalJet.ext
  intro i
  rw [← VerticalJet.component_val]
  apply ContinuousMap.ext
  intro y
  change component E m i.val ((Q.atTime t).coefficientJet 0 k) y =
    component E m i.val ((P.atTime t).coefficientJet 0 k) y
  rw [ModeIntegral.Family.coefficientJet_apply _ (Nat.le_of_lt_succ i.isLt),
    ModeIntegral.Family.coefficientJet_apply _ (Nat.le_of_lt_succ i.isLt),he]

/-- An L¹ envelope of each time supremum suffices before selecting
representatives. Even a common null set for all slots and all times
need not be supplied. -/
structure AeDomain (P : Input T E n m) (μ : Measure ℝ) where
  slots : (Fin n → ℕ) → Finset (Fin n)
  g : (Fin n → ℕ) → Fin n → ℝ → ℝ
  free : ∀ d, (∑ i, d i) ≤ m → (slots d).card + 2 = Fintype.card (Fin n)
  order_lt : ∀ d, (∑ i, d i) ≤ m → ∀ i ∈ slots d, d i < m
  major : ∀ d, (∑ i, d i) ≤ m → ∀ i, ∀ᵐ k ∂μ, ∀ t,
    weight (slots d) (P.lam t) (P.size d (slots d) t) i k ≤ g d i k
  finite : ∀ d, (∑ i, d i) ≤ m → ∀ i, Integrable (g d i) μ

omit [Nonempty T] [SecondCountableTopology T] [T2Space T] in
theorem normalize (h : P.AeDomain μ) :
    ∃ Q : Input T E n m, ∃ D : Q.Domain μ,
      Q.base = P.base ∧ Q.lam = P.lam ∧ D.slots = h.slots ∧
      (∀ᵐ k ∂μ, ∀ i t, Q.A t i k = P.A t i k) ∧ Q.jet =ᵐ[μₙ] P.jet := by
  have hall : ∀ᵐ k ∂μ, ∀ d, (∑ i, d i) ≤ m → ∀ i t,
      weight (h.slots d) (P.lam t) (P.size d (h.slots d) t) i k ≤ h.g d i k := by
    exact ae_all_iff.mpr fun d => ae_all_iff.mpr fun hd =>
      ae_all_iff.mpr fun i => h.major d hd i
  obtain ⟨s,hbad,hs,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  let Q := P.mask sᶜ hs.compl
  have hA : ∀ᵐ k ∂μ, ∀ i t, Q.A t i k = P.A t i k := by
    have he : ∀ᵐ k ∂μ, k ∉ s := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hzero
    filter_upwards [he] with k hk i t
    exact Set.indicator_of_mem (show k ∈ sᶜ from hk) _
  have heq : Q.jet =ᵐ[μₙ] P.jet := by
    have hp := ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i).ae hA
    filter_upwards [hp] with k hk
    exact jet_congr (Q := Q) (P := P) rfl rfl k (fun i => hk i i)
  refine ⟨Q,⟨h.slots,fun d i k => |h.g d i k|,h.free,h.order_lt,?_,
    fun d hd i => (h.finite d hd i).abs⟩,rfl,rfl,rfl,hA,heq⟩
  intro d hd i k t
  by_cases hk : k ∈ sᶜ
  · have hgood : ∀ d, (∑ i, d i) ≤ m → ∀ i t,
        weight (h.slots d) (P.lam t) (P.size d (h.slots d) t) i k ≤ h.g d i k :=
      not_not.mp fun h' => hk (hbad h')
    refine le_trans ?_ ((hgood d hd i t).trans (le_abs_self _))
    simp only [Q,mask,weight,size,KernelFubini.size,KernelFubini.amplitude,
      KernelFubini.slope,Set.indicator_of_mem hk,le_refl]
  · simp only [Q,mask,weight,size,KernelFubini.size,KernelFubini.amplitude,
      KernelFubini.slope,Set.indicator_of_notMem hk,map_zero,ite_self,norm_zero,
      add_zero,mul_zero]
    exact abs_nonneg _

omit [Nonempty T] [SecondCountableTopology T] [T2Space T] [SigmaFinite μ] in
theorem Pushed.congr {Q : Input T E n m} (h : Q.Pushed (μ := μ) K G)
    (he : Q.jet =ᵐ[μₙ] P.jet) : P.Pushed (μ := μ) K G := by
  refine ⟨h.compact,?_,h.integral,?_⟩
  · intro j s hs
    refine (h.regions j s hs).trans (integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae he] with k hk
    rw [hk]
  · intro t φ hφ hb
    refine Eq.trans (integral_congr_ae ?_) (h.tests t φ hφ hb)
    filter_upwards [he] with k hk
    rw [hk]

/-- The original jet and the version obtained by a common change on a
frequency null set have the same path-valued output. In particular
the input in the Fourier identity need not be modified. -/
theorem nl_param_ae (P : Input T E n m) (h : P.AeDomain μ)
    (hm : FrequencyMeasure μ) (K : CompactExhaustion T) (j₀ : Fin n) :
    ∃ (Q : Input T E n m) (D : Q.Domain μ), ∃ G V w R,
      Q.base = P.base ∧ Q.lam = P.lam ∧ D.slots = h.slots ∧
      (∀ᵐ k ∂μ, ∀ i t, Q.A t i k = P.A t i k) ∧
      Result Q D K j₀ G V w R ∧ P.Pushed (μ := μ) K G := by
  obtain ⟨Q,D,hb,hl,hs,ha,he⟩ := normalize h
  obtain ⟨G,V,w,R,hv⟩ := nl_param Q D hm K j₀
  exact ⟨Q,D,G,V,w,R,hb,hl,hs,ha,hv,hv.pushed.congr he⟩

end Input
end Gsqg.ParameterJets
