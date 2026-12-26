module

public import Gsqg.Plane.Local.LocalizedScale
public import Gsqg.Plane.Insertion.Options

/-!
# Prescribed time and localization at zero background

First insert a perturbation with lifetime below the prescribed time.
Reducing only its amplitude keeps the selected center, support and
frequency constraints, and rescales the same physical solution.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Gsqg.Plane

/-- All conditions concern a single nonzero datum on the plane. -/
def PrescribedPlaced (p : Bool) (α s β ε P : ℝ) (a : E) (Ω : Set E) (b : Data) : Prop :=
  b ≠ 0 ∧ AtCenter p a b ∧ JointSmall s β ε b ∧ Breakdown α P b ∧ Local.Localized α a Ω b

/-- The support ball and the open set confining the singularities are
independent. The last option preserves the full closed frequency ball. -/
def PrescribedPlacementResult (p : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ P : ℝ, 0 < P →
    ∀ a : E, ∀ Ω : Set E, IsOpen Ω → a ∈ Ω →
    ∀ s β : ℝ, s < 1 + α → 0 < β → β < α → ∀ ε : ℝ, 0 < ε →
    (∀ r : ℝ, 0 < r → ∀ m : ℕ, ∀ (ι : Type) [Fintype ι] (φ : ι → E → ℝ),
      (∀ i, AnalyticAt ℝ (φ i) a) →
        ∃ b : Data, PrescribedPlaced p α s β ε P a Ω b ∧ Compact b ∧
          tsupport (b : E → ℝ) ⊆ Metric.ball a r ∧ Moments m b ∧ Tests.Vanishes φ b) ∧
    (∀ r : ℝ, 0 < r → ∀ m : ℕ, ∀ D : Finset E,
      ∃ b : Data, PrescribedPlaced p α s β ε P a Ω b ∧ Compact b ∧
        tsupport (b : E → ℝ) ⊆ Metric.ball a r ∧ Moments m b ∧ LineGaps D b) ∧
    (∀ K : ℝ, 0 < K → ∃ b : Data, PrescribedPlaced p α s β ε P a Ω b ∧
      Gap K b ∧ ∀ m, Moments m b)

variable {p : Bool} {α s β ε P c r : ℝ} {a : E} {Ω : Set E} {b : Data}

private theorem unit_length (c : ℝ) (b : Data) (x : E) :
    (c • b : Data) x = c * b ((1 : ℝ)⁻¹ • x) := by
  rw [inv_one, one_smul]
  rfl

/-- The same strict budget works at every smaller positive amplitude,
including for negative Sobolev orders. -/
theorem JointSmall.contract (h : JointSmall s β ε b) (hc : 0 < c) (hc' : c ≤ 1) :
    JointSmall s β ε (c • b) := by
  obtain ⟨d,hd,he,hsm,hu,hv⟩ := h
  have hle (r : ℝ) (hr : 0 ≤ r) : c * r ≤ r := mul_le_of_le_one_left hr hc'
  refine ⟨d,hd,he,?_,?_,?_⟩
  · rw [← one_mul d]
    apply MomentCorrection.small_of_fourier_bound one_pos _ hsm
    intro ζ
    rw [fourier_cycles_rescale one_pos (unit_length c b), one_pow, mul_one, one_smul,
      norm_smul, Real.norm_of_nonneg hc.le, one_mul]
    exact hle _ (norm_nonneg _)
  · intro x
    change |c * b x| < d
    rw [abs_mul, abs_of_pos hc]
    exact (hle _ (abs_nonneg _)).trans_lt (hu x)
  intro x y
  change |c * b y - c * b x| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos hc]
  exact (hle _ (abs_nonneg _)).trans (hv x y)

/-- The initial choice with lifetime strictly below P makes the change
of amplitude a contraction. -/
theorem Placed.prescribe_zero (h : Placed p α s β ε P a Ω 0 b)
    (ha : 0 < α) (hu : α < 1) (hP : 0 < P) (ho : IsOpen Ω) :
    ∃ c : ℝ, c ∈ Ioo 0 1 ∧ PrescribedPlaced p α s β ε P a Ω (c • b) := by
  obtain ⟨hne,_,hsym,hsm,hearly,hloc⟩ := h
  rw [zero_add] at hearly hloc
  obtain ⟨T,ht,hbd⟩ := hearly
  let c := (lifetime α b).toReal / P
  obtain ⟨hc,he,hcLoc⟩ := hloc.prescribe ha hu ho hP
  have hc' : c < 1 := by
    unfold c
    rw [hbd.2.1, ENNReal.toReal_ofReal hbd.1.le]
    exact (div_lt_one hP).mpr ht
  refine ⟨c,⟨hc,hc'⟩,smul_ne_zero hc.ne' hne,?_,hsm.contract hc hc'.le,
    AtTime.breakdown ha hu hP ⟨he,Local.exists_maximal ha hu _⟩,hcLoc⟩
  intro hp x
  change c * b (a - x) = c * b (a + x)
  rw [hsym hp x]

private theorem keep_support (c : ℝ) (hk : Compact b)
    (hs : tsupport (b : E → ℝ) ⊆ Metric.ball a r) :
    Compact (c • b) ∧ tsupport ((c • b : Data) : E → ℝ) ⊆ Metric.ball a r := by
  refine ⟨Spatial.compact hk one_pos (unit_length c b),?_⟩
  exact fun _ hx => hs (tsupport_smul_subset_right (fun _ => c) (b : E → ℝ) hx)

theorem Tests.Vanishes.smul {ι : Type} {φ : ι → E → ℝ}
    (h : Tests.Vanishes φ b) (c : ℝ) : Tests.Vanishes φ (c • b) := by
  intro i
  obtain ⟨hi,he⟩ := h i
  have hf : (fun x => φ i x * (c • b : Data) x) = (fun x => c * (φ i x * b x)) :=
    funext fun x => mul_left_comm (φ i x) c (b x)
  rw [hf]
  exact ⟨hi.const_mul c, by rw [integral_const_mul, he, mul_zero]⟩

theorem PlacementResult.prescribe (h : PlacementResult p) : PrescribedPlacementResult p := by
  intro α ha hu P hp a Ω ho hx s β hs hb hl ε he
  obtain ⟨htests,hlines,hgap⟩ :=
    h α ha hu 0 a (fun _ _ => rfl) Ω ho hx s β hs hb hl ε P he hp
  refine ⟨?_,?_,?_⟩
  · intro r hr m ι _ φ hφ
    obtain ⟨b,hb',hk,hsup,hm,hv⟩ := htests r hr m ι φ hφ
    obtain ⟨c,_,hc⟩ := hb'.prescribe_zero ha hu hp ho
    obtain ⟨hk',hsup'⟩ := keep_support c hk hsup
    exact ⟨c • b,hc,hk',hsup',Spatial.moments hm one_pos (unit_length c b),hv.smul c⟩
  · intro r hr m D
    obtain ⟨b,hb',hk,hsup,hm,hg⟩ := hlines r hr m D
    obtain ⟨c,_,hc⟩ := hb'.prescribe_zero ha hu hp ho
    obtain ⟨hk',hsup'⟩ := keep_support c hk hsup
    exact ⟨c • b,hc,hk',hsup',Spatial.moments hm one_pos (unit_length c b),
      hg.rescale one_pos (unit_length c b)⟩
  intro K hk
  obtain ⟨b,hb',hg,hm,_⟩ := hgap K hk
  obtain ⟨c,_,hc⟩ := hb'.prescribe_zero ha hu hp ho
  refine ⟨c • b,hc,?_,fun m => Spatial.moments (hm m) one_pos (unit_length c b)⟩
  simpa only [div_one] using hg.rescale one_pos (unit_length c b)

end Gsqg.Plane
