module

public import Gsqg.WeightedGroup

@[expose] public section

/-!
# Spectrum on the complementary subspace

For 2.8(i), boundedness on the invariant complement is used in both
directions of time. The spectral mapping inclusion for the exponential
then excludes every point off the imaginary axis, including continuous
spectrum. The direct-sum resolvent calculation identifies the whole
remaining spectrum.
-/

noncomputable section

open InnerProductSpace Set
open scoped InnerProductSpace

namespace Gsqg.WeightedCenter

open Weighted WeightedBlock WeightedConjugacy WeightedFlow ModeScale
open WeightedProjection WeightedGroup

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def propagator (A : E →L[ℂ] E) (t : ℝ) := NormedSpace.exp ((t:ℂ) • A)

lemma propagator_apply [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (A : E →L[ℂ] E)
    (t : ℝ) (X : E) : evolve A t X = propagator A t X := by
  rw [evolve_complex]; rfl


theorem imaginary_of_bounded {A : E →L[ℂ] E} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t : ℝ, ‖NormedSpace.exp ((t:ℂ) • A)‖ ≤ B)
    {z : ℂ} (hz : z ∈ spectrum ℂ A) : z.re = 0 := by
  by_contra hne
  let t := (B+1) / z.re
  have ht : t ≠ 0 := div_ne_zero (by positivity) hne
  let u := Units.mk0 (t:ℂ) (Complex.ofReal_ne_zero.mpr ht)
  have hmem : NormedSpace.exp ((t:ℂ) • z) ∈ spectrum ℂ (NormedSpace.exp ((t:ℂ) • A)) := by
    simpa only [u, Units.smul_def,Units.val_mk0] using
      exp_mem_spectrum_exp (u • A) (spectrum.smul_mem_smul_iff.mpr hz)
  have he := (spectrum.norm_le_norm_of_mem hmem).trans (h t)
  rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    show t*z.re = B+1 from div_mul_cancel₀ _ hne] at he
  linarith [Real.add_one_le_exp (B+1)]

lemma regular {A : E →L[ℂ] E} {z : ℂ} :
    z ∉ spectrum ℂ A ↔ Function.Bijective (fun x => z • x - A x) := by
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one,
    ContinuousLinearMap.isUnit_iff_bijective]
  rfl

end Abstract

variable (F : Front) (P : Data) (p : H F × H F) (τ : ℝ)

/-- The actual range of P₀ with the induced Hilbert norm. -/
abbrev Center := (projZero F p τ).range

def restriction : Center F p τ →L[ℂ] Center F p τ :=
  (projZero F p τ).rangeRestrict ∘L block F P ∘L (Center F p τ).subtypeL

variable {p τ} (hp : RealPair F P τ p) (hτ : τ ≠ 0)

include hp hτ

lemma closed : IsClosed (Center F p τ : Set (Pair F)) := by
  have hi : IsIdempotentElem (projZero F p τ) := by
    apply ContinuousLinearMap.ext
    exact fun X => (projections F P hp hτ X).2.2.2.2
  exact ContinuousLinearMap.IsIdempotentElem.isClosed_range hi

lemma fixed (X : Center F p τ) : projZero F p τ X = X :=
  projZero_fixed F hτ ((projZero_range F P hp hτ X).mp X.property)

theorem restriction_apply (X : Center F p τ) :
    (restriction F P p τ X : Pair F) = block F P X := by
  change projZero F p τ (block F P X) = _
  rw [projZero_comm F P hp, fixed F P hp hτ]

theorem restriction_flow (X : Center F p τ) (t : ℝ) :
    (propagator (restriction F P p τ) t X : Pair F) = S F P t X := by
  let _ : CompleteSpace (Center F p τ) := (closed F P hp hτ).completeSpace_coe
  let L := restriction F P p τ
  let u := fun s => (evolve L s X : Pair F)
  have hd (s : ℝ) : HasDerivAt u (block F P (u s)) s := by
    have h := ((Center F p τ).subtypeL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (evolve_derivative L X s)
    change HasDerivAt u (restriction F P p τ (evolve L s X) : Pair F) s at h
    rwa [restriction_apply F P hp hτ] at h
  have he := evolve_unique _ hd t
  have h0 : u 0 = (X : Pair F) := by unfold u; rw [evolve_zero]; rfl
  rw [h0, ← S_apply] at he
  unfold u at he
  rw [propagator_apply] at he
  exact he

theorem bounded {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hc : ModeScale.Complement F P p lo hi) (t : ℝ) :
    ‖propagator (restriction F P p τ) t‖ ≤ Real.sqrt (hi/lo) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro X
  let Y := propagator (restriction F P p τ) t X
  have hx := (projZero_range F P hp hτ X).mp X.property
  have hy := (projZero_range F P hp hτ Y).mp Y.property
  have he : (Y : Pair F) = S F P t X := restriction_flow F P hp hτ X t
  rw [he] at hy
  change ‖(Y : Pair F)‖ ≤ Real.sqrt (hi/lo) * ‖(X : Pair F)‖
  rw [he]
  exact center_evolve_le F P hlo hhi hc hx t hy

theorem imaginary {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hc : ModeScale.Complement F P p lo hi) {z : ℂ}
    (hz : z ∈ spectrum ℂ (restriction F P p τ)) : z.re = 0 := by
  let _ : CompleteSpace (Center F p τ) := (closed F P hp hτ).completeSpace_coe
  exact imaginary_of_bounded (Real.sqrt_nonneg _) (bounded F P hp hτ hlo hhi hc) hz

lemma resolvent_center (z : ℂ) (X : Center F p τ) :
    ((z • X - restriction F P p τ X : Center F p τ) : Pair F) =
      z • (X : Pair F) - block F P X := by
  change z • (X : Pair F) - (restriction F P p τ X : Pair F) = _
  rw [restriction_apply F P hp hτ]

theorem subset : spectrum ℂ (restriction F P p τ) ⊆ spectrum ℂ (block F P) := by
  let _ : CompleteSpace (Center F p τ) := (closed F P hp hτ).completeSpace_coe
  intro z hz
  by_contra hn
  obtain ⟨hi,hu⟩ := regular.mp hn
  refine (regular (A := restriction F P p τ) (z := z)).mpr ?_ hz
  constructor
  · intro X Y he
    apply Subtype.ext
    apply hi
    exact (resolvent_center F P hp hτ z X).symm.trans
      ((congrArg Subtype.val he).trans (resolvent_center F P hp hτ z Y))
  · intro X
    obtain ⟨Y,hY⟩ := hu X
    refine ⟨(projZero F p τ).rangeRestrict Y, ?_⟩
    apply Subtype.ext
    rw [resolvent_center F P hp hτ]
    change z • projZero F p τ Y - block F P (projZero F p τ Y) = _
    dsimp only at hY
    rw [← projZero_comm F P hp, ← map_smul, ← map_sub, hY, fixed F P hp hτ]

omit hp hτ in
lemma eigenspace_shift (hp : RealPair F P τ p) (z : ℂ) (X : Pair F) :
    proj F p τ (z • X - block F P X) =
      (z - ((P.κ*τ : ℝ) : ℂ)) • proj F p τ X := by
  rw [map_sub, map_smul, proj_comm F P hp,proj_eigen F P hp,sub_smul]

omit hp hτ in
lemma right_inverse_mode (hp : RealPair F P τ p) {z : ℂ} (hz : z ≠ ((P.κ*τ : ℝ) : ℂ))
    (X : Pair F) : ∃ Y, z • Y - block F P Y = proj F p τ X := by
  let r := z - ((P.κ*τ : ℝ) : ℂ)
  refine ⟨r⁻¹ • proj F p τ X,?_⟩
  rw [map_smul, proj_eigen F P hp, smul_comm z, ← smul_sub, ← sub_smul]
  exact inv_smul_smul₀ (sub_ne_zero.mpr hz) _

lemma zero_of_shifts {z : ℂ} (hz : z ≠ ((P.κ*τ : ℝ) : ℂ))
    (hn : z ≠ ((P.κ*(-τ) : ℝ) : ℂ)) (hc : z ∉ spectrum ℂ (restriction F P p τ))
    (X : Pair F) (hx : z • X - block F P X = 0) : X = 0 := by
  let _ : CompleteSpace (Center F p τ) := (closed F P hp hτ).completeSpace_coe
  have zero (a : ℝ) (ha : RealPair F P a p) (h : z ≠ ((P.κ*a : ℝ) : ℂ)) :
      proj F p a X = 0 := by
    have he := eigenspace_shift F P ha z X
    rw [hx,map_zero] at he
    exact (smul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr h)
  have hX : projZero F p τ X = X := by
    change X - proj F p τ X - proj F p (-τ) X = X
    rw [zero τ hp hz,zero (-τ) (negative_pair F P hp) hn,sub_zero,sub_zero]
  let Y : Center F p τ := ⟨X,⟨X,hX⟩⟩
  have hy : Y = 0 := by
    apply (regular.mp hc).1
    simp only [smul_zero,map_zero,sub_zero]
    apply Subtype.ext
    rw [resolvent_center F P hp hτ]
    exact hx
  exact congrArg Subtype.val hy

theorem lift_resolvent {z : ℂ} (hz : z ≠ ((P.κ*τ : ℝ) : ℂ))
    (hn : z ≠ ((P.κ*(-τ) : ℝ) : ℂ)) (hc : z ∉ spectrum ℂ (restriction F P p τ)) :
    z ∉ spectrum ℂ (block F P) := by
  let _ : CompleteSpace (Center F p τ) := (closed F P hp hτ).completeSpace_coe
  apply regular.mpr
  constructor
  · intro X Y he
    apply sub_eq_zero.mp
    apply zero_of_shifts F P hp hτ hz hn hc
    rw [smul_sub,map_sub,sub_sub_sub_comm]
    exact sub_eq_zero.mpr he
  · intro X
    obtain ⟨Z,hZ⟩ := (regular.mp hc).2 ((projZero F p τ).rangeRestrict X)
    obtain ⟨V,hV⟩ := right_inverse_mode F P hp hz X
    obtain ⟨W,hW⟩ := right_inverse_mode F P (negative_pair F P hp) hn X
    have h0 : z • (Z : Pair F) - block F P Z = projZero F p τ X :=
      (resolvent_center F P hp hτ z Z).symm.trans (congrArg Subtype.val hZ)
    refine ⟨(Z : Pair F) + V + W,?_⟩
    change z • ((Z : Pair F) + V + W) - block F P ((Z : Pair F) + V + W) = _
    rw [smul_add,smul_add,map_add,map_add,add_sub_add_comm,add_sub_add_comm,h0,hV,hW]
    change X - proj F p τ X - proj F p (-τ) X + proj F p τ X + proj F p (-τ) X = X
    abel

/-- The spectrum on the invariant complementary Hilbert space is exactly
the full spectrum with both real simple eigenvalues removed. -/
theorem spectrum_complement {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hc : ModeScale.Complement F P p lo hi) (z : ℂ) :
    z ∈ spectrum ℂ (restriction F P p τ) ↔ z ∈ spectrum ℂ (block F P) ∧
      z ≠ ((P.κ*τ : ℝ) : ℂ) ∧ z ≠ -((P.κ*τ : ℝ) : ℂ) := by
  have hσ : P.κ*τ ≠ 0 := mul_ne_zero P.hk.ne' hτ
  constructor
  · intro hz
    have hr := imaginary F P hp hτ hlo hhi hc hz
    refine ⟨subset F P hp hτ hz,?_,?_⟩
    · rintro rfl
      exact hσ hr
    · rintro rfl
      rw [Complex.neg_re,Complex.ofReal_re,neg_eq_zero] at hr
      exact hσ hr
  · rintro ⟨hz,hp',hn⟩
    by_contra h
    apply lift_resolvent F P hp hτ hp' _ h hz
    rwa [mul_neg,Complex.ofReal_neg]

/-- The rank-one summand is exactly the line generated by its signed mode. -/
theorem mode_range (X : Pair F) : X ∈ (proj F p τ).range ↔
    ∃ a : ℂ, X = a • eigenmode F p τ Complex.I := by
  constructor
  · rintro ⟨Y,rfl⟩
    exact ⟨coeff F p τ Y,proj_apply F p τ Y⟩
  · rintro ⟨a,rfl⟩
    refine ⟨a • eigenmode F p τ Complex.I,?_⟩
    change proj F p τ (a • eigenmode F p τ Complex.I) = _
    rw [map_smul,proj_apply,(coeff_mode F P hp hτ).1,one_smul]

omit hp hτ in
def modeRestriction (p : H F × H F) (τ : ℝ) :
    (proj F p τ).range →L[ℂ] (proj F p τ).range :=
  (proj F p τ).rangeRestrict ∘L block F P ∘L (proj F p τ).range.subtypeL

lemma modeRestriction_apply (X : (proj F p τ).range) :
    (modeRestriction F P p τ X : Pair F) = block F P X := by
  obtain ⟨Y,hY⟩ := X.property
  change proj F p τ (block F P X) = _
  change proj F p τ Y = (X : Pair F) at hY
  rw [proj_comm F P hp, ← hY, (projections F P hp hτ Y).1]

/-- The spectrum on either signed line consists of its single eigenvalue. -/
theorem spectrum_mode :
    spectrum ℂ (modeRestriction F P p τ) = {((P.κ*τ : ℝ) : ℂ)} := by
  have he : modeRestriction F P p τ = ((P.κ*τ : ℝ) : ℂ) • 1 := by
    apply ContinuousLinearMap.ext
    intro X
    apply Subtype.ext
    rw [modeRestriction_apply F P hp hτ]
    change block F P X = ((P.κ*τ : ℝ) : ℂ) • (X : Pair F)
    obtain ⟨Y,hY⟩ := X.property
    rw [← hY]
    exact proj_eigen F P hp Y
  have hn : eigenmode F p τ Complex.I ≠ 0 := by
    intro h0
    have h := (coeff_mode F P hp hτ).1
    rw [h0, map_zero] at h
    exact zero_ne_one h
  have hr : eigenmode F p τ Complex.I ∈ (proj F p τ).range :=
    (mode_range F P hp hτ _).mpr ⟨1,(one_smul _ _).symm⟩
  let _ : Nontrivial (proj F p τ).range :=
    ⟨⟨⟨_,hr⟩, 0, fun h => hn (congrArg Subtype.val h)⟩⟩
  rw [he, ← Algebra.algebraMap_eq_smul_one, spectrum.scalar_eq]

omit hτ in
/-- The positive branch of H gives exactly the remaining spectrum. -/
theorem spectrum_rest {lo hi d c C : ℝ} (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hc : ModeScale.Complement F P p lo hi) (h : Unstable F P d c C τ) (z : ℂ) :
    z ∈ spectrum ℂ (restriction F P p τ) ↔
      ∃ s : ℝ, 0 < s ∧ (s : ℂ) ∈ spectrum ℂ (Hblock F P) ∧
        (z = (P.κ : ℂ) * (Complex.I * Real.sqrt s) ∨
         z = -((P.κ : ℂ) * (Complex.I * Real.sqrt s))) := by
  rw [spectrum_complement F P hp h.positive.ne' hlo hhi hc, spectrum_block, h.full,
    Complex.ofReal_mul]
  constructor
  · rintro ⟨h₀,hn,hp'⟩
    rcases h₀ with h₀|h₀
    · exact (h₀.elim hn hp').elim
    · exact h₀
  · intro hz
    refine ⟨Or.inr hz,?_⟩
    have hr : z.re = 0 := by
      obtain ⟨s,_,_,hs⟩ := hz
      rcases hs with rfl|rfl <;> simp
    constructor <;> intro he <;> rw [he] at hr <;> simp [P.hk.ne',h.positive.ne'] at hr

end Gsqg.WeightedCenter
