module

public import Gsqg.WeightedFlow
public import Gsqg.WeightedProjectionBounds
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# The frozen group in the unstable region

This module works on the Hilbert pair of the actual front. The conservation
laws use self-adjointness only and hence hold at every positive frequency.
The norm estimates use the uniform mode and complement bounds from 2.5.
-/

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

namespace Gsqg.WeightedGroup

open Weighted WeightedBlock WeightedConjugacy WeightedFlow ModeScale

variable (F : Front) (P : Data)

/-- S(t) of §2.1 on the Hilbert product. -/
def S (t : ℝ) := NormedSpace.exp ((t : ℂ) • block F P)

lemma S_apply (t : ℝ) (X : Pair F) : S F P t X = evolve (block F P) t X := by
  rw [evolve_complex]
  rfl

lemma S_zero (X : Pair F) : S F P 0 X = X := by rw [S_apply, evolve_zero]; rfl

theorem S_deriv (X : Pair F) (t : ℝ) :
    HasDerivAt (fun s => S F P s X) (block F P (S F P t X)) t := by
  simp_rw [S_apply]
  exact evolve_derivative _ _ _

theorem S_comm (L : Pair F →L[ℂ] Pair F)
    (h : ∀ x, L (block F P x) = block F P (L x)) (t : ℝ) (X : Pair F) :
    L (S F P t X) = S F P t (L X) := by
  let u := fun s => L (S F P s X)
  have hd (s : ℝ) : HasDerivAt u (block F P (u s)) s := by
    have he := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (S_deriv F P X s)
    change HasDerivAt u (L (block F P (S F P s X))) s at he
    rw [h] at he
    exact he
  have he := evolve_unique _ hd t
  unfold u at he
  rw [S_zero] at he
  rw [he, S_apply]

def bracket (X Y : Pair F) : ℂ := ⟪X.fst,Y.snd⟫_ℂ + ⟪X.snd,Y.fst⟫_ℂ

def quadratic (X : Pair F) : ℂ :=
  ⟪X.fst, D F P X.fst⟫_ℂ + ⟪X.snd, K F P X.snd⟫_ℂ

def E (X : Pair F) := (quadratic F P X).re

lemma E_eq (X : Pair F) : E F P X =
    Coercivity.form (D F P) X.fst + Coercivity.form (K F P) X.snd := rfl

lemma K_symm : (K F P).toLinearMap.IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (K_sa F P)

lemma bracket_skew (X Y : Pair F) :
    bracket F X (block F P Y) + bracket F (block F P X) Y = 0 := by
  change (⟪X.fst, (-Complex.I * P.κ) • D F P Y.fst⟫_ℂ +
      ⟪X.snd, (-Complex.I * P.κ) • K F P Y.snd⟫_ℂ) +
    (⟪(-Complex.I * P.κ) • K F P X.snd, Y.snd⟫_ℂ +
      ⟪(-Complex.I * P.κ) • D F P X.fst, Y.fst⟫_ℂ) = 0
  simp only [inner_smul_right, inner_smul_left, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, (K_symm F P).apply_clm, (D_symm F P).apply_clm]
  ring

lemma S_fst (X : Pair F) (t : ℝ) :
    HasDerivAt (fun s => (S F P s X).fst) (block F P (S F P t X)).fst t :=
  ((WithLp.fstL 2 ℂ (H F) (H F)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (S_deriv F P X t)

lemma S_snd (X : Pair F) (t : ℝ) :
    HasDerivAt (fun s => (S F P s X).snd) (block F P (S F P t X)).snd t :=
  ((WithLp.sndL 2 ℂ (H F) (H F)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (S_deriv F P X t)

theorem bracket_conserved (X Y : Pair F) (t : ℝ) :
    bracket F (S F P t X) (S F P t Y) = bracket F X Y := by
  have hd (s : ℝ) : HasDerivAt (fun u => bracket F (S F P u X) (S F P u Y)) 0 s := by
    have h := ((S_fst F P X s).inner ℂ (S_snd F P Y s)).add
      ((S_snd F P X s).inner ℂ (S_fst F P Y s))
    have he := bracket_skew F P (S F P s X) (S F P s Y)
    rw [bracket, bracket, add_add_add_comm] at he
    rw [he] at h
    exact h
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [S_zero, S_zero] at hc
  exact hc

lemma bracket_block (X : Pair F) :
    bracket F X (block F P X) = (-Complex.I * P.κ) * quadratic F P X := by
  change ⟪X.fst, (-Complex.I * P.κ) • D F P X.fst⟫_ℂ +
    ⟪X.snd, (-Complex.I * P.κ) • K F P X.snd⟫_ℂ = _
  rw [inner_smul_right, inner_smul_right, quadratic, mul_add]

theorem quadratic_conserved (X : Pair F) (t : ℝ) :
    quadratic F P (S F P t X) = quadratic F P X := by
  have h := bracket_conserved F P X (block F P X) t
  rw [← S_comm F P (block F P) (fun _ => rfl), bracket_block, bracket_block] at h
  exact mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr P.hk.ne')) h

theorem E_conserved (X : Pair F) (t : ℝ) : E F P (S F P t X) = E F P X :=
  congrArg Complex.re (quadratic_conserved F P X t)

section Modes

variable {τ : ℝ} {p : H F × H F} (hp : RealPair F P τ p)

include hp

lemma negative_pair : RealPair F P (-τ) p := by
  simpa only [RealPair,neg_sq] using hp

lemma mode_eigen :
    block F P (eigenmode F p τ Complex.I) =
      ((P.κ*τ : ℝ) : ℂ) • eigenmode F p τ Complex.I := by
  apply (coords F).injective
  apply Prod.ext
  · change (-Complex.I * P.κ) • K F P ((Complex.I * τ) • p.2) =
      ((P.κ*τ : ℝ) : ℂ) • p.1
    rw [map_smul, hp.1.1, smul_smul, Complex.ofReal_mul]
    congr 1
    ring_nf
    simp [Complex.I_sq]
  · change (-Complex.I * P.κ) • D F P p.1 =
      ((P.κ*τ : ℝ) : ℂ) • (Complex.I * τ) • p.2
    rw [hp.1.2.1, smul_smul, smul_smul, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow]
    congr 1
    ring

lemma mode_adjoints (x : H F) :
    ⟪p.2, K F P x⟫_ℂ = ⟪p.1,x⟫_ℂ ∧
    ⟪p.1, D F P x⟫_ℂ = -(τ:ℂ)^2 * ⟪p.2,x⟫_ℂ := by
  rw [← (K_symm F P).apply_clm, ← (D_symm F P).apply_clm, hp.1.1, hp.1.2.1,
    inner_smul_left, Complex.conj_ofReal, Complex.ofReal_neg, Complex.ofReal_pow]
  exact ⟨rfl,rfl⟩

omit hp in
theorem mode_evolve {v : Pair F} (hv : block F P v = ((P.κ*τ : ℝ) : ℂ) • v)
    (t : ℝ) : S F P t v = (Real.exp (P.κ*τ*t) : ℂ) • v := by
  have hr (a : ℝ) (x : Pair F) : (a:ℂ) • x = a • x := IsScalarTower.algebraMap_smul ℂ a x
  let u := fun s : ℝ => Real.exp (P.κ*τ*s) • v
  have hu (s : ℝ) : HasDerivAt u (block F P (u s)) s := by
    have hd := (((hasDerivAt_id' s).const_mul (P.κ*τ)).exp).smul_const v
    rw [show u s = Real.exp (P.κ*τ*s) • v from rfl, ← hr, map_smul, hv, hr, hr, smul_smul]
    simpa only [mul_one] using hd
  have he := evolve_unique _ hu t
  have hz : u 0 = v := by simp [u]
  rw [hz] at he
  rw [S_apply, ← he, hr]

omit hp

/-- Size of the part of the energy on the complement of both modes. -/
def InCenter (p : H F × H F) (X : Pair F) : Prop :=
  ⟪p.2,X.fst⟫_ℂ = 0 ∧ ⟪p.1,X.snd⟫_ℂ = 0

lemma center_energy {lo hi : ℝ} (hc : Complement F P p lo hi) {X : Pair F}
    (hx : InCenter F p X) :
    lo * (1+P.B) * ‖X‖ ^ 2 ≤ E F P X ∧ E F P X ≤ hi * (1+P.B) * ‖X‖ ^ 2 := by
  obtain ⟨h₁,h₂⟩ := hc.dForm _ hx.1
  obtain ⟨h₃,h₄⟩ := hc.kForm _ hx.2
  rw [E_eq, WithLp.prod_norm_sq_eq_of_L2, mul_add (lo * (1+P.B)), mul_add (hi * (1+P.B))]
  exact ⟨add_le_add h₁ h₃,add_le_add h₂ h₄⟩

lemma center_evolve_le {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hc : Complement F P p lo hi) {X : Pair F} (hx : InCenter F p X) (t : ℝ)
    (ht : InCenter F p (S F P t X)) : ‖S F P t X‖ ≤ Real.sqrt (hi / lo) * ‖X‖ := by
  have h := (center_energy F P hc ht).1.trans
    ((E_conserved F P X t).le.trans (center_energy F P hc hx).2)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hlo]
  apply (mul_le_mul_iff_left₀ (show 0 < 1+P.B by linarith [P.hB])).mp
  nlinarith only [h]

end Modes

open WeightedProjection

section Projections

variable {τ : ℝ} {p : H F × H F} (hp : RealPair F P τ p)

/-- Both signs follow from a single adjoint identity. -/
theorem coeff_block (hp : RealPair F P τ p) (X : Pair F) :
    coeff F p τ (block F P X) = ((P.κ*τ : ℝ) : ℂ) * coeff F p τ X := by
  rw [coeff_apply, coeff_apply]
  change ((τ:ℂ) * ⟪p.2, (-Complex.I * P.κ) • K F P X.snd⟫_ℂ -
      Complex.I * ⟪p.1, (-Complex.I * P.κ) • D F P X.fst⟫_ℂ) / (2 * (τ:ℂ)) = _
  rw [inner_smul_right, inner_smul_right, (mode_adjoints F P hp _).1,
    (mode_adjoints F P hp _).2, Complex.ofReal_mul, ← mul_div_assoc]
  congr 1
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem proj_eigen (hp : RealPair F P τ p) (X : Pair F) :
    block F P (proj F p τ X) = ((P.κ*τ : ℝ) : ℂ) • proj F p τ X := by
  rw [proj_apply, map_smul, mode_eigen F P hp, smul_comm]

theorem proj_comm (hp : RealPair F P τ p) (X : Pair F) :
    proj F p τ (block F P X) = block F P (proj F p τ X) := by
  rw [proj_eigen F P hp, proj_apply, proj_apply, coeff_block F P hp, mul_smul]

theorem projZero_comm (hp : RealPair F P τ p) (X : Pair F) :
    projZero F p τ (block F P X) = block F P (projZero F p τ X) := by
  change block F P X - proj F p τ (block F P X) - proj F p (-τ) (block F P X) =
    block F P (X - proj F p τ X - proj F p (-τ) X)
  rw [map_sub, map_sub, proj_comm F P hp, proj_comm F P (negative_pair F P hp)]

theorem proj_evolve (hp : RealPair F P τ p) (X : Pair F) (t : ℝ) :
    S F P t (proj F p τ X) = (Real.exp (P.κ*τ*t) : ℂ) • proj F p τ X :=
  mode_evolve F P (proj_eigen F P hp X) t

lemma coeff_add (p : H F × H F) (hτ : τ ≠ 0) (X : Pair F) :
    coeff F p τ X + coeff F p (-τ) X = ⟪p.2,X.fst⟫_ℂ := by
  rw [coeff_apply,coeff_apply,Complex.ofReal_neg]
  field_simp [Complex.ofReal_ne_zero.mpr hτ]
  ring

lemma coeff_sub (p : H F × H F) (hτ : τ ≠ 0) (X : Pair F) :
    coeff F p τ X * (Complex.I * τ) + coeff F p (-τ) X * (Complex.I * (-τ : ℝ)) =
      ⟪p.1,X.snd⟫_ℂ := by
  rw [coeff_apply,coeff_apply,Complex.ofReal_neg]
  field_simp [Complex.ofReal_ne_zero.mpr hτ]
  ring_nf
  simp [Complex.I_sq]

theorem projSum_apply (p : H F × H F) (hτ : τ ≠ 0) (X : Pair F) :
    (proj F p τ + proj F p (-τ)) X =
      WithLp.toLp 2 (⟪p.2,X.fst⟫_ℂ • p.1, ⟪p.1,X.snd⟫_ℂ • p.2) := by
  change proj F p τ X + proj F p (-τ) X = _
  rw [proj_apply,proj_apply]
  apply (coords F).injective
  apply Prod.ext
  · change coeff F p τ X • p.1 + coeff F p (-τ) X • p.1 = _
    rw [← add_smul,coeff_add F p hτ]; rfl
  · change coeff F p τ X • (Complex.I * τ) • p.2 +
      coeff F p (-τ) X • (Complex.I * (-τ : ℝ)) • p.2 = _
    rw [smul_smul,smul_smul,← add_smul,coeff_sub F p hτ]; rfl

theorem projZero_apply (p : H F × H F) (hτ : τ ≠ 0) (X : Pair F) :
    projZero F p τ X =
      WithLp.toLp 2 (X.fst - ⟪p.2,X.fst⟫_ℂ • p.1, X.snd - ⟪p.1,X.snd⟫_ℂ • p.2) := by
  rw [projZero, sub_sub]
  change X - (proj F p τ + proj F p (-τ)) X = _
  rw [projSum_apply F p hτ]
  rfl

theorem projZero_mem (hp : RealPair F P τ p) (hτ : τ ≠ 0) (X : Pair F) :
    InCenter F p (projZero F p τ X) := by
  rw [projZero_apply F p hτ]
  change ⟪p.2,X.fst - ⟪p.2,X.fst⟫_ℂ • p.1⟫_ℂ = 0 ∧
    ⟪p.1,X.snd - ⟪p.1,X.snd⟫_ℂ • p.2⟫_ℂ = 0
  have he : ⟪p.2,p.1⟫_ℂ = 1 := by rw [← inner_conj_symm, hp.1.2.2.1, map_one]
  simp [inner_sub_right, inner_smul_right, he, hp.1.2.2.1]

theorem projZero_fixed (hτ : τ ≠ 0) {X : Pair F} (hx : InCenter F p X) :
    projZero F p τ X = X := by
  rw [projZero_apply F p hτ, hx.1, hx.2, zero_smul, zero_smul, sub_zero, sub_zero]
  rfl

theorem projZero_range (hp : RealPair F P τ p) (hτ : τ ≠ 0) (X : Pair F) :
    X ∈ Set.range (projZero F p τ) ↔ InCenter F p X :=
  ⟨by rintro ⟨Y,rfl⟩; exact projZero_mem F P hp hτ Y,
   fun h => ⟨X,projZero_fixed F hτ h⟩⟩

theorem projSum_le (p : H F × H F) (hτ : τ ≠ 0) :
    ‖proj F p τ + proj F p (-τ)‖ ≤ ‖p.1‖ * ‖p.2‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  rw [projSum_apply F p hτ]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  change ‖⟪p.2,X.fst⟫_ℂ • p.1‖^2 + ‖⟪p.1,X.snd⟫_ℂ • p.2‖^2 ≤ _
  rw [norm_smul, norm_smul, ← mul_pow, ← mul_pow]
  apply add_le_add
  · apply pow_le_pow_left₀ (by positivity)
    rw [mul_comm ‖p.1‖, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
  · apply pow_le_pow_left₀ (by positivity)
    rw [mul_right_comm ‖p.1‖]
    exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)

theorem projZero_le (p : H F × H F) (hτ : τ ≠ 0) :
    ‖projZero F p τ‖ ≤ 1 + ‖p.1‖ * ‖p.2‖ := by
  rw [projZero, sub_sub]
  have h1 : ‖(1 : Pair F →L[ℂ] Pair F)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro X
    rw [one_mul]
    exact le_rfl
  exact (norm_sub_le _ _).trans (add_le_add h1 (projSum_le F p hτ))

theorem stable_group (hp : RealPair F P τ p) (hτ : τ ≠ 0)
    {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 ≤ hi) (hc : Complement F P p lo hi) (t : ℝ) :
    ‖S F P t ∘L projZero F p τ‖ ≤ Real.sqrt (hi/lo) * (1 + ‖p.1‖ * ‖p.2‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  rw [ContinuousLinearMap.comp_apply, mul_assoc]
  have hy : InCenter F p (S F P t (projZero F p τ X)) := by
    rw [← S_comm F P _ (projZero_comm F P hp)]
    exact projZero_mem F P hp hτ _
  exact (center_evolve_le F P hlo hhi hc (projZero_mem F P hp hτ X) t hy).trans
    (mul_le_mul_of_nonneg_left ((projZero F p τ).le_of_opNorm_le (projZero_le F p hτ) X)
      (Real.sqrt_nonneg _))

end Projections

section Growth

variable {τ : ℝ} {p : H F × H F} {lo hi : ℝ}

lemma projZero_neg : projZero F p (-τ) = projZero F p τ := by
  rw [projZero, projZero, neg_neg]
  abel

theorem one_sided_formula (hp : RealPair F P τ p) (t : ℝ) :
    S F P t ∘L (1 - proj F p τ) = S F P t ∘L projZero F p τ +
      (Real.exp (-(P.κ*τ*t)) : ℂ) • proj F p (-τ) := by
  apply ContinuousLinearMap.ext
  intro X
  change S F P t (X - proj F p τ X) =
    S F P t (X - proj F p τ X - proj F p (-τ) X) +
      (Real.exp (-(P.κ*τ*t)) : ℂ) • proj F p (-τ) X
  rw [map_sub (S F P t) (X - proj F p τ X), proj_evolve F P (negative_pair F P hp),
    mul_neg, neg_mul, sub_add_cancel]

theorem one_sided (hp : RealPair F P τ p) (hτ : τ ≠ 0)
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (hc : Complement F P p lo hi) (t : ℝ) :
    ‖S F P t ∘L (1 - proj F p τ)‖ ≤ Real.sqrt (hi/lo) * (1 + ‖p.1‖ * ‖p.2‖) +
      Real.exp (-(P.κ*τ*t)) * ‖proj F p (-τ)‖ := by
  rw [one_sided_formula F P hp]
  refine (norm_add_le _ _).trans (add_le_add (stable_group F P hp hτ hlo hhi hc t) ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem growth_formula (hp : RealPair F P τ p) (t : ℝ) :
    S F P t = S F P t ∘L projZero F p τ +
      (Real.exp (P.κ*τ*t) : ℂ) • (proj F p τ + proj F p (-τ)) +
      ((Real.exp (-(P.κ*τ*t)) - Real.exp (P.κ*τ*t) : ℝ) : ℂ) • proj F p (-τ) := by
  apply ContinuousLinearMap.ext
  intro X
  change S F P t X = S F P t (X - proj F p τ X - proj F p (-τ) X) +
    (Real.exp (P.κ*τ*t) : ℂ) • (proj F p τ X + proj F p (-τ) X) +
    ((Real.exp (-(P.κ*τ*t)) - Real.exp (P.κ*τ*t) : ℝ) : ℂ) • proj F p (-τ) X
  rw [map_sub, map_sub, proj_evolve F P hp, proj_evolve F P (negative_pair F P hp),
    mul_neg, neg_mul, smul_add, Complex.ofReal_sub, sub_smul]
  abel

/-- Estimate the difference of the growing and decaying coefficients
before bounding either projector. This retains the short-time factor. -/
lemma exp_gap {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - Real.exp x| ≤ Real.exp x * (2 * min 1 x) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))]
  rcases le_total 1 x with h|h
  · rw [min_eq_left h]
    linarith [Real.exp_pos (-x),Real.exp_pos x]
  · rw [min_eq_right h]
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-2*x)) (Real.exp_pos x).le
    rw [← Real.exp_add, show x + -2*x = -x by ring] at he
    linarith

def transient (F : Front) (P : Data) (p : H F × H F) (τ t : ℝ) :=
  min 1 (P.κ*τ*|t|) * (2*‖proj F p τ‖)

lemma growth_first (hp : RealPair F P τ p) (hτ : τ ≠ 0) (hlo : 0 < lo)
    (hhi : 0 ≤ hi) (hc : Complement F P p lo hi) {t : ℝ} (ht : 0 ≤ P.κ*τ*t) :
    ‖S F P t‖ ≤ Real.sqrt (hi/lo) * (1 + ‖p.1‖ * ‖p.2‖) +
      Real.exp (P.κ*τ*t) * ‖p.1‖ * ‖p.2‖ +
      Real.exp (P.κ*τ*t) * (2 * min 1 (P.κ*τ*t)) * ‖proj F p (-τ)‖ := by
  conv_lhs => rw [growth_formula F P hp]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (stable_group F P hp hτ hlo hhi hc t) ?_)) ?_)
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_assoc (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (projSum_le F p hτ) (Real.exp_pos _).le
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (exp_gap ht) (norm_nonneg _)

theorem growth_basic (hp : RealPair F P τ p) (hτ : 0 < τ) (hlo : 0 < lo)
    (hhi : 0 ≤ hi) (hc : Complement F P p lo hi) (t : ℝ) :
    ‖S F P t‖ ≤ Real.exp (P.κ * τ * |t|) *
      (Real.sqrt (hi/lo) * (1 + ‖p.1‖ * ‖p.2‖) +
        ‖p.1‖ * ‖p.2‖ + transient F P p τ t) := by
  let A := Real.sqrt (hi/lo) * (1 + ‖p.1‖ * ‖p.2‖)
  have hE : A ≤ Real.exp (P.κ * τ * |t|) * A :=
    le_mul_of_one_le_left (by unfold A; positivity)
      (Real.one_le_exp_iff.mpr (mul_nonneg (mul_pos P.hk hτ).le (abs_nonneg _)))
  have hu : ‖S F P t‖ ≤ A + Real.exp (P.κ*τ*|t|) * ‖p.1‖ * ‖p.2‖ +
      Real.exp (P.κ*τ*|t|) * (2 * min 1 (P.κ*τ*|t|)) * ‖proj F p τ‖ := by
    rcases le_total 0 t with ht|ht
    · have h := growth_first F P hp hτ.ne' hlo hhi hc (mul_nonneg (mul_pos P.hk hτ).le ht)
      rw [abs_of_nonneg ht, proj_norm]
      rw [proj_norm, neg_sq, abs_neg] at h
      exact h
    · have h := growth_first F P (negative_pair F P hp) (neg_ne_zero.mpr hτ.ne') hlo hhi hc
        (show 0 ≤ P.κ*(-τ)*t by rw [mul_neg,neg_mul]; exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_pos P.hk hτ).le ht))
      rw [neg_neg, mul_neg, neg_mul] at h
      rw [abs_of_nonpos ht, mul_neg]
      exact h
  unfold transient
  unfold A at hE hu
  linarith only [hu, hE]

end Growth

section Splitting

variable {τ : ℝ} {p : H F × H F}

theorem coeff_bracket (p : H F × H F) (hτ : τ ≠ 0) (X : Pair F) :
    coeff F p τ X = bracket F (eigenmode F p (-τ) Complex.I) X /
      (2 * Complex.I * (τ:ℂ)) := by
  rw [coeff_apply]
  change _ = (⟪p.1,X.snd⟫_ℂ + ⟪(Complex.I * (-τ : ℝ)) • p.2,X.fst⟫_ℂ) / _
  rw [inner_smul_left, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  field_simp [Complex.I_ne_zero,Complex.ofReal_ne_zero.mpr hτ]
  ring_nf
  simp [Complex.I_sq]

lemma coeff_mode (hp : RealPair F P τ p) (hτ : τ ≠ 0) :
    coeff F p τ (eigenmode F p τ Complex.I) = 1 ∧
    coeff F p τ (eigenmode F p (-τ) Complex.I) = 0 := by
  have he : ⟪p.2,p.1⟫_ℂ = 1 := by rw [← inner_conj_symm,hp.1.2.2.1,map_one]
  rw [coeff_apply,coeff_apply]
  change ((τ:ℂ) * ⟪p.2,p.1⟫_ℂ - Complex.I * ⟪p.1,(Complex.I * τ) • p.2⟫_ℂ) / _ = 1 ∧
    ((τ:ℂ) * ⟪p.2,p.1⟫_ℂ - Complex.I * ⟪p.1,(Complex.I * (-τ : ℝ)) • p.2⟫_ℂ) / _ = 0
  rw [he, inner_smul_right, inner_smul_right, hp.1.2.2.1, Complex.ofReal_neg]
  simp only [mul_one,← mul_assoc,← sq,Complex.I_sq,neg_one_mul,neg_neg,sub_self,zero_div]
  have h : 2 * (τ:ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hτ)
  exact ⟨by rw [sub_neg_eq_add,← two_mul,div_self h], trivial⟩

theorem projections (hp : RealPair F P τ p) (hτ : τ ≠ 0) (X : Pair F) :
    proj F p τ (proj F p τ X) = proj F p τ X ∧
    proj F p τ (proj F p (-τ) X) = 0 ∧
    proj F p τ (projZero F p τ X) = 0 ∧
    projZero F p τ (proj F p τ X) = 0 ∧
    projZero F p τ (projZero F p τ X) = projZero F p τ X := by
  obtain ⟨h₁,h₂⟩ := coeff_mode F P hp hτ
  have h₃ := (coeff_mode F P (negative_pair F P hp) (neg_ne_zero.mpr hτ)).2
  rw [neg_neg] at h₃
  have hi : proj F p τ (proj F p τ X) = proj F p τ X := by
    rw [proj_apply,proj_apply,map_smul,h₁,smul_eq_mul,mul_one]
  have hj : proj F p τ (proj F p (-τ) X) = 0 := by
    rw [proj_apply,proj_apply,map_smul,h₂,smul_zero,zero_smul]
  have hk : proj F p (-τ) (proj F p τ X) = 0 := by
    rw [proj_apply,proj_apply,map_smul,h₃,smul_zero,zero_smul]
  refine ⟨hi,hj,?_,?_,projZero_fixed F hτ (projZero_mem F P hp hτ X)⟩
  · change proj F p τ (X - proj F p τ X - proj F p (-τ) X) = _
    rw [map_sub,map_sub,hi,hj,sub_self,sub_zero]
  · change proj F p τ X - proj F p τ (proj F p τ X) - proj F p (-τ) (proj F p τ X) = _
    rw [hi,hk,sub_self,sub_zero]

lemma Q_shift (hp : RealPair F P τ p) (hτ : τ ≠ 0) (X : Pair F) :
    quadratic F P (projZero F p τ X) = quadratic F P X +
      (τ:ℂ)^2 * conj ⟪p.2,X.fst⟫_ℂ * ⟪p.2,X.fst⟫_ℂ -
      conj ⟪p.1,X.snd⟫_ℂ * ⟪p.1,X.snd⟫_ℂ := by
  let a := ⟪p.2,X.fst⟫_ℂ
  let b := ⟪p.1,X.snd⟫_ℂ
  have he : ⟪p.2,p.1⟫_ℂ = 1 := by rw [← inner_conj_symm,hp.1.2.2.1,map_one]
  rw [projZero_apply F p hτ]
  change ⟪X.fst - a • p.1, D F P (X.fst - a • p.1)⟫_ℂ +
    ⟪X.snd - b • p.2, K F P (X.snd - b • p.2)⟫_ℂ = _
  have hd : ⟪X.fst,p.2⟫_ℂ = conj a := (inner_conj_symm _ _).symm
  have hk : ⟪X.snd,p.1⟫_ℂ = conj b := (inner_conj_symm _ _).symm
  simp only [quadratic, map_sub, map_smul, hp.1.1, hp.1.2.1, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, hp.1.2.2.1, he, hd, hk, (mode_adjoints F P hp _).1,
    (mode_adjoints F P hp _).2, Complex.ofReal_neg, Complex.ofReal_pow]
  unfold a b
  ring

lemma cross_identity (a b : ℂ) (t : ℝ) :
    (t:ℂ)^2 * conj (a+b) * (a+b) -
      conj (a * (Complex.I * t) + b * (Complex.I * (-t : ℝ))) *
        (a * (Complex.I * t) + b * (Complex.I * (-t : ℝ))) =
    4 * (t:ℂ)^2 * ((conj a * b).re : ℂ) := by
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
    Complex.conj_im,Complex.I_re,Complex.I_im,sq] <;> norm_num <;> ring

theorem energy_split (hp : RealPair F P τ p) (hτ : τ ≠ 0) (X : Pair F) :
    quadratic F P X = quadratic F P (projZero F p τ X) - 4 * (τ:ℂ)^2 *
      ((conj (coeff F p τ X) * coeff F p (-τ) X).re : ℂ) := by
  have he := cross_identity (coeff F p τ X) (coeff F p (-τ) X) τ
  rw [coeff_add F p hτ, coeff_sub F p hτ] at he
  rw [Q_shift F P hp hτ, ← he]
  ring

theorem energy_center (hp : RealPair F P τ p) (hτ : τ ≠ 0) {X : Pair F}
    (hx : proj F p τ X = 0 ∨ proj F p (-τ) X = 0) : E F P X = E F P (projZero F p τ X) := by
  have aux (a : ℝ) (ha : RealPair F P a p) (h : a ≠ 0) (he : proj F p a X = 0) :
      coeff F p a X = 0 := by
    have hc := congrArg (coeff F p a) he
    rw [proj_apply, map_smul, (coeff_mode F P ha h).1, smul_eq_mul, mul_one, map_zero] at hc
    exact hc
  rw [E,E,energy_split F P hp hτ]
  rcases hx with h|h
  · simp [aux _ hp hτ h]
  · simp [aux _ (negative_pair F P hp) (neg_ne_zero.mpr hτ) h]

end Splitting

section Quantitative

variable {p : H F × H F} {τ d c C δ k L : ℝ}

/-- The minimum of the short-time and fixed-frequency bounds in 2.8(iv). -/
def loss (t : ℝ) := min (P.κ * (|m F P| + θ P) * |t|)
    (Real.sqrt (|m F P| / θ P) + Real.sqrt (θ P / |m F P|))

def modeCost (c C : ℝ) := max (max (4*C) (2*C/c)) (cost c C)
def stableCost (d c C k : ℝ) :=
  Real.sqrt (C / compLower d c C k) * (1 + cost c C)
def groupCost (d c C k : ℝ) := stableCost d c C k + cost c C + modeCost c C

lemma loss_nonneg (t : ℝ) : 0 ≤ loss F P t :=
  le_min (mul_nonneg (mul_nonneg P.hk.le (add_nonneg (abs_nonneg _) (θ_pos P).le))
    (abs_nonneg _)) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma short_transient (h : Control F P d c C δ k L) (ht : Unstable F P d c C τ)
    (hp : RealPair F P τ p) (he : Estimates F P p d c C δ k L) (t : ℝ) :
    transient F P p τ t ≤ max (4*C) (2*C/c) * (P.κ * (|m F P| + θ P) * |t|) := by
  have hu := (h.eigenmode_bounds ht hp he.sizes Complex.norm_I).2
  rw [eigenmode_sq Complex.norm_I] at hu
  have hτ := ht.positive
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  rw [proj_norm, abs_of_pos hτ]
  calc
    _ = P.κ * |t| * (‖p.1‖^2 + τ^2 * ‖p.2‖^2) := by field_simp
    _ ≤ P.κ * |t| * (max (4*C) (2*C/c) * (θ P + |m F P|)) :=
      mul_le_mul_of_nonneg_left hu (mul_nonneg P.hk.le (abs_nonneg _))
    _ = _ := by ring

lemma transient_le (h : Control F P d c C δ k L) (hm : m F P < 0)
    (ht : Unstable F P d c C τ) (hp : RealPair F P τ p)
    (he : Estimates F P p d c C δ k L) (t : ℝ) :
    transient F P p τ t ≤ modeCost c C * loss F P t := by
  have hc := h.bounds.hc
  have hC : 0 < C := by linarith [h.bounds.hC]
  have hc' : 0 < modeCost c C := (cost_pos hc hC).trans_le (le_max_right _ _)
  rw [loss, mul_min_of_nonneg _ _ hc'.le]
  apply le_min
  · refine (short_transient F P h ht hp he t).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (mul_nonneg P.hk.le (add_nonneg (abs_nonneg _) (θ_pos P).le)) (abs_nonneg _))
  · have hu := proj_upper hc hC hm ht he.sizes (abs_of_pos ht.positive)
    refine le_trans (mul_le_of_le_one_left (by positivity) (min_le_left _ _)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    linarith only [hu]

/-- A common constant in 2.8(iii)–(iv). -/
structure Growth (p : H F × H F) (τ B : ℝ) : Prop where
  two : ‖proj F p τ + proj F p (-τ)‖ ≤ B
  zero : ‖projZero F p τ‖ ≤ B
  remainder : ∀ t, ‖S F P t ∘L projZero F p τ‖ ≤ B
  full : ∀ t, ‖S F P t‖ ≤ B * Real.exp (P.κ*τ*|t|) * (1 + loss F P t)
  forward : ∀ t, ‖S F P t ∘L (1 - proj F p τ)‖ ≤
    B + Real.exp (-(P.κ*τ*t)) * ‖proj F p (-τ)‖
  backward : ∀ t, ‖S F P (-t) ∘L (1 - proj F p (-τ))‖ ≤
    B + Real.exp (-(P.κ*τ*t)) * ‖proj F p τ‖

theorem group_estimates (h : Control F P d c C δ k L) (hm : m F P < 0)
    (ht : Unstable F P d c C τ) (hp : RealPair F P τ p)
    (he : Estimates F P p d c C δ k L) :
    Growth F P p τ (1+groupCost d c C k) := by
  have hc := h.bounds.hc
  have hC : 0 < C := by linarith [h.bounds.hC]
  have hcost := cost_pos hc hC
  have hlo := compLower_pos h.bounds.hd h.hk c C
  have ha := (component_scales hc hC hm ht he.sizes).1
  have hb : Real.sqrt (C / compLower d c C k) * (1+‖p.1‖*‖p.2‖) ≤ stableCost d c C k :=
    mul_le_mul_of_nonneg_left (add_le_add_right ha _) (Real.sqrt_nonneg _)
  have hst : 0 ≤ stableCost d c C k := by unfold stableCost; positivity
  have hmc : 0 < modeCost c C := hcost.trans_le (le_max_right _ _)
  have hs : stableCost d c C k ≤ 1 + groupCost d c C k := by unfold groupCost; linarith
  have hn : 1 + ‖p.1‖*‖p.2‖ ≤ 1 + groupCost d c C k := by unfold groupCost; linarith
  have hτ := ht.positive.ne'
  refine ⟨(projSum_le F p hτ).trans (by linarith), (projZero_le F p hτ).trans hn,
    fun t => (stable_group F P hp hτ hlo hC.le he.complementary t).trans (hb.trans hs),
    ?_, ?_, ?_⟩
  · intro t
    refine (growth_basic F P hp ht.positive hlo hC.le he.complementary t).trans ?_
    rw [mul_comm (1 + groupCost _ _ _ _),mul_assoc (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hc₁ : modeCost c C ≤ 1 + groupCost d c C k := by unfold groupCost; linarith
    rw [mul_add (1+groupCost _ _ _ _), mul_one]
    apply add_le_add
    · unfold groupCost
      linarith
    · exact (transient_le F P h hm ht hp he t).trans
        (mul_le_mul_of_nonneg_right hc₁ (loss_nonneg F P t))
  · intro t
    exact (one_sided F P hp hτ hlo hC.le he.complementary t).trans
      (add_le_add (hb.trans hs) le_rfl)
  · intro t
    have hneg := one_sided F P (negative_pair F P hp) (neg_ne_zero.mpr hτ)
      hlo hC.le he.complementary (-t)
    rw [neg_neg, show P.κ * -τ * -t = P.κ*τ*t by ring] at hneg
    exact hneg.trans (add_le_add (hb.trans hs) le_rfl)

/-- Lemma 2.8(iv), with constants uniform in the front, κ and B. -/
theorem uniform_group {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∃ c C ε B : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε ∧ ε ≤ 1/4 ∧ 0 < B ∧
      ∀ F : Front, F.ε ≤ ε → ∀ r : Regime, r.α = α →
        m F (physical r) < 0 →
          ∃ τ, Unstable F (physical r) (d₀ α) c C τ ∧
            ∀ p, RealPair F (physical r) τ p → Growth F (physical r) p τ B := by
  obtain ⟨c,C,k,L,ε,hc,hC,hk,_,hε,hε',hlo,h⟩ := physical_modes ha h1
  refine ⟨c,C,ε,1+groupCost (d₀ α) c C k,hc,hC,hε,hε',?_,?_⟩
  · have hcost := cost_pos hc hC
    have hmc : 0 < modeCost c C := hcost.trans_le (le_max_right _ _)
    unfold groupCost stableCost
    positivity
  intro F hF r hr hm
  obtain ⟨hc',he⟩ := h F hF r hr
  obtain ⟨τ,ht,hs⟩ := he hm
  exact ⟨τ,ht,fun p hp => group_estimates F _ hc' hm ht hp (hs p hp)⟩

end Quantitative

end Gsqg.WeightedGroup
