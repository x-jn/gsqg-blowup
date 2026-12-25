module

public import Gsqg.WeightedConjugacy

@[expose] public section

/-!
# Frozen evolution and negative frequency

This file identifies the group in §2.1 with the operator exponential,
proves uniqueness in the strong derivative class, transports the group
to the scalar weighted equation, and treats frequency reflection.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate
namespace Gsqg.WeightedFlow

open Weighted WeightedBlock WeightedConjugacy

variable (F : Front) (P : Data)

section Flow

open NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

def evolve (L : E →L[ℂ] E) (t : ℝ) := exp (t • L.restrictScalars ℝ)

omit [CompleteSpace E] in
lemma evolve_zero (L : E →L[ℂ] E) : evolve L 0 = 1 := by simp [evolve]

theorem evolve_add (L : E →L[ℂ] E) (s t : ℝ) :
    evolve L (s+t) = evolve L s * evolve L t := by
  rw [evolve, evolve, evolve, add_smul]
  let _ := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  exact exp_add_of_commute (((Commute.refl (L.restrictScalars ℝ)).smul_left s).smul_right t)

theorem evolve_derivative (L : E →L[ℂ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s => evolve L s x) (L (evolve L t x)) t := by
  have h := hasDerivAt_exp_smul_const' (L.restrictScalars ℝ) t
  have h' := h.clm_apply (hasDerivAt_const (𝕜 := ℝ) t x)
  rw [map_zero, add_zero] at h'
  exact h'

lemma evolve_constant (L : E →L[ℂ] E) {u : ℝ → E}
    (hu : ∀ t, HasDerivAt u (L (u t)) t) (t : ℝ) : evolve (-L) t (u t) = u 0 := by
  have hd (s : ℝ) : HasDerivAt (fun y => evolve (-L) y (u y)) 0 s := by
    have h := hasDerivAt_exp_smul_const ((-L).restrictScalars ℝ) s
    have h' := h.clm_apply (hu s)
    change HasDerivAt _ (evolve (-L) s ((-L) (u s)) + evolve (-L) s (L (u s))) s at h'
    rw [show (-L) (u s) = -L (u s) from rfl, map_neg, neg_add_cancel] at h'
    exact h'
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  rw [evolve_zero] at hc
  exact hc

theorem evolve_unique (L : E →L[ℂ] E) {u : ℝ → E}
    (hu : ∀ t, HasDerivAt u (L (u t)) t) (t : ℝ) : u t = evolve L t (u 0) := by
  have he : evolve (-L) t = evolve L (-t) := by simp [evolve]
  rw [← evolve_constant L hu t, he]
  change u t = (evolve L t * evolve L (-t)) (u t)
  rw [← evolve_add, add_neg_cancel, evolve_zero]
  rfl

lemma intertwine_derivative {v : ℝ → Pair F} {t : ℝ}
    (hv : HasDerivAt v (block F P (v t)) t) :
    HasDerivAt (fun t => energy F (v t)) (scalar F P (energy F (v t))) t := by
  rw [intertwine]
  exact ((change F).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hv

theorem derivative_iff {v : ℝ → Pair F} {t : ℝ} :
    HasDerivAt v (block F P (v t)) t ↔
      HasDerivAt (fun t => energy F (v t)) (scalar F P (energy F (v t))) t := by
  refine ⟨intertwine_derivative F P, ?_⟩
  intro h
  rw [intertwine] at h
  have h' := ((change F).symm.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (fun s => (change F).symm (change F (v s)))
    ((change F).symm (change F (block F P (v t)))) t at h'
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h'

theorem evolve_intertwine (v : Pair F) (t : ℝ) :
    energy F (evolve (block F P) t v) = evolve (scalar F P) t (energy F v) := by
  let u := fun s => energy F (evolve (block F P) s v)
  have hu (s : ℝ) : HasDerivAt u (scalar F P (u s)) s :=
    intertwine_derivative F P (evolve_derivative (block F P) v s)
  have he := evolve_unique (scalar F P) hu t
  unfold u at he
  rw [evolve_zero] at he
  exact he

theorem evolve_norm (t : ℝ) : ‖evolve (scalar F P) t‖ = ‖evolve (block F P) t‖ := by
  let L := evolve (block F P) t
  let T := evolve (scalar F P) t
  have he (x : Pair F) : ‖T (energy F x)‖ = Real.sqrt 2 * ‖L x‖ := by
    rw [show T (energy F x) = energy F (L x) from (evolve_intertwine F P x t).symm, energy_norm]
  change ‖T‖ = ‖L‖
  apply le_antisymm
  · apply T.opNorm_le_bound (norm_nonneg _)
    intro f
    obtain ⟨x,rfl⟩ := energy_onto F f
    rw [he, energy_norm, mul_left_comm ‖L‖]
    exact mul_le_mul_of_nonneg_left (L.le_opNorm x) (Real.sqrt_nonneg _)
  · apply L.opNorm_le_bound (norm_nonneg _)
    intro x
    apply (mul_le_mul_iff_right₀ (show 0 < Real.sqrt 2 by positivity)).mp
    rw [← he, mul_left_comm (Real.sqrt 2), ← energy_norm]
    exact T.le_opNorm _

end Flow

section Reflection

/-- Conjugation on weighted or unweighted classes is continuous over ℝ. -/
def reflect (m : Measure ℝ) : Lp ℂ 2 m →L[ℝ] Lp ℂ 2 m :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 m

theorem reflect_apply {m : Measure ℝ} (f : Lp ℂ 2 m) : reflect m f = star f := by
  apply Lp.ext
  exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL f).trans (Lp.coeFn_star f).symm

def pairStar (v : Pair F) : Pair F := WithLp.toLp 2 (star v.fst, star v.snd)

theorem energy_pairStar (v : Pair F) : energy F (pairStar F v) = star (energy F v) := by
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_star (energy F v)).symm
  rw [Filter.EventuallyEq, ae_weighted, ae_split]
  constructor
  · filter_upwards [(energy_formula F (pairStar F v)).1, (energy_formula F v).1,
      star_ae F v.fst, star_ae F v.snd] with x hx hv hp hq
    change energy F (pairStar F v) x = conj (energy F v x)
    change energy F (pairStar F v) x = (star v.fst x + star v.snd x) / F.φ x at hx
    rw [hx, hv, hp, hq, map_div₀, map_add, Complex.conj_ofReal]
  · filter_upwards [(energy_formula F (pairStar F v)).2, (energy_formula F v).2,
      star_ae F v.fst, star_ae F v.snd] with x hx hv hp hq
    change energy F (pairStar F v) (-x) = conj (energy F v (-x))
    change energy F (pairStar F v) (-x) = (star v.snd x - star v.fst x) / F.φ x at hx
    rw [hx, hv, hp, hq, map_div₀, map_sub, Complex.conj_ofReal]

lemma star_scaled (z : ℂ) (f : H F) : star (z • f) = conj z • star f := by
  apply Lp.ext
  filter_upwards [star_ae F (z • f), Lp.coeFn_smul z f, Lp.coeFn_smul (conj z) (star f),
    star_ae F f] with x hx hf hg he
  rw [hx, hf, hg, Pi.smul_apply, Pi.smul_apply, he, smul_eq_mul, smul_eq_mul, map_mul]

/-- Reversal of horizontal frequency replaces −iκ by iκ. -/
theorem pairStar_block (v : Pair F) :
    pairStar F (block F P v) = -(block F P (pairStar F v)) := by
  change WithLp.toLp 2 (star ((-Complex.I * P.κ) • K F P v.snd),
      star ((-Complex.I * P.κ) • D F P v.fst)) =
    WithLp.toLp 2 (-((-Complex.I * P.κ) • K F P (star v.snd)),
      -((-Complex.I * P.κ) • D F P (star v.fst)))
  rw [star_scaled, star_scaled, star_K, star_D, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, neg_neg, neg_mul, neg_smul, neg_neg, neg_smul, neg_neg]

theorem star_scalar_op (f : W F) : star (scalar F P f) = -(scalar F P (star f)) := by
  obtain ⟨v,rfl⟩ := energy_onto F f
  rw [intertwine, ← energy_pairStar, ← energy_pairStar, pairStar_block, map_neg, intertwine]

theorem reflected_solution (f : W F) (t : ℝ) :
    star (evolve (scalar F P) t f) = evolve (-(scalar F P)) t (star f) := by
  let u := fun s => star (evolve (scalar F P) s f)
  have hd (s : ℝ) : HasDerivAt u ((-(scalar F P)) (u s)) s := by
    have h := (reflect (weighted F)).hasFDerivAt.comp_hasDerivAt s
      (evolve_derivative (scalar F P) f s)
    simp only [Function.comp_def, reflect_apply, star_scalar_op] at h
    exact h
  have he := evolve_unique (-(scalar F P)) hd t
  unfold u at he
  rw [evolve_zero] at he
  exact he

theorem pair_reflected_solution (v : Pair F) (t : ℝ) :
    pairStar F (evolve (block F P) t v) = evolve (-(block F P)) t (pairStar F v) := by
  apply (change F).injective
  have ht {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
      [IsScalarTower ℝ ℂ E] (L : E →L[ℂ] E) : evolve (-L) t = evolve L (-t) := by
    simp [evolve]
  rw [change_apply, change_apply, energy_pairStar, evolve_intertwine, reflected_solution,
    ht (scalar F P), ht (block F P), evolve_intertwine, energy_pairStar]

end Reflection

section ComplexExponential

open NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]

/-- Restriction preserves multiplication and hence the operator exponential. -/
def realRestriction : (E →L[ℂ] E) →+* E →L[ℝ] E where
  toFun := ContinuousLinearMap.restrictScalars ℝ
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem evolve_complex [CompleteSpace E] (L : E →L[ℂ] E) (t : ℝ) :
    evolve L t = (exp ((t : ℂ) • L)).restrictScalars ℝ := by
  let _ := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  let _ := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  have hc : Continuous (realRestriction : (E →L[ℂ] E) →+* E →L[ℝ] E) :=
    ContinuousLinearMap.continuous_restrictScalars ℝ
  have he : realRestriction ((t : ℂ) • L) = t • L.restrictScalars ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    change (t : ℂ) • L x = t • L x
    exact IsScalarTower.algebraMap_smul ℂ t (L x)
  rw [evolve, ← he, ← map_exp realRestriction hc]
  rfl

end ComplexExponential

/-- A solution is strongly differentiable in weighted L². Its derivative
class agrees with the convolution at each time almost everywhere in space. -/
def Solves (f : ℝ → W F) : Prop :=
  ∀ t, ∃ g : W F, HasDerivAt f g t ∧
    ∀ᵐ y ∂weighted F, g y = Complex.I * P.κ *
      (-background F P y * f t y + conv F P.G (fun z => (p F z : ℂ) * f t z) y)

theorem solves_iff (f : ℝ → W F) :
    Solves F P f ↔ ∀ t, HasDerivAt f (scalar F P (f t)) t := by
  constructor
  · intro h t
    obtain ⟨g,hg,hg'⟩ := h t
    rwa [← (scalar_iff F P _ _).mpr hg']
  · exact fun h t => ⟨_,h t,scalar_ae F P _⟩

theorem scalar_solution (f₀ : W F) :
    ∃! f : ℝ → W F, f 0 = f₀ ∧ Solves F P f := by
  refine ⟨fun t => evolve (scalar F P) t f₀, ⟨?_,(solves_iff F P _).mpr
    (evolve_derivative _ _)⟩, ?_⟩
  · dsimp only
    rw [evolve_zero]
    rfl
  · rintro f ⟨h₀,hf⟩
    funext t
    rw [evolve_unique _ ((solves_iff F P f).mp hf), h₀]

theorem scalar_solution_from_block (v : Pair F) :
    Solves F P (fun t => energy F (evolve (block F P) t v)) :=
  (solves_iff F P _).mpr fun t => intertwine_derivative F P (evolve_derivative _ _ t)

end Gsqg.WeightedFlow
