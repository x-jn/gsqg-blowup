module

public import Gsqg.Plane.Local.Extension
public import Gsqg.Plane.Local.Gradient
public import Gsqg.Plane.Local.GradientEnergy

/-!
# From velocity estimates to a continuation criterion

Here the speed and the spatial derivative of the velocity are bounded
explicitly. The estimates for the Euclidean gSQG kernel are supplied in
the continuation theorem.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Module
open scoped ENNReal

namespace Gsqg.Plane.Local

variable {α S T p U D M B : ℝ} {f : Data} {θ : ScalarPath} {u : VectorPath}

/-- The weighted estimate only needs the integral of a time-dependent
spatial Lipschitz bound. It holds up to and including the time faces. -/
theorem weighted_growth (h : Solves α f S θ u) (hv : SmoothField S (pullVelocity u))
    (hM : 0 ≤ M) (hf : AtMost 2 1 (pull f) M) (hU : 0 ≤ U)
    (hu : ∀ t ∈ Icc 0 S, ∀ x, ‖pullVelocity u t x‖ ≤ U)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 S)) (h₀ : ∀ t ∈ Icc 0 S, 0 ≤ g t)
    (hl : ∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (pullVelocity u t) x‖ ≤ g t) :
    AtMost 2 1 (pull (θ S)) (2 * M * Real.exp (8 * U * S + 8 * ∫ t in (0:ℝ)..S, g t)) := by
  have he := gradient_energy (ofSolves h) hv hM hf hU hu hg h₀ hl
  have heq : (∫ t in (0:ℝ)..S, 8 * U + 8 * g t) = 8 * U * S + 8 * ∫ t in (0:ℝ)..S, g t := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hg.const_mul 8).intervalIntegrable_of_Icc h.positive.le), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul, mul_comm S]
  rwa [heq] at he

/-- A uniform speed bound and an integrable Lipschitz majorant imply
strict prolongation. The majorant may depend on the shorter interval. -/
theorem continue_of_lipschitz (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : RegularBefore α f T θ u) (hU : 0 ≤ U)
    (hV : ∀ S, 0 < S → S < T → SmoothField S (pullVelocity u) ∧
      (∀ t ∈ Icc 0 S, ∀ x, ‖pullVelocity u t x‖ ≤ U) ∧
      ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 S) ∧ (∀ t ∈ Icc 0 S, 0 ≤ g t) ∧
        (∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (pullVelocity u t) x‖ ≤ g t) ∧
        (∫ t in (0:ℝ)..S, g t) ≤ B) :
    ∃ R, T < R ∧ ExistsThrough α f R := by
  obtain ⟨M,hM,hf⟩ := pull_bound f 2 1
  refine continue_of_weight (M := 2 * M * Real.exp (8 * U * T + 8 * B))
    ha hb hT h (by positivity) ?_
  intro S hS hst w hw x
  obtain ⟨hv,hu,g,hg,h₀,hl,hB⟩ := hV S hS hst
  refine (weighted_growth (h S hS hst) hv hM hf hU hu hg h₀ hl w hw x).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add
    (mul_le_mul_of_nonneg_left hst.le (by positivity))
    (mul_le_mul_of_nonneg_left hB (by positivity)))) (by positivity)

/-- The differential of the velocity is estimated in terms of the
unweighted Euclidean gradient alone. -/
theorem continue_of_gradient_control (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : RegularBefore α f T θ u) (hp : 0 ≤ p) (hU : 0 ≤ U) (hD : 0 ≤ D)
    (hV : ∀ S, 0 < S → S < T → SmoothField S (pullVelocity u) ∧
      (∀ t ∈ Icc 0 S, ∀ x, ‖pullVelocity u t x‖ ≤ U) ∧
      (∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (pullVelocity u t) x‖ ≤ D * grad (θ t) ^ p))
    (hB : ∀ S : ℝ, 0 < S → S < T → (∫ t in (0:ℝ)..S, grad (θ t) ^ p) ≤ B) :
    ∃ R, T < R ∧ ExistsThrough α f R := by
  refine continue_of_lipschitz (B := D * B) ha hb hT h hU ?_
  intro S hS hst
  obtain ⟨hv,hu,hl⟩ := hV S hS hst
  refine ⟨hv,hu,_,(continuousOn_grad_rpow (h S hS hst).decay hp).const_mul D,
    fun t _ => mul_nonneg hD (Real.rpow_nonneg (grad_nonneg _) _), hl, ?_⟩
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hB _ hS hst) hD

theorem first_le_grad (f : Data) (i : Fin 2) (x : Point) :
    |MixedDeriv.jet [i] (pull f) x| ≤ grad f := by
  have he : ‖L (Basis.finTwoProd ℝ i)‖ = 1 := by
    fin_cases i <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change |fderiv ℝ (pull f) x (Basis.finTwoProd ℝ i)| ≤ _
  rw [pull_deriv, ← Real.norm_eq_abs]
  refine ((fderiv ℝ f (L x)).le_opNorm _).trans ?_
  rw [he,mul_one]
  exact norm_fderiv_le_grad f _

theorem grad_le_first (hM : 0 ≤ M)
    (h : ∀ i : Fin 2, ∀ x, |MixedDeriv.jet [i] (pull f) x| ≤ M) :
    grad f ≤ 2 * M := by
  refine grad_le (by positivity) fun x => ?_
  have hA : ‖fderiv ℝ (pull f) (L.symm x)‖ ≤ 2 * M :=
    two_columns hM (fun i => by rw [Real.norm_eq_abs]; exact h i _)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have hB : ‖L.symm z‖ ≤ ‖z‖ := by
    have he := (Q_bounds (L.symm z)).1
    rw [Q_eq, L.apply_symm_apply] at he
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hd := (fderiv ℝ (pull f) (L.symm x)).le_opNorm (L.symm z)
  rw [pull_deriv, L.apply_symm_apply, L.apply_symm_apply] at hd
  exact hd.trans (mul_le_mul hA hB (norm_nonneg _) (by positivity))

/-- The unweighted gradient estimate is independent of the speed. -/
theorem gradient_growth (h : Solves α f S θ u) (hv : SmoothField S (pullVelocity u))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 S)) (h₀ : ∀ t ∈ Icc 0 S, 0 ≤ g t)
    (hl : ∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (pullVelocity u t) x‖ ≤ g t) :
    grad (θ S) ≤ 4 * grad f * Real.exp (8 * ∫ t in (0:ℝ)..S, g t) := by
  have hf := grad_nonneg f
  have hi := gradient_pure (ofSolves h) hv hf (first_le_grad f) hg h₀ hl
  have he := grad_le_first (f := θ S)
    (M := 2 * grad f * Real.exp (∫ t in (0:ℝ)..S, 8 * g t)) (by positivity) hi
  rw [intervalIntegral.integral_const_mul] at he
  exact he.trans_eq (by ring)

end Gsqg.Plane.Local
