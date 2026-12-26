module

public import Gsqg.Plane.Local.Angular
public import Gsqg.Plane.Local.Characteristic
public import Gsqg.Plane.Local.Velocity
public import Gsqg.Plane.Local.ToSolves
public import Gsqg.EnergyUnique

/-!
# Incompressibility of the actual planar velocity

The trace of the differentiated convolution is the angular cancellation
integral. In particular no decay of the velocity at any prescribed rate is
assumed in deriving area preservation for a physical solution.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace Gsqg.Plane.Local

variable {α S : ℝ}

theorem pull_directional_input (f : Data) (e : Point) :
    BddInput (fun y => fderiv ℝ (pull f) y e) :=
  ((reg_pull 1 f [] 1).directional e).base.input (left_mem_Icc.mpr zero_le_one)

/-- Vanishing divergence in the product chart. -/
theorem K_divergence (ha : 0 < α) (hb : α < 1) (f : Data) (x : Point) :
    (fderiv ℝ (K α (pull f)) x (1,0)).1 +
      (fderiv ℝ (K α (pull f)) x (0,1)).2 = 0 := by
  let A : E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (L.symm : E →L[ℝ] Point)
  let B : E →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (L.symm : E →L[ℝ] Point)
  let F := fun (e : Point) (z : E) => fderiv ℝ (pull f) (x-L.symm z) e • kernel α z
  have hi (e : Point) : Integrable (F e) := (pull_directional_input f e).integrable ha hb x
  have hA := A.integrable_comp (hi (1,0))
  have hB := B.integrable_comp (hi (0,1))
  have he : (fun z => fderiv ℝ f (L x - z) (kernel α z)) =
      (fun z => A (F (1,0) z) + B (F (0,1) z)) := by
    funext z
    have hz := EnergyUnique.gradient_components
      (fderiv ℝ (pull f) (x-L.symm z)) (L.symm (kernel α z))
    rw [pull_deriv, map_sub, L.apply_symm_apply, L.apply_symm_apply] at hz
    rw [hz]
    dsimp only [F]
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (L.symm _).2]
    rfl
  have hc := angular_zero ha hb f (L x) (by rw [he]; exact hA.add hB)
  rw [he, integral_add hA hB, A.integral_comp_comm (hi _), B.integral_comp_comm (hi _)] at hc
  rw [K_pull_directional ha hb, K_pull_directional ha hb]
  exact hc

theorem physical_div (ha : 0 < α) (hb : α < 1)
    {f : Data} {θ : ScalarPath} {u : VectorPath} (h : Solves α f S θ u) :
    DivergenceFree S (pullVelocity u) := by
  intro t ht x
  rw [pullVelocity_eq h ht]
  exact K_divergence ha hb _ x

end Gsqg.Plane.Local
