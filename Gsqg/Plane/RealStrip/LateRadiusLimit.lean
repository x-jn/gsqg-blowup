module

public import Gsqg.LateRadiusLimit
public import Gsqg.Plane.RealStrip.LateSynthesis

@[expose] public section

/-! # Uniform analytic bound on the real correction including its constant extension -/

noncomputable section
open MeasureTheory Filter
namespace Gsqg.Plane.RealStrip.LateRadiusLimit

export Gsqg.LateRadiusLimit (Path Analytic of_major factor factor_nn factor_half mass mass_nn
  mass_meas tendsto_mass Weighted raw raw_cont raw_bound raw_change convergence small
  of_representative primed primed_small of_point)

variable {ρ : ℝ}

open Gsqg.Plane.RealStrip.LateSynthesis (U major major_mass major_integrable major_le radiusOK)
open scoped Gsqg.GraphFront

/-- The actual extended correction inherits the uniform estimate from
its encoded late-strip norm. The lower bound for the radius applies
also to the constant extension to the left of the joining time. -/
theorem correction {F : Weighted.Front} {p : LateSpace.Params}
    (z : Correction.Space F p) (h : radiusOK p ρ) :
    Analytic ρ (LateSpace.bot p * ‖z‖) ((LateSynthesis.integrable z).toL1 (U z)) := by
  refine of_point _ (major_integrable z) (major_mass z)
    (Eventually.of_forall fun k => norm_nonneg _) (Eventually.of_forall fun k t => ?_)
  have hb := major_le z t k
  rw [LateSynthesis.row_eq] at hb
  refine le_trans ?_ hb
  exact mul_le_mul_of_nonneg_right ((Real.exp_monotone
    (mul_le_mul_of_nonneg_right (h.2 t) (abs_nonneg k))).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_right (abs_nonneg _))))
        (norm_nonneg _)

end Gsqg.Plane.RealStrip.LateRadiusLimit
