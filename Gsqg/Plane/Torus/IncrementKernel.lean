module

public import Gsqg.HeatBound
public import Gsqg.Plane.Multiplier.Heat
public import Gsqg.Plane.Exterior.Coordinates
public import Gsqg.Plane.Exterior.TimeMeasure

/-!
# The planar Riesz increment in product coordinates

The scalar Mellin formula is used separately at the two spatial arguments.
Only the resulting kernel difference will be integrated against an arbitrary
bounded periodic datum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped Real

namespace Gsqg.Plane.Torus
open HeatKernel HeatBound Local

variable {α : ℝ}

/-- Directional derivative of the planar potential, prior to rotation. -/
def directional (α : ℝ) (v z : Point) : ℝ :=
  -α * rieszConstant α * Gsqg.Kernel.radius z ^ (-2-α) * (z.1 * v.1 + z.2 * v.2)

theorem heatD_mellin (ha : 0 < α) (v z : Point) :
    IntegrableOn (fun t : ℝ => t ^ (-α/2) * heatD t v z) (Ioi 0) ∧
    (Gamma (1-α/2))⁻¹ * (∫ t in Ioi (0:ℝ), t ^ (-α/2) * heatD t v z) =
      directional α v z := by
  by_cases hz : z = 0
  · subst z
    simp [heatD, directional]
  have hr := Gsqg.Kernel.radius_pos hz
  have hR : 0 < Gsqg.Kernel.radius z ^ 2 / 4 := by positivity
  obtain ⟨hi,he⟩ := inverted_laplace (show 0 < α/2 + 1 by positivity) hR
  let b := -(z.1 * v.1 + z.2 * v.2) / (8 * π)
  have h (t : ℝ) (ht : 0 < t) :
      t ^ (-α/2) * heatD t v z =
        b * (t ^ (-(α/2 + 1) - 1) * exp (-(Gsqg.Kernel.radius z ^ 2 / 4 / t))) := by
    rw [heatD, heat, show -(α/2 + 1)-1 = -α/2-1-1 by ring,
      Real.rpow_sub_one ht.ne', Real.rpow_sub_one ht.ne',
      show Gsqg.Kernel.radius z ^ 2 / 4 / t = Gsqg.Kernel.radius z ^ 2 / (4*t) by ring]
    unfold b
    ring
  refine ⟨(hi.integrable.const_mul b).congr ?_, ?_⟩
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact (h t ht).symm
  · rw [setIntegral_congr_fun measurableSet_Ioi (f := fun t : ℝ => t ^ (-α/2) * heatD t v z)
        (g := fun t => b * (t ^ (-(α/2 + 1)-1) * exp (-(Gsqg.Kernel.radius z ^ 2 / 4 / t))))
        (fun t ht => h t ht), integral_const_mul, he,
      Real.div_rpow (sq_nonneg _) (by norm_num), ← Real.rpow_natCast_mul hr.le, Nat.cast_ofNat,
      show 2 * -(α/2+1) = -2-α by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),
      div_inv_eq_mul, Real.rpow_add_one (by norm_num : (4:ℝ) ≠ 0),
      Real.Gamma_add_one (by positivity : α/2 ≠ 0), directional, ← Multiplier.coefficient_eq,
      coefficient, Real.rpow_sub_one (by norm_num : (4:ℝ) ≠ 0)]
    unfold b
    ring

private theorem radius_L (z : Point) : ‖L z‖ = Gsqg.Kernel.radius z := by
  simp [Gsqg.Kernel.radius, EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem kernel_directional (α : ℝ) (z : Point) :
    L.symm (kernel α (L z)) = (directional α (0,-1) z, directional α (1,0) z) := by
  rw [kernel, radius_L, map_smul]
  change (-α * rieszConstant α * Gsqg.Kernel.radius z ^ (-2-α)) • (-z.2, z.1) = _
  ext <;> simp [directional]

/-- A scalar component of the increment against the translated lift. -/
def component (α : ℝ) (f : Field) (c x v z : Point) : ℝ :=
  f (c+z) * (directional α v (x-z) - directional α v (0-z))

theorem inc_product (α : ℝ) (f : Field) (c x : Point) :
    Exterior.inc α (fun y => f (c + L.symm y)) x =
      ∫ z : Point, (component α f c x (0,-1) z, component α f c x (1,0) z) := by
  let φ : E → E := fun y => f (c + L.symm y) • kernelIncrement α (L x) 0 y
  have h := Exterior.measurePreserving_L.integral_comp L.toHomeomorph.measurableEmbedding
    (fun z => L.symm (φ z))
  rw [L.symm.integral_comp_comm φ] at h
  have h0 (z : Point) : (0:E) - L z = L (0-z) := by rw [map_sub, map_zero]
  change L.symm (∫ z, φ z) = _
  rw [← h]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  dsimp only [φ, kernelIncrement]
  rw [L.symm_apply_apply, map_smul, map_sub, ← map_sub L, h0, kernel_directional,
    kernel_directional]
  rfl

local instance pointVolume : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {f : Field} {v : Point}

private theorem uniform_bound (hf : SmoothPeriodic f) : ∃ B, ∀ x, ‖f x‖ ≤ B := by
  have hc : IsCompact cell := isCompact_Icc
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hf.1.continuous.continuousOn
  refine ⟨B, fun x => ?_⟩
  obtain ⟨z,hz,k,rfl⟩ := Gsqg.Quotient.exists_cell x
  rw [hf.2]
  exact hB z hz

private theorem translate_heat (f : Field) (v c x : Point) (t : ℝ) :
    (∫ z : Point, heatD t v (x-z) * f (c+z)) =
      ∫ z : Point, heatD t v z * f (c+x-z) := by
  rw [← integral_sub_left_eq_self (fun y => heatD t v y * f (c+x-y)) volume x]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  dsimp only
  rw [show c+x-(x-z) = c+z by abel]

private theorem time_first (ha : 0 < α) (f : Field) (c x v z : Point) :
    component α f c x v z = (Gamma (1-α/2))⁻¹ *
      ∫ t in Ioi (0:ℝ), t ^ (-α/2) * (heatD t v (x-z) - heatD t v (0-z)) * f (c+z) := by
  obtain ⟨hi,he⟩ := heatD_mellin ha v (x-z)
  obtain ⟨hi',he'⟩ := heatD_mellin ha v (0-z)
  rw [component, ← he, ← he', integral_mul_const]
  simp_rw [mul_sub]
  rw [integral_sub hi hi']
  ring

private theorem space_first (hf : SmoothPeriodic f) (hv : UnitDirection v)
    (c x : Point) {t : ℝ} (ht : 0 < t) :
    (∫ z : Point, t ^ (-α/2) * (heatD t v (x-z) - heatD t v (0-z)) * f (c+z)) =
      t ^ (-α/2) * (∫ z : Point, heatD t v z * f (c+x-z)) -
      t ^ (-α/2) * (∫ z : Point, heatD t v z * f (c-z)) := by
  obtain ⟨B,hB⟩ := uniform_bound hf
  have hi (a : Point) : Integrable (fun z => heatD t v (a-z) * f (c+z)) :=
    ((heatD_integrable ht hv).1.comp_sub_left a).mul_bdd
      (hf.1.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (.of_forall fun z => hB (c+z))
  simp_rw [mul_assoc, sub_mul]
  rw [integral_const_mul, integral_sub (hi x) (hi 0), translate_heat, translate_heat,
    add_zero, mul_sub]

/-- Fubini for a bounded periodic density. The weight times the
*difference* must be integrable in the two variables jointly. -/
theorem integral_component (ha : 0 < α) (hf : SmoothPeriodic f) (hv : UnitDirection v)
    (c x : Point) (hdiff : Integrable (fun p : ℝ × Point => p.1 ^ (-α/2) *
      (heatD p.1 v (x-p.2) - heatD p.1 v (0-p.2)))
      ((volume.restrict (Ioi (0:ℝ))).prod volume)) :
    Integrable (component α f c x v) ∧
    (∫ z, component α f c x v z) =
      (Gamma (1-α/2))⁻¹ * ∫ t in Ioi (0:ℝ),
        (t ^ (-α/2) * (∫ z : Point, heatD t v z * f (c+x-z)) -
         t ^ (-α/2) * (∫ z : Point, heatD t v z * f (c-z))) := by
  obtain ⟨B,hB⟩ := uniform_bound hf
  let F := fun (t : ℝ) (z : Point) =>
    t ^ (-α/2) * (heatD t v (x-z) - heatD t v (0-z)) * f (c+z)
  have hi : Integrable F.uncurry ((volume.restrict (Ioi (0:ℝ))).prod volume) :=
    hdiff.mul_bdd
      (hf.1.continuous.comp (continuous_const.add continuous_snd)).aestronglyMeasurable
      (.of_forall fun p => hB (c+p.2))
  have he : component α f c x v =
      fun z => (Gamma (1-α/2))⁻¹ * ∫ t in Ioi (0:ℝ), F t z :=
    funext (time_first ha f c x v)
  rw [he]
  refine ⟨hi.integral_prod_right.const_mul _, ?_⟩
  rw [integral_const_mul, ← integral_integral_swap hi]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => space_first hf hv c x ht

end Gsqg.Plane.Torus
