module

public import Gsqg.Plane.Multiplier.Heat

/-!
# Mellin integration on the physical and frequency sides

A bounded integrable test controls the singularity at the origin whenever
the radial exponent is less than two. The argument applies to both powers
`α` and `2 - α`, without any cancellation at frequency zero.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Real FourierTransform RealInnerProductSpace

namespace Gsqg.Plane.Multiplier

variable {α β B : ℝ}

theorem radial_weight_integrable {F : Type} [NormedAddCommGroup F]
    (hβ : 0 < β) (h₂ : β < 2) {g : E → F} (hi : Integrable g)
    (hb : ∀ z, ‖g z‖ ≤ B) :
    Integrable (fun z => ‖z‖ ^ (-β) * ‖g z‖) := by
  let w := fun z : E => ‖z‖ ^ (-β)
  have hw : Measurable w := measurable_id.norm.pow_const _
  have hp (z : E) : 0 ≤ w z := Real.rpow_nonneg (norm_nonneg _) _
  have hl : LocallyIntegrable w volume :=
    locallyIntegrable_of_norm_le_rpow (C := 1) (α := β)
      (by simp [E]) (by simp [E]; exact h₂)
      (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hp z), one_mul])
      hw.aestronglyMeasurable
  have hs : Integrable ((closedBall (0 : E) 1).indicator w) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (hl.integrableOn_isCompact (isCompact_closedBall _ _))
  refine ((hs.mul_const B).add hi.norm).mono'
    (hw.aestronglyMeasurable.mul hi.norm.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  change ‖w z * ‖g z‖‖ ≤ (closedBall (0 : E) 1).indicator w z * B + ‖g z‖
  rw [Real.norm_of_nonneg (mul_nonneg (hp z) (norm_nonneg _))]
  by_cases hz : z ∈ closedBall (0 : E) 1
  · rw [indicator_of_mem hz]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hb z) (hp z)) (norm_nonneg _)
  · rw [indicator_of_notMem hz, zero_mul, zero_add]
    rw [mem_closedBall_zero_iff, not_le] at hz
    have he : w z ≤ 1 := by
      simpa [w] using Real.rpow_le_rpow_of_nonpos zero_lt_one hz.le (neg_nonpos.mpr hβ.le)
    exact mul_le_of_le_one_left (norm_nonneg _) he

private abbrev time := volume.restrict (Ioi (0 : ℝ))

/-- Integrating a positive kernel in time preserves the exact absolute mass
at each nonzero spatial point. Thus the order of integration may be reversed. -/
theorem thermal_integral {H : ℝ → E → ℝ} {p : E → ℝ} {g : E → ℂ}
    (hm : Measurable (Function.uncurry H)) (hp : ∀ t, 0 < t → ∀ z, 0 ≤ H t z)
    (ht : ∀ z : E, z ≠ 0 → IntegrableOn (fun t => H t z) (Ioi 0) ∧
      (∫ t in Ioi 0, H t z) = p z)
    (hg : Measurable g) (hi : Integrable (fun z => p z * ‖g z‖)) :
    Integrable (fun z => p z • g z) ∧
    (∫ z, p z • g z) = (∫ t in Ioi 0, ∫ z, H t z • g z) := by
  let F (t : ℝ) (z : E) := H t z • g z
  have hF : Measurable (Function.uncurry F) := hm.smul (hg.comp measurable_snd)
  have hz : ∀ᵐ z : E ∂volume, z ≠ 0 := by simp [ae_iff]
  have habs (z : E) (hz : z ≠ 0) : (∫ t in Ioi 0, ‖F t z‖) = p z * ‖g z‖ := by
    rw [← (ht z hz).2, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    unfold F
    rw [norm_smul, Real.norm_of_nonneg (hp t ht z)]
  have hprod : Integrable (Function.uncurry F) (time.prod volume) := by
    apply (integrable_prod_iff' hF.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hz] with z hz
      exact (ht z hz).1.integrable.smul_const (g z)
    · refine hi.congr ?_
      filter_upwards [hz] with z hz
      exact (habs z hz).symm
  have he : (fun z => p z • g z) =ᵐ[volume] fun z => ∫ t in Ioi 0, F t z := by
    filter_upwards [hz] with z hz
    rw [← (ht z hz).2, ← integral_smul_const]
  refine ⟨hprod.integral_prod_right.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  exact (integral_integral_swap hprod).symm

theorem potentialKernel_integral (ha : 0 < α) (hu : α < 1)
    {g : E → ℂ} (hm : Measurable g) (hi : Integrable g) (hb : ∀ z, ‖g z‖ ≤ B) :
    Integrable (fun z => potentialKernel α z • g z) ∧
    (∫ z, potentialKernel α z • g z) =
      ∫ t in Ioi 0, weight α t • ∫ z, heat t z • g z := by
  have hw := radial_weight_integrable ha (by linarith) hi hb
  have hp : Integrable (fun z => potentialKernel α z * ‖g z‖) := by
    simp only [potentialKernel, mul_assoc]
    exact hw.const_mul _
  have h := thermal_integral (H := fun t z => weight α t * heat t z)
    (by unfold Function.uncurry weight heat; fun_prop)
    (fun _ ht => heat_weight_nonneg hu ht) (fun _ hz => heat_time_integral ha hz) hm hp
  simp only [mul_smul, integral_smul] at h
  exact h

theorem potentialSymbol_integral (ha : 0 < α) (hu : α < 1)
    {g : E → ℂ} (hm : Measurable g) (hi : Integrable g) (hb : ∀ z, ‖g z‖ ≤ B) :
    Integrable (fun ζ => potentialSymbol α ζ • g ζ) ∧
    (∫ ζ, potentialSymbol α ζ • g ζ) =
      ∫ t in Ioi 0, weight α t • ∫ ζ, response t ζ • g ζ := by
  have hw := radial_weight_integrable
    (show 0 < 2 - α by linarith) (by linarith) hi hb
  have hp : Integrable (fun ζ => potentialSymbol α ζ * ‖g ζ‖) := by
    rw [show -(2 - α) = α - 2 by ring] at hw
    simp only [potentialSymbol, norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le,
      Real.mul_rpow Real.two_pi_pos.le (norm_nonneg _)]
    simp only [mul_assoc ((2 * π) ^ (α - 2))]
    exact hw.const_mul _
  have h := thermal_integral (H := fun t ζ => weight α t * response t ζ)
    (by unfold Function.uncurry weight response; fun_prop)
    (fun _ ht => response_weight_nonneg hu ht) (fun _ hz => response_time_integral hu hz) hm hp
  simp only [mul_smul, integral_smul] at h
  exact h

/-- The potential and its continuous-frequency multiplier have the same
bilinear pairing. No complex conjugation occurs in this identity. -/
theorem riesz_pairing (ha : 0 < α) (hu : α < 1)
    {g a : E → ℂ} {A : ℝ} (hm : Measurable g) (hi : Integrable g) (hb : ∀ z, ‖g z‖ ≤ B)
    (ham : Measurable a) (hai : Integrable a) (hab : ∀ ζ, ‖a ζ‖ ≤ A) (he : 𝓕 a = g) :
    Integrable (fun z => potentialKernel α z • g z) ∧
    Integrable (fun ζ => potentialSymbol α ζ • a ζ) ∧
    (∫ z, potentialKernel α z • g z) = ∫ ζ, potentialSymbol α ζ • a ζ := by
  obtain ⟨hz,hz'⟩ := potentialKernel_integral ha hu hm hi hb
  obtain ⟨hζ,hζ'⟩ := potentialSymbol_integral ha hu ham hai hab
  refine ⟨hz,hζ,hz'.trans (Eq.trans ?_ hζ'.symm)⟩
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [← he, heat_pairing ht hai]

end Gsqg.Plane.Multiplier
