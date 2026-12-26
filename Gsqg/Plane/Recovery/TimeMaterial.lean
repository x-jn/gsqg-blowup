module

public import Gsqg.Plane.Recovery.TimeMotion
public import Gsqg.Plane.Recovery.TimeScale
public import Gsqg.Plane.Core.MotionZoom
public import Gsqg.Plane.Core.Terminal.Transport

/-!
# Bounds with a material origin

The only cost of a wave with amplitude m and plateau radius r is
m r^(-α). The linear growth estimate for that wave holds on the full
plane. For a remaining source bounded by m it is needed only beyond r.
Both velocities below are increments from the moving origin.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Recovery.Time

open Set Core
open scoped ContDiff

theorem material_cost {α : ℝ} (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 0 < C ∧
      (∀ {f : Field} {r m D : ℝ}, 0 < r → 0 ≤ m → m * r ^ (-α) ≤ D →
        ContDiff ℝ ∞ f → HasCompactSupport f → (∀ z, f z ∈ Icc (0 : ℝ) 1) →
        (∀ z, Kernel.radius z < 2*r → f z = 1) →
        ∀ z, ‖m • relativeK α f z‖ ≤ C * D * ‖z‖) ∧
      (∀ {f : Field} {r m D : ℝ}, 0 < r → 0 ≤ m → m * r ^ (-α) ≤ D →
        Continuous f → HasCompactSupport f → (∀ z, |f z| ≤ m) →
        ∀ z, r ≤ Kernel.radius z → ‖relativeK α f z‖ ≤ C * D * ‖z‖) := by
  obtain ⟨B,hB,hinc⟩ := K_holder ha hu
  obtain ⟨A,_,hA⟩ := Old.single_bound ha hu
  let C := max (OldStrips.analytic A 0) (B * (1/2 : ℝ) ^ (-α))
  have hC : 0 < C := lt_of_lt_of_le
    (by positivity : 0 < B * (1/2 : ℝ) ^ (-α)) (le_max_right _ _)
  refine ⟨C, hC, ?_, ?_⟩
  · intro f r m D hr hm hcost hs hc hb hp z
    have hz : ‖relativeK α f z‖ ≤ C * r ^ (-α) * ‖z‖ := by
      refine wave_increment ha hr hB.le (Terminal.K_smooth ha hu hs hc) ?_ ?_ z
      · intro x hx
        simpa only [pow_zero, inv_one, mul_one] using
          hA hr hs.continuous hc hb hp hx 0
      · intro x
        have h (y : Point) : |f y| ≤ 1 := by
          rw [abs_of_nonneg (hb y).1]
          exact (hb y).2
        simpa only [mul_one] using hinc hs.continuous hc h x
    rw [norm_smul, Real.norm_of_nonneg hm]
    calc
      _ ≤ m * (C * r ^ (-α) * ‖z‖) := mul_le_mul_of_nonneg_left hz hm
      _ = C * (m * r ^ (-α)) * ‖z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hC.le) (norm_nonneg _)
  · intro f r m D hr hm hcost hf hc hb z hz
    calc
      _ ≤ B * m * ‖z‖ ^ (1-α) := hinc hf hc hb z
      _ ≤ B * m * ((1/2 : ℝ) ^ (-α) * r ^ (-α) * ‖z‖) :=
        mul_le_mul_of_nonneg_left (holder_linear ha hr hz) (mul_nonneg hB.le hm)
      _ = B * (1/2 : ℝ) ^ (-α) * (m * r ^ (-α)) * ‖z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul
        (le_max_right _ _) hcost (by positivity) hC.le) (norm_nonneg _)

/-- In the moving frame the spatial derivative at the origin is still
the derivative of the absolute velocity. The time estimate depends only
on the weighted radius cost and the speed outside the plateau. -/
theorem material_rate {α : ℝ} (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S B D m : ℝ} {r : ℝ → ℝ} {Φ Ψ u : Velocity} {f : Field},
      Core.Motion S u Φ Ψ → 0 ≤ B → 0 < m → 0 ≤ D →
      (∀ t ∈ Icc 0 S, 0 < r t) → (∀ t ∈ Icc 0 S, m * r t ^ (-α) ≤ D) →
      Continuous f → HasCompactSupport f → (∀ z, f z ∈ Icc (0 : ℝ) 1) →
      (∀ t ∈ Icc 0 S, ∀ z, Kernel.radius z < 2*r t → f (Ψ t z) = 1) →
      (∀ t ∈ Icc 0 S, ∀ z, r t ≤ Kernel.radius z → ‖u t z‖ ≤ B * ‖z‖) →
      ∀ t ∈ Icc 0 S, ∀ s ∈ Icc 0 S,
        ‖m • fderiv ℝ (Local.K α (f ∘ Ψ t)) 0 -
          m • fderiv ℝ (Local.K α (f ∘ Ψ s)) 0‖ ≤ C * B * D * |t-s| := by
  obtain ⟨C, hC, bound⟩ := single_motion ha hu
  refine ⟨C, hC, ?_⟩
  intro S B D m r Φ Ψ u f flow hB hm hD hr hcost hf hc hb hp hv t ht s hs
  have hu' (w : ℝ) (hw : w ∈ Icc 0 S) : 0 < r w ∧ r w ^ (-α) ≤ D/m :=
    ⟨hr w hw, (le_div_iff₀ hm).mpr ((mul_comm _ _).le.trans (hcost w hw))⟩
  have h := bound flow hB (div_nonneg hD hm.le) hu' hf hc hb hp hv t ht s hs
  rw [← smul_sub m (fderiv ℝ (Local.K α (f ∘ Ψ t)) 0)
    (fderiv ℝ (Local.K α (f ∘ Ψ s)) 0), norm_smul, Real.norm_of_nonneg hm.le]
  refine (mul_le_mul_of_nonneg_left h hm.le).trans_eq ?_
  field_simp

end Gsqg.Plane.Recovery.Time
