module

public import Gsqg.Plane.Exterior.Slope

/-!
# Choosing the radius and the two component bounds

The size of the core and the observation horizon have already been fixed
when the radius and the interpolation tolerance are chosen.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace Gsqg.Plane.Exterior

/-- The last three estimates bound, respectively, the field, the spatial
derivatives of positive order and the time variation of the observed matrix.
The coefficient `B` comes from the transport of the derivative kernel. -/
structure Tolerance (α R ε D T η B : ℝ) : Prop extends Window α R ε D T where
  field : 2 * unitSlope α * ε ≤ η
  spatial : 2 * loss α * ε ≤ η
  temporal : 16 * B * D * loss α * ε ≤ η

private theorem small_multiple (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), a * x < b := by
  have h : Tendsto (fun x : ℝ => a*x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => a*x) (𝓝[>] (0:ℝ)) (𝓝 (a*0)) :=
      (continuous_const.mul continuous_id : Continuous fun x : ℝ => a*x).continuousWithinAt
    rwa [mul_zero] at ht
  exact h.eventually (gt_mem_nhds hb)

theorem choose_parameters {α T η : ℝ} (ha : 0 < α) (hη : 0 < η) (r B : ℝ) :
    ∃ R₁ ε D : ℝ, 0 < R₁ ∧ 0 < ε ∧ ∀ R : ℝ, R₁ ≤ R →
      24 * r ≤ R ∧ Tolerance α R ε D T η B := by
  have hp : ∀ᶠ D in 𝓝[>] (0:ℝ), 0 < D := self_mem_nhdsWithin
  obtain ⟨D,hD,hDt⟩ := (hp.and (small_multiple T (by norm_num : (0:ℝ) < 1/128))).exists
  have ho : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧
      2 * unitSlope α * ε < D / 2 ∧ 2 * unitSlope α * ε < η ∧
      2 * loss α * ε < η ∧ 16 * B * D * loss α * ε < η := by
    refine hp.and ?_
    exact (small_multiple _ (half_pos hD)).and ((small_multiple _ hη).and
      ((small_multiple _ hη).and (small_multiple _ hη)))
  obtain ⟨ε,hε,hu,hf,hs,ht⟩ := ho.exists
  have he (a : ℝ) : ∀ᶠ R in (atTop : Filter ℝ), a * R^(-α) < D/2 := by
    have h : Tendsto (fun R : ℝ => a * R^(-α)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop ha).const_mul a
    exact h.eventually (gt_mem_nhds (half_pos hD))
  obtain ⟨R₁,hR⟩ := eventually_atTop.1 ((eventually_gt_atTop (8:ℝ)).and
    ((eventually_ge_atTop (24*r)).and
      ((he (4 * incrementConstant α)).and (he (farCoefficient α)))))
  refine ⟨R₁,ε,D,lt_trans (by norm_num) (hR R₁ le_rfl).1,hε,fun R h => ?_⟩
  obtain ⟨hr,hr',hi,hj⟩ := hR R h
  exact ⟨hr',⟨⟨hr,hD,hε,by linarith only [hDt], by linarith only [hu,hi],
    by linarith only [hu,hj]⟩,hf.le,hs.le,ht.le⟩⟩

end Gsqg.Plane.Exterior
