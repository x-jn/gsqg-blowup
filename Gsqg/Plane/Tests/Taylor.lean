module

public import Gsqg.Plane.Statement
public import Mathlib.Analysis.Analytic.Basic

/-!
# Rescaled analytic tests at the insertion point

The diagonal homogeneous terms of a real power series are intrinsic to
the germ. Their full multilinear representatives may be nonsymmetric.
The remainder estimate is uniform on a fixed ball in rescaled coordinates.
-/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace Gsqg.Plane.Tests

variable {f : E → ℝ} {p : FormalMultilinearSeries ℝ E ℝ}

/-- Vanishing of all diagonal homogeneous terms implies local vanishing. -/
theorem vanishing_germ (hf : HasFPowerSeriesAt f p 0)
    (hz : ∀ k, ∀ x, p k (fun _ => x) = 0) :
    ∀ᶠ x in 𝓝 (0 : E), f x = 0 := by
  filter_upwards [hf.eventually_hasSum_sub] with x hx
  refine hx.unique ?_
  simp_rw [hz]
  exact hasSum_zero

private theorem partial_rescaled {n : ℕ}
    (hz : ∀ k, k < n → ∀ x, p k (fun _ => x) = 0) (t : ℝ) (x : E) :
    p.partialSum (n + 1) (t • x) = t ^ n * p n (fun _ => x) := by
  rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun k hk => hz k (Finset.mem_range.mp hk) (t • x)), zero_add]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    using (p n).map_smul_univ (fun _ => t) (fun _ => x)

/-- A single linear error estimate for all points of the closed ball,
including the case of a nonvanishing constant term. -/
theorem rescaled_error (hf : HasFPowerSeriesAt f p 0) {n : ℕ}
    (hz : ∀ k, k < n → ∀ x, p k (fun _ => x) = 0) {R : ℝ} (hR : 0 < R) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ closedBall (0 : E) R,
      dist (p n (fun _ => x)) ((t ^ n)⁻¹ * f (t • x)) ≤ t * B := by
  obtain ⟨C, hC, hb⟩ := Asymptotics.isBigO_iff'.mp (hf.isBigO_sub_partialSum_pow (n+1))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp hb
  refine ⟨C * R ^ (n+1), by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr hR)] with t ht
  intro x hx
  have ht0 : 0 < t := ht.1
  have hxR : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hx
  have htx : ‖t • x‖ ≤ t * R := by
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    exact mul_le_mul_of_nonneg_left hxR ht0.le
  have htr : ‖t • x‖ < r := htx.trans_lt ((lt_div_iff₀ hR).mp ht.2)
  have hb' := h (t • x) (mem_ball_zero_iff.mpr htr)
  rw [zero_add, partial_rescaled hz, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hb'
  have he : (t ^ n)⁻¹ * f (t • x) - p n (fun _ => x) =
      (t ^ n)⁻¹ * (f (t • x) - t ^ n * p n (fun _ => x)) := by
    rw [mul_sub, inv_mul_cancel_left₀ (pow_ne_zero n ht0.ne')]
  rw [dist_comm, dist_eq_norm, he, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ht0.le n)),
    inv_mul_le_iff₀ (pow_pos ht0 n)]
  refine hb'.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) htx (n+1)) hC.le).trans_eq ?_)
  rw [mul_pow, pow_succ t]
  ring

/-- Dividing by the candidate order of vanishing gives the corresponding
homogeneous term uniformly on every fixed closed ball. -/
theorem rescaled_tendsto (hf : HasFPowerSeriesAt f p 0) {n : ℕ}
    (hz : ∀ k, k < n → ∀ x, p k (fun _ => x) = 0) {R : ℝ} (hR : 0 < R) :
    TendstoUniformlyOn (fun (t : ℝ) (x : E) => (t ^ n)⁻¹ * f (t • x))
      (fun x => p n (fun _ => x)) (𝓝[>] (0 : ℝ)) (closedBall 0 R) := by
  obtain ⟨B, hB, he⟩ := rescaled_error hf hz hR
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [he, Ioo_mem_nhdsGT (div_pos hε hB)] with t ht ht'
  exact fun x hx => (ht x hx).trans_lt ((lt_div_iff₀ hB).mp ht'.2)

end Gsqg.Plane.Tests
