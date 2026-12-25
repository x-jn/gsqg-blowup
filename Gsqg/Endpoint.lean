module

public import Gsqg.Weighted

@[expose] public section

/-! One-sided limits for the explicit representative in §2.1.
Changing a representative on a null set need not preserve a pointwise
limit. The separate no-trace statement is invariant under such changes. -/

open Filter Set MeasureTheory
open scoped Topology
namespace Gsqg.Weighted

variable (F : Front)

theorem endpoint_limit {x : ℝ} (hx : F.φ x = 0) :
    Tendsto (fun y => 1 / F.φ y) (𝓝[Ioo (1 - F.ε) (1 + F.ε)] x) atTop := by
  have hp : Tendsto F.φ (𝓝[Ioo (1 - F.ε) (1 + F.ε)] x) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← hx]
      exact F.smooth.continuous.continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact F.pos y hy
  simpa only [one_div, Pi.inv_def] using hp.inv_tendsto_nhdsGT_zero

/-- The canonical quotient of the admissible energy pair blows up at
both endpoints as approached through the positive front. -/
theorem endpoint_limits :
    Tendsto (fun y => 1 / F.φ y) (𝓝[>] (1 - F.ε)) atTop ∧
    Tendsto (fun y => 1 / F.φ y) (𝓝[<] (1 + F.ε)) atTop := by
  constructor
  · have h := endpoint_limit F (endpoint_left F)
    rwa [nhdsWithin_Ioo_eq_nhdsGT (left_lt_right F)] at h
  · have h := endpoint_limit F (endpoint_right F)
    rwa [nhdsWithin_Ioo_eq_nhdsLT (left_lt_right F)] at h

end Gsqg.Weighted
