module

public import Gsqg.Plane.Tests
public import Gsqg.Plane.Insertion.Family

/-!
# The analytic prescription for a compact trial family

One bounded set contains all the corrected data as the small length
varies. This set is the sum of the given bounded set and a bounded set
of annular corrections.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Pointwise Topology

namespace Gsqg.Plane.Tests

variable {ι : Type} [Fintype ι] {φ : ι → E → ℝ}

theorem prescription (hφ : ∀ i, AnalyticAt ℝ (φ i) 0) :
    Insertion.Prescription (fun c δ q =>
      Compact q ∧ Scaled φ δ q ∧ tsupport (q : E → ℝ) ⊆ Metric.ball 0 c) := by
  intro R ε B hR hε hB W hW
  obtain ⟨S,_,hS,_,Z,hZ,ha⟩ := trials_bounded φ hφ hR hε hB
  refine ⟨S,hS,W + Z,hW.add hZ,?_⟩
  filter_upwards [ha] with δ hδ
  obtain ⟨A,hA⟩ := hδ
  refine ⟨A,?_⟩
  intro u hu he
  obtain ⟨hz,hc,hq,_,hp,hj⟩ := hA u he.1 he.2.1 he.2.2
  exact ⟨hc,hq,⟨u,hu,_,hz,(add_comm u (A u - u)).trans (sub_add_cancel (A u) u)⟩,hp,hj⟩

end Gsqg.Plane.Tests
