module

public import Gsqg.Plane.Core.Packets.Single

/-!
# Reading the exact planar output on a successive fixed set

Only equality on the storage cell enters the fixed set. Its support
gap gives equality on the full plane after restriction.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core.Box

open StripSpace StripSpace.Parameters StripMap Successive

variable {a : Parameters} (h : Box a)
include h

theorem packet_of_cell (x : a.enlarge.space) (n : ℕ) {q : Field}
    (hq : PlaneResult a n q) (he : ∀ z ∈ cell, profile x.val (n+1) z = q z) :
    packet a x n = q := by
  funext z
  by_cases hz : z ∈ cell
  · exact (h.packet_cell x n z hz).trans (he z hz)
  · rw [packet,indicator_of_notMem hz]
    refine Eq.symm (by_contra fun hne => hz (Packets.mem_cell ?_))
    exact (hq.norm z hne).trans ((h.radius n).trans (half_lt_self Real.pi_pos).le)

theorem packet_of_profileSet {n : ℕ} {A : Set a.enlarge.space} {q : A → Field}
    (hq : ∀ x, PlaneResult a n (q x)) (x : profileSet n q) :
    packet a x.val n = q (profileInclusion n q x) :=
  h.packet_of_cell x.val n (hq _) (profile_eq q x)

end Gsqg.Plane.Core.Box
