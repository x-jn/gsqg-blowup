module

public import Gsqg.Plane.Core.Basic
public import Gsqg.Plane.Core.Packets.Local

/-!
# The later planar packets

The index `n` of a free coordinate denotes the stored profile `n+1`.
Only its central copy is used in the physical datum.
-/

@[expose] public section
noncomputable section

open Set Filter Real
open scoped Topology ContDiff

namespace Gsqg.Plane.Core.Box

open StripSpace StripSpace.Parameters

variable {a : Parameters} (h : Box a) (x : a.enlarge.space) (n : ℕ)
include h

omit h in
theorem packet_cell (_h : Box a) (x : a.enlarge.space) (n : ℕ) (z : Point) (hz : z ∈ cell) :
    packet a x n z = profile x.val (n+1) z := by
  rw [packet,indicator_of_mem hz]

theorem packet_range (z : Point) : packet a x n z ∈ Icc (0 : ℝ) 1 := by
  by_cases hz : z ∈ cell
  · rw [h.packet_cell x n z hz]
    exact (a.enlarge.stripBounds x.property).range _ z
  · rw [packet,indicator_of_notMem hz]
    exact left_mem_Icc.mpr zero_le_one

theorem packet_support (z : Point) (hz : packet a x n z ≠ 0) :
    |z.1| ≤ Plateau.horizontal a.α (a.L n) ∧ |z.2| ≤ 5/4 * a.width n := by
  have hm : z ∈ cell := by
    by_contra he
    exact hz (by rw [packet,indicator_of_notMem he])
  rw [h.packet_cell x n z hm] at hz
  exact (a.enlarge.stripBounds x.property).support n z hm hz

theorem packet_norm (z : Point) (hz : packet a x n z ≠ 0) : ‖z‖ ≤ StripMap.radius a n := by
  obtain ⟨hX,hY⟩ := h.packet_support x n z hz
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le_max hX hY

theorem packet_size (z : Point) (hz : packet a x n z ≠ 0) : ‖z‖ ≤ π / 2 :=
  (h.packet_norm x n z hz).trans (h.radius n)

theorem packet_one (z : Point) (hX : |z.1| ≤ 1/2 * Plateau.horizontal a.α (a.L n))
    (hY : |z.2| ≤ 3/4 * a.width n) : packet a x n z = 1 := by
  have hr : ‖z‖ ≤ StripMap.radius a n := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    have hw : 0 < a.width n := exp_pos _
    exact max_le_max (hX.trans (by linarith [Plateau.horizontal_pos a.α (a.L n)]))
      (hY.trans (by linarith))
  have hm := Packets.mem_cell (hr.trans ((h.radius n).trans (half_lt_self pi_pos).le))
  rw [h.packet_cell x n z hm]
  exact (a.enlarge.stripBounds x.property).later n z hX hY

theorem packet_plateau : packet a x n =ᶠ[𝓝 0] fun _ => 1 :=
  FlatSum.rectangle_plateau
    (mul_pos (by norm_num) (Plateau.horizontal_pos a.α (a.L n)))
    (mul_pos (by norm_num) (show 0 < a.width n from exp_pos _)) (h.packet_one x n)

theorem packet_zero : packet a x n 0 = 1 := (h.packet_plateau x n).eq_of_nhds

theorem packet_even (z : Point) : packet a x n (-z) = packet a x n z :=
  Packets.even (fun y hy => h.packet_cell x n y hy) (h.packet_size x n)
    ((a.enlarge.stripBounds x.property).even _) z

theorem packet_smooth : ContDiff ℝ ∞ (packet a x n) :=
  Packets.smooth (fun y hy => h.packet_cell x n y hy) (h.packet_size x n)
    ((a.enlarge.stripBounds x.property).regular _).1

theorem packet_jets (k : ℕ) : Continuous fun p : a.enlarge.space × Point =>
    iteratedFDeriv ℝ k (packet a p.1 n) p.2 := by
  apply Packets.jets (G := fun y : a.enlarge.space => profile y.val (n+1))
    (fun y z hz => h.packet_cell y n z hz) (fun y => h.packet_size y n)
  simp only [a.enlarge.component_derivatives]
  exact ((continuous_apply k).comp
    ((a.enlarge.continuous_component (n+1)).comp continuous_fst)).eval continuous_snd

theorem packet_continuous :
    Continuous fun p : a.enlarge.space × Point => packet a p.1 n p.2 :=
  Packets.values (F := fun x => packet a x n) (h.packet_jets n 0)

/-- A packet of sufficiently small width misses each fixed nonzero point. -/
theorem packet_eventually_zero (z : Point) (hz : z ≠ 0) :
    ∀ᶠ i : ℕ in atTop, packet a x i z = 0 := by
  have hl := Plateau.scale_tendsto h.large h.step
  have hx := (Plateau.horizontal_tendsto h.αlt).comp hl
  have hy := Plateau.vertical_tendsto.comp hl
  have ht : Tendsto (StripMap.radius a) atTop (𝓝 0) := by
    unfold StripMap.radius width
    simpa only [max_self, Function.comp_apply] using hx.max hy
  filter_upwards [ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hz))] with i hi
  exact by_contra fun he => (h.packet_norm x i z he).not_gt hi

end Gsqg.Plane.Core.Box
