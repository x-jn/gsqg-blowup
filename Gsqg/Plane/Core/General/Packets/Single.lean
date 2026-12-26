module

public import Gsqg.Plane.Core.General.Space

/-!
# Planar packet estimates in the material frame

The parameter space stores a compatible jet at every point of the plane.
Each profile has one rectangular plateau. Its support and the derivative
bounds are independent of the auxiliary offset and require no reflection.
-/

@[expose] public section
noncomputable section

open Set Filter Real Metric
open scoped Topology ContDiff

namespace Gsqg.Plane.Core.Plan.Ready

open StripSpace (Parameters)
open General (Space amplitude)

variable {p : Plan} {a : Parameters} (hr : p.Ready a)

theorem amplitude_pos (_hr : p.Ready a) (x : Space p a) (n : ℕ) :
    0 < amplitude x n := (exp_pos _).trans_le (x n).1.property.1

theorem amplitude_continuous (_hr : p.Ready a) (n : ℕ) :
    Continuous fun x : Space p a => amplitude x n :=
  (continuous_apply n).fst.subtypeVal

theorem packet_range (_hr : p.Ready a) (x : Space p a) (n : ℕ) (z : Point) :
    General.packet x n z ∈ Icc (0 : ℝ) 1 :=
  (x n).2.1.property.2.1 z

theorem packet_plateau (_hr : p.Ready a) (x : Space p a) (n : ℕ) (z : Point)
    (hX : |z.1| ≤ 1/2 * Plateau.horizontal a.α (a.L n))
    (hY : |z.2| ≤ 3/4 * a.width n) : General.packet x n z = 1 :=
  (x n).2.1.property.2.2.1 z hX hY

theorem packet_support (_hr : p.Ready a) (x : Space p a) (n : ℕ) (z : Point)
    (hz : General.packet x n z ≠ 0) :
    |z.1| ≤ Plateau.horizontal a.α (a.L n) ∧ |z.2| ≤ 5/4 * a.width n :=
  (x n).2.1.property.2.2.2 z hz

theorem packet_smooth (_hr : p.Ready a) (x : Space p a) (n : ℕ) :
    ContDiff ℝ ∞ (General.packet x n) :=
  StripSpace.smooth_value (x n).2.1.property.1

theorem packet_derivatives (_hr : p.Ready a) (x : Space p a) (n k : ℕ) :
    iteratedFDeriv ℝ k (General.packet x n) = (x n).2.1.val k :=
  StripSpace.value_derivatives (x n).2.1.property.1 k

variable (x : Space p a) (n : ℕ)
include hr

theorem packet_one (z : Point) (hX : |z.1| ≤ 1/2 * Plateau.horizontal a.α (a.L n))
    (hY : |z.2| ≤ 3/4 * a.width n) : General.packet x n z = 1 :=
  hr.packet_plateau x n z hX hY

theorem packet_germ : General.packet x n =ᶠ[𝓝 0] fun _ => 1 :=
  FlatSum.rectangle_plateau
    (mul_pos (by norm_num) (Plateau.horizontal_pos a.α (a.L n)))
    (mul_pos (by norm_num) (show 0 < a.width n from exp_pos _)) (hr.packet_plateau x n)

theorem packet_zero : General.packet x n 0 = 1 := (hr.packet_germ x n).eq_of_nhds

theorem packet_norm (z : Point) (hz : General.packet x n z ≠ 0) : ‖z‖ ≤ StripMap.radius a n := by
  obtain ⟨hx,hy⟩ := hr.packet_support x n z hz
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le_max hx hy

theorem packet_size (z : Point) (hz : General.packet x n z ≠ 0) : ‖z‖ ≤ π / 2 :=
  (hr.packet_norm x n z hz).trans (hr.box.radius n)

theorem packet_compact : HasCompactSupport (General.packet x n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (π/2))
    fun z hz => mem_closedBall_zero_iff.mpr (hr.packet_size x n z hz)

theorem packet_jets (k : ℕ) : Continuous fun y : Space p a × Point =>
    iteratedFDeriv ℝ k (General.packet y.1 n) y.2 := by
  simp only [hr.packet_derivatives]
  have h : Continuous fun y : Space p a => (y n).2.1.val :=
    (continuous_apply n).snd.fst.subtypeVal
  exact ((continuous_apply k).comp (h.comp continuous_fst)).eval continuous_snd

theorem packet_continuous :
    Continuous fun y : Space p a × Point => General.packet y.1 n y.2 :=
  Packets.values (F := fun y => General.packet y n) (hr.packet_jets n 0)

theorem packet_eventually_zero (z : Point) (hz : z ≠ 0) :
    ∀ᶠ i : ℕ in atTop, General.packet x i z = 0 := by
  have hl := Plateau.scale_tendsto hr.box.large hr.box.step
  have hx := (Plateau.horizontal_tendsto hr.box.αlt).comp hl
  have hy := Plateau.vertical_tendsto.comp hl
  have ht : Tendsto (StripMap.radius a) atTop (𝓝 0) := by
    unfold StripMap.radius StripSpace.Parameters.width
    simpa only [max_self, Function.comp_apply] using hx.max hy
  filter_upwards [ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hz))] with i hi
  exact by_contra fun he => (hr.packet_norm x i z he).not_gt hi

end Gsqg.Plane.Core.Plan.Ready
