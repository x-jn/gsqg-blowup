module

public import Gsqg.Plane.Core.Packets.Tail

/-!
# Uniform controls for the finite planar sums

A finite sum agrees with the difference of the corresponding tails.
Its derivative estimates are inherited directly from the periodic
partial sums, uniformly in the trial and the truncation index.
-/

@[expose] public section
noncomputable section

open Set Filter Real
open scoped Topology ContDiff

namespace Gsqg.Plane.Core.Box

open StripSpace StripSpace.Parameters

variable {a : Parameters} (h : Box a) (x : a.enlarge.space) (j : ℕ)

theorem block_succ (_h : Box a) (x : a.enlarge.space) (j : ℕ) (z : Point) :
    block a x (j+1) z = block a x j z + a.amplitude x.val (j+1) * packet a x j z :=
  Finset.sum_range_succ _ _

include h

theorem rest_block (z : Point) : rest a x 0 z = block a x j z + rest a x j z := by
  induction j with
  | zero => simp [block]
  | succ j ih =>
    rw [ih,h.rest_split x j z,h.block_succ,add_assoc]

theorem block_eq : block a x j = rest a x 0 - rest a x j := by
  funext z
  rw [Pi.sub_apply, h.rest_block x j z,add_sub_cancel_right]

theorem block_smooth : ContDiff ℝ ∞ (block a x j) := by
  rw [h.block_eq]
  exact (h.rest_smooth x 0).sub (h.rest_smooth x j)

theorem block_even (z : Point) : block a x j (-z) = block a x j z := by
  rw [h.block_eq,Pi.sub_apply,Pi.sub_apply,h.rest_even,h.rest_even]

theorem block_range (z : Point) : block a x j z ∈ Icc (0 : ℝ) 1 := by
  rw [h.block_eq,Pi.sub_apply]
  exact ⟨sub_nonneg.mpr (h.rest_mono x z (Nat.zero_le j)),
    (sub_le_self _ (h.rest_range x j z).1).trans (h.rest_le_one x 0 z)⟩

theorem block_support (z : Point) (hz : block a x j z ≠ 0) : ‖z‖ ≤ π / 2 := by
  refine h.rest_support x 0 z ?_
  rw [h.rest_block x j z]
  exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (h.block_range x j z).1 hz.symm)
    (h.rest_range x j z).1).ne'

theorem block_jets (k : ℕ) : Continuous fun p : a.enlarge.space × Point =>
    iteratedFDeriv ℝ k (block a p.1 j) p.2 := by
  refine ((h.rest_jets 0 k).sub (h.rest_jets j k)).congr ?_
  intro p
  rw [h.block_eq,iteratedFDeriv_sub_apply ((h.rest_smooth p.1 0).of_le (by simp)).contDiffAt
    ((h.rest_smooth p.1 j).of_le (by simp)).contDiffAt]
  rfl

theorem block_continuous :
    Continuous fun p : a.enlarge.space × Point => block a p.1 j p.2 :=
  Packets.values (F := fun y => block a y j) (h.block_jets j 0)

theorem block_fderiv : Continuous fun p : a.enlarge.space × Point =>
    fderiv ℝ (block a p.1 j) p.2 := by
  refine ((continuousMultilinearCurryFin1 ℝ Point ℝ).continuous.comp (h.block_jets j 1)).congr ?_
  intro p
  apply ContinuousLinearMap.ext
  intro z
  rw [Function.comp_apply,continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply]
  rfl

omit h in
private def laterIndices (j : ℕ) : Finset ℕ :=
  (Finset.range j).map ⟨Nat.succ,Nat.succ_injective⟩

private theorem block_cell :
    EqOn (block a x j) (fun z => ∑ i ∈ laterIndices j, a.enlarge.term x i z) cell := by
  intro z hz
  dsimp only
  rw [block,laterIndices,Finset.sum_map]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [h.packet_cell x n z hz]
  rfl

theorem block_bound_all (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (y : a.enlarge.space) (i : ℕ) (z : Point),
      ‖iteratedFDeriv ℝ k (block a y i) z‖ ≤ B := by
  obtain ⟨B,hB⟩ := h.data.partialSums k
  refine ⟨max 0 B, le_max_left _ _, fun y i z => ?_⟩
  rcases lt_or_ge ‖z‖ π with hz|hz
  · rw [((Packets.near (h.block_cell y i) hz).iteratedFDeriv ℝ k).eq_of_nhds]
    exact (hB (laterIndices i) y z).trans (le_max_right _ _)
  · have he := Packets.far (h.block_support y i) ((half_lt_self pi_pos).trans_le hz)
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    cases k with
    | zero => rw [norm_iteratedFDeriv_zero,norm_zero]; exact le_max_left _ _
    | succ k =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply,norm_zero]
      exact le_max_left _ _

theorem block_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ (y : a.enlarge.space) (i : ℕ) (z : Point),
    ‖fderiv ℝ (block a y i) z‖ ≤ B := by
  simpa only [norm_iteratedFDeriv_one] using h.block_bound_all 1

end Gsqg.Plane.Core.Box
