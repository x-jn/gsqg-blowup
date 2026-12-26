module

public import Gsqg.Plane.Core.General.Packets.Tail

/-!
# Uniform controls for the finite planar sums

The same majorants that permit termwise differentiation of the tail
control the finite prefixes uniformly in the trial and the truncation index.
-/

@[expose] public section
noncomputable section

open Set Filter Real Metric
open scoped Topology ContDiff

namespace Gsqg.Plane.Core.Plan.Ready

open StripSpace (Parameters)
open General (Space amplitude)

variable {p : Plan} {a : Parameters} (h : p.Ready a) (x : Space p a) (j : ℕ)

theorem block_succ (_h : p.Ready a) (x : Space p a) (j : ℕ) (z : Point) :
    General.block x (j+1) z = General.block x j z + amplitude x j * General.packet x j z :=
  Finset.sum_range_succ _ _

include h

theorem rest_block (z : Point) : General.rest x 0 z = General.block x j z + General.rest x j z := by
  induction j with
  | zero => simp [General.block]
  | succ j ih =>
    rw [ih,h.rest_split x j z,h.block_succ,add_assoc]

theorem block_eq : General.block x j = General.rest x 0 - General.rest x j := by
  funext z
  rw [Pi.sub_apply, h.rest_block x j z,add_sub_cancel_right]

theorem block_smooth : ContDiff ℝ ∞ (General.block x j) := by
  rw [h.block_eq]
  exact (h.rest_smooth x 0).sub (h.rest_smooth x j)

theorem block_range (z : Point) : General.block x j z ∈ Icc (0 : ℝ) 1 := by
  rw [h.block_eq,Pi.sub_apply]
  exact ⟨sub_nonneg.mpr (h.rest_mono x z (Nat.zero_le j)),
    (sub_le_self _ (h.rest_range x j z).1).trans (h.rest_le_one x 0 z)⟩

theorem block_support (z : Point) (hz : General.block x j z ≠ 0) : ‖z‖ ≤ π / 2 := by
  refine h.rest_support x 0 z ?_
  rw [h.rest_block x j z]
  exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (h.block_range x j z).1 hz.symm)
    (h.rest_range x j z).1).ne'

theorem block_jets (k : ℕ) : Continuous fun y : Space p a × Point =>
    iteratedFDeriv ℝ k (General.block y.1 j) y.2 := by
  refine ((h.rest_jets 0 k).sub (h.rest_jets j k)).congr ?_
  intro y
  rw [h.block_eq,iteratedFDeriv_sub_apply ((h.rest_smooth y.1 0).of_le (by simp)).contDiffAt
    ((h.rest_smooth y.1 j).of_le (by simp)).contDiffAt]
  rfl

theorem block_continuous :
    Continuous fun y : Space p a × Point => General.block y.1 j y.2 :=
  Packets.values (F := fun y => General.block y j) (h.block_jets j 0)

theorem block_fderiv : Continuous fun y : Space p a × Point =>
    fderiv ℝ (General.block y.1 j) y.2 := by
  refine ((continuousMultilinearCurryFin1 ℝ Point ℝ).continuous.comp (h.block_jets j 1)).congr ?_
  intro y
  apply ContinuousLinearMap.ext
  intro z
  rw [Function.comp_apply,continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply]
  rfl

theorem block_compact : HasCompactSupport (General.block x j) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (π/2))
    fun z hz => mem_closedBall_zero_iff.mpr (h.block_support x j z hz)

theorem block_bound_all (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (y : Space p a) (i : ℕ) (z : Point),
      ‖iteratedFDeriv ℝ k (General.block y i) z‖ ≤ B := by
  obtain ⟨v,hv,hb⟩ := h.packet_majorants
  refine ⟨max 0 (∑' i, v k i),le_max_left _ _,fun y i z => ?_⟩
  exact (FlatSum.partial_bound (f := fun y : Space p a => General.weighted y)
    h.weighted_smooth hv hb k (Finset.range i) y z).trans
    (le_max_right _ _)

theorem block_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ (y : Space p a) (i : ℕ) (z : Point),
    ‖fderiv ℝ (General.block y i) z‖ ≤ B := by
  simpa only [norm_iteratedFDeriv_one] using h.block_bound_all 1

end Gsqg.Plane.Core.Plan.Ready
