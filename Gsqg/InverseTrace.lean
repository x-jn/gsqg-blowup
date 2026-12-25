module

public import Gsqg.Reflection

@[expose] public section

/-!
# Inverse trajectories on a closed solution interval

The inverse appearing in `ou:local` and the last contradiction in `ou:main`
is the same for every scalar transported by the active velocity. Its
spatial Lipschitz constant can depend on this closed solution and its
horizon, but is uniform in the observation time and the initial profile
of the passive scalar.
-/

noncomputable section
namespace Gsqg.InverseTrace

open Gsqg.Transport Set
open scoped ContDiff NNReal

variable {α S : ℝ} {f : Field} {θ : Path} {u : Velocity}

/-- Initial point on the lifted trajectory terminating at `x` at time `a`. -/
def back (h : Solves α f S θ u) (a : Icc 0 S) : Point → Point :=
  fun x => tracePath h a x 0

theorem back_eq_inverse (h : Solves α f S θ u) (a : Icc 0 S) :
    back h a = (flow h ⟨0,left_mem_Icc.mpr h.positive.le⟩ a).symm := rfl

/-- A constant spatial Lipschitz envelope for the velocity yields one
explicit bound for all backward maps on this cylinder, including at time zero. -/
theorem distance (h : Solves α f S θ u) {L : ℝ≥0}
    (hL : ∀ r ∈ Icc 0 S, LipschitzWith L (u r)) (a : Icc 0 S) (x y : Point) :
    ‖back h a x - back h a y‖ ≤ Real.sqrt (2 * Real.exp (4 * (S * L))) * ‖x-y‖ := by
  have sub : Icc 0 a.val ⊆ Icc 0 S := Icc_subset_Icc_right a.property.2
  have hx (z : Point) : Trajectory a.val u (tracePath h a z) :=
    fun r hr => (trace_solves h a z r (sub hr)).mono sub
  have hdist := inverse_distance a.property.1 (hx x) (hx y)
    (continuousOn_const (c := (L : ℝ))) (fun _ _ => L.coe_nonneg)
    (fun r hr => lipschitzWith_iff_norm_sub_le.mp (hL r (sub hr)))
  rw [trace_start, trace_start, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (Real.exp_monotone (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right a.property.2 L.coe_nonneg) (by norm_num))) (by norm_num)))
    (norm_nonneg _))

theorem uniform (h : Solves α f S θ u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a x y, ‖back h a x - back h a y‖ ≤ K * ‖x-y‖ := by
  obtain ⟨L,hL⟩ := uniform_lipschitz h
  exact ⟨_, Real.sqrt_nonneg _, distance h hL⟩

theorem lipschitz (h : Solves α f S θ u) :
    ∃ K : ℝ≥0, ∀ a, LipschitzWith K (back h a) := by
  obtain ⟨K,hK,hb⟩ := uniform h
  exact ⟨⟨K,hK⟩, fun a => lipschitzWith_iff_norm_sub_le.mpr (hb a)⟩

theorem equivariant (h : Solves α f S θ u) (a : Icc 0 S) (x : Point) (k : Mode) :
    back h a (x + lattice k) = back h a x + lattice k :=
  flow_lattice h a ⟨0,left_mem_Icc.mpr h.positive.le⟩ x k

/-- Consistency across the seams of the fundamental square. -/
theorem project_eq (h : Solves α f S θ u) (a : Icc 0 S) {x y : Point}
    (hxy : Quotient.project x = Quotient.project y) :
    Quotient.project (back h a x) = Quotient.project (back h a y) := by
  obtain ⟨k,hk⟩ := (Quotient.project_eq_iff x y).mp hxy
  rw [sub_eq_iff_eq_add'.mp hk.symm, equivariant, map_add, Quotient.project_lattice, add_zero]

theorem zero (hα : α ≤ 1) (h : Solves α f S θ u) (hf : ∀ x, f (-x) = f x)
    (a : Icc 0 S) : back h a 0 = 0 :=
  Reflection.origin_fixed hα h hf a ⟨0,left_mem_Icc.mpr h.positive.le⟩

theorem norm_bound (hα : α ≤ 1) (h : Solves α f S θ u) (hf : ∀ x, f (-x) = f x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a x, ‖back h a x‖ ≤ K * ‖x‖ := by
  obtain ⟨K,hK,hb⟩ := uniform h
  refine ⟨K,hK,fun a x => ?_⟩
  simpa only [zero hα h hf, sub_zero] using hb a x 0

/-- The initial trace reconstructs any passive solution with this velocity. -/
theorem passive (h : Solves α f S θ u) (a : Icc 0 S)
    {q : Path} (hs : ContDiffOn ℝ ∞ (Function.uncurry q) (Icc 0 S ×ˢ (univ : Set Point)))
    (hp : ∀ r ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun z => q z x)
      (-(fderiv ℝ (q r) x (u r x))) (Icc 0 S) r) :
    q a = q 0 ∘ back h a :=
  passive_pullback h ⟨0,left_mem_Icc.mpr h.positive.le⟩ a hs hp

theorem active (h : Solves α f S θ u) (a : Icc 0 S) :
    θ a = f ∘ back h a := by
  rw [passive h a h.smooth h.transport, h.initial]

/-- All finite weighted sums are pulled back by one map, independently
of the number of strips. -/
theorem finite_sum (h : Solves α f S θ u) (a : Icc 0 S) {q : ℕ → Path}
    (hs : ∀ j, ContDiffOn ℝ ∞ (Function.uncurry (q j)) (Icc 0 S ×ˢ (univ : Set Point)))
    (hp : ∀ j, ∀ r ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun z => q j z x)
      (-(fderiv ℝ (q j r) x (u r x))) (Icc 0 S) r)
    (w : ℕ → ℝ) (J : Finset ℕ) (x : Point) :
    ∑ j ∈ J, w j * q j a x = ∑ j ∈ J, w j * q j 0 (back h a x) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [passive h a (hs j) (hp j)]
  rfl

end Gsqg.InverseTrace
