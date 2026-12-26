module

public import Gsqg.Plane.Exterior.Kinematics
public import Gsqg.Plane.Exterior.Reflection
public import Gsqg.Plane.Local.PhysicalFlow

/-!
# Splitting an actual solution

Each component is transported by the same physical flow. Subtracting
the scalar value on the plateau enters only in the increments.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Exterior

open Local

/-- The total exterior contribution in product coordinates. -/
def exterior (α : ℝ) (g j : Data) (Ψ : Velocity) : Velocity :=
  fun t => inc α (shifted g Ψ t) + inc α (shifted j Ψ t)

/-- Information supplied directly by a smooth solution. The Lipschitz
constant here can depend on the solution. It enters only in the number
of short intervals used for the bootstrap. -/
structure Dynamics (α T : ℝ) (f g j : Data) (v Φ Ψ : Velocity) : Prop where
  flow : Core.Motion T v Φ Ψ
  backward_mp : ∀ t ∈ Icc 0 T, MeasurePreserving (Ψ t)
  free : DivergenceFree T v
  lipschitz : ∃ M : ℝ, 0 ≤ M ∧
    ∀ t ∈ Icc 0 T, ∀ x y, ‖v t x - v t y‖ ≤ M * ‖x-y‖
  split : ∀ t ∈ Icc 0 T, v t = inc α (carried f Ψ t) + exterior α g j Ψ t

variable {α T t : ℝ} {f g j : Data} {θ : ScalarPath} {u : VectorPath}
  {v Φ Ψ : Velocity}

theorem central_sum (hf : Central f) (hg : Central g) (hj : Central j) :
    Central (f + g + j) := by
  intro x
  simp only [add_apply, hf x, hg x, hj x]

theorem physical_core_flow (ha : 0 < α) (hu : α < 1)
    (hf : Central f) (h : Solves α f T θ u) :
    Core.Flow T (pullVelocity u) (physical ha hu h).forward (physical ha hu h).backward := by
  have ho := physical_odd ha hu hf h
  have hd := physical_div ha hu h
  let p := physical ha hu h
  exact ⟨p.positive,p.smooth,p.forward_smooth,p.backward_smooth,ho,
    fun t _ => p.forward_odd ho t, p.forward_zero, fun t _ => p.left_inverse t,
    fun t _ => p.right_inverse t, fun t _ => p.forward_preserving hd t,
    p.forward_trajectory⟩

theorem carried_solution (ha : 0 < α) (hu : α < 1) (h : Solves α f T θ u)
    (ht : t ∈ Icc 0 T) : (θ t : E → ℝ) = carried f (physical ha hu h).backward t := by
  funext y
  simpa only [Function.comp_apply, pull, L.apply_symm_apply, carried] using
    congrFun (physical_pullback ha hu h ht) (L.symm y)

theorem carried_bound (g : Data) (Ψ : Velocity) (t : ℝ) (y : E) :
    ‖carried g Ψ t y‖ ≤ SchwartzMap.seminorm ℝ 0 0 g :=
  g.norm_le_seminorm ℝ _

theorem inc_shifted (ha : 0 < α) (hu : α < 1)
    (h : Core.Motion T v Φ Ψ) (ht : t ∈ Icc 0 T) (g : Data) :
    inc α (shifted g Ψ t) = inc α (carried g Ψ t) := by
  unfold shifted
  simpa only [sub_eq_add_neg] using inc_const_add ha hu
    (carried_smooth h ht g).continuous.measurable (carried_bound _ _ _) (-g 0)

theorem inc_carried_add (ha : 0 < α) (hu : α < 1)
    (h : Core.Motion T v Φ Ψ) (ht : t ∈ Icc 0 T) (a b : Data) :
    inc α (carried (a+b) Ψ t) = inc α (carried a Ψ t) + inc α (carried b Ψ t) :=
  inc_add ha hu (carried_smooth h ht a).continuous.measurable
    (carried_smooth h ht b).continuous.measurable (carried_bound a Ψ t)
    (carried_bound b Ψ t)

theorem physical_dynamics (ha : 0 < α) (hu : α < 1)
    (hf : Central f) (hg : Central g) (hj : Central j)
    (h : Solves α (f + g + j) T θ u) :
    Dynamics α T f g j (pullVelocity u) (physical ha hu h).forward
      (physical ha hu h).backward := by
  have hc := central_sum hf hg hj
  have hF := (physical_core_flow ha hu hc h).toMotion
  have hd := physical_div ha hu h
  let p := physical ha hu h
  refine ⟨hF,fun t _ => p.backward_preserving hd t,hd,?_,?_⟩
  · obtain ⟨M,hM⟩ := p.lipschitz
    exact ⟨M,M.coe_nonneg,fun t ht x y => (hM t ht).norm_sub_le x y⟩
  · intro t ht
    have he := inc_of_solution ha hu h ht (physical_zero ha hu hc h t ht)
    rw [carried_solution ha hu h ht, inc_carried_add ha hu hF ht,
      inc_carried_add ha hu hF ht, add_assoc] at he
    rw [exterior,inc_shifted ha hu hF ht,inc_shifted ha hu hF ht]
    exact he.symm

end Gsqg.Plane.Exterior
