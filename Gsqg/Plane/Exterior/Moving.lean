module

public import Gsqg.Plane.Exterior.Physical
public import Gsqg.Plane.Local.CenterSplit

/-!
# Three transported pieces relative to the material origin

All differences use the velocity of the same trajectory, including when
the core itself has a nonzero velocity at that point.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Exterior
open Local

variable {α T : ℝ} {f g j : Data} {θ : ScalarPath} {u : VectorPath}

theorem moving_dynamics (ha : 0 < α) (hu : α < 1)
    (h : Solves α (f + g + j) T θ u) :
    let p := physical ha hu h
    Dynamics α T f g j (p.relative 0) (p.move 0).forward (p.move 0).backward := by
  let p := physical ha hu h
  have hF : Core.Motion T (p.relative 0) (p.move 0).forward (p.move 0).backward :=
    moving_motion ha hu h 0
  have hd := p.relative_div (physical_div ha hu h) 0
  refine ⟨hF,fun t _ => (p.move 0).backward_preserving hd t,hd,?_,?_⟩
  · obtain ⟨M,hM⟩ := (p.move 0).lipschitz
    exact ⟨M,M.coe_nonneg,fun t ht x y => (hM t ht).norm_sub_le x y⟩
  · intro t ht
    have he : p.relative 0 t = inc α (carried (f+g+j) (p.move 0).backward t) :=
      relative_inc_pullback ha hu h ht
    rw [inc_carried_add ha hu hF ht,inc_carried_add ha hu hF ht,add_assoc] at he
    rw [exterior, inc_shifted ha hu hF ht, inc_shifted ha hu hF ht]
    exact he

end Gsqg.Plane.Exterior
