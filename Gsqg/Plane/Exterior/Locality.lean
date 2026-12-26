module

public import Gsqg.Plane.Exterior.Moving
public import Gsqg.Plane.Exterior.Bootstrap
public import Gsqg.Plane.Local.Separated

/-!
# A gap in physical coordinates up to the first singular time

The centre is the trajectory from the initial origin. Both radii are
Euclidean. The same constants work on every shorter closed slab.
-/

@[expose] public section
noncomputable section

open Set Filter

namespace Gsqg.Plane.Exterior
open Local

variable {α R ε m l n k T S D t : ℝ} {f g j : Data} {v Φ Ψ : Velocity}
  {θ : ScalarPath} {u : VectorPath}

theorem Window.shorten (w : Window α R ε D T) (hS : S ≤ T) : Window α R ε D S :=
  ⟨w.large,w.positive,w.tolerance,(mul_le_mul_of_nonneg_left hS w.positive.le).trans
    w.small,w.growth,w.exterior⟩

theorem Inputs.core_disk (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Dynamics α T f g j v Φ Ψ) (ht : t ∈ Icc 0 T)
    (y : E) (hy : R/2 < ‖y‖) : carried f Ψ t y = 0 := by
  by_contra hn
  let z := Ψ t (L.symm y)
  have he : ‖z‖ ≤ R/8 := (norm_L_lower z).trans (a.support (L z) hn)
  have hT := h.flow.positive.le
  have hd := trajectory_displacement w.radius w.positive.le hT w.small
    (a.drift ha hu w h) (h.flow.trajectory z) ht (left_mem_Icc.mpr hT)
  have hz : Φ t z = L.symm y := h.flow.right t ht _
  rw [h.flow.initial, id_eq, hz, sub_zero, abs_of_nonneg ht.1] at hd
  have hp := mul_le_mul_of_nonneg_right (w.restrict ht)
    (add_nonneg w.radius.le (norm_nonneg z))
  have hl := norm_L_upper (L.symm y)
  rw [L.apply_symm_apply] at hl
  linarith only [hy,he,hd,hp,hl,w.radius,norm_sub_norm_le (L.symm y) z]

theorem Inputs.plateau_disk (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Dynamics α T f g j v Φ Ψ) (ht : t ∈ Icc 0 T)
    (y : E) (hy : ‖y‖ < R) : carried (g+j) Ψ t y = (g+j) 0 := by
  have he {b : Data} {m' l' : ℝ} (hb : Size R m' l' b) : carried b Ψ t y = b 0 := by
    by_contra hn
    have hs : shifted b Ψ t y ≠ 0 := sub_ne_zero.mpr hn
    have hx := hb.separated h.flow w.radius w.positive.le ht w.small (a.drift ha hu w h) hs
    exact (not_le.mpr hy) (hx.trans (norm_L_symm y))
  exact congrArg₂ (· + ·) (he a.first) (he a.second)

theorem moving_carried (p : SmoothField S v) (f : Data) (t : ℝ) (x : E) :
    carried f (p.move 0).backward t (x - p.forwardE t 0) = f (p.backwardE t x) := by
  simp only [carried, SmoothField.move_backward, SmoothField.forwardE, SmoothField.backwardE,
    SmoothField.center, map_sub, map_zero, L.symm_apply_apply, sub_add_cancel, sub_zero]

theorem moving_pair_slope (p : SmoothField S v)
    (hl : PairSlope g j (p.move 0).backward t (4*l) (4*k)) (x y : E) :
    ‖(g+j) (p.backwardE t x) - (g+j) (p.backwardE t y)‖ ≤ (4*l+4*k)*‖x-y‖ := by
  have he {b : Data} {l' : ℝ} (hb : Slope b (p.move 0).backward t l') :
      ‖b (p.backwardE t x) - b (p.backwardE t y)‖ ≤ l' * ‖x-y‖ := by
    have hs := hb (x-p.forwardE t 0) (y-p.forwardE t 0)
    simpa only [shifted, moving_carried, sub_sub_sub_cancel_right] using hs
  simp only [add_apply, add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (he hl.1) (he hl.2))

theorem Inputs.separated (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (hS : S ≤ T) (h : Solves α (f+g+j) S θ u) :
    Separated S f (g+j) (R/2) (R/2) (4*l+4*k) 0 u := by
  intro p t ht x
  have hd : Dynamics α S f g j (p.relative 0) (p.move 0).forward (p.move 0).backward :=
    moving_dynamics ha hu h
  have hw := w.shorten hS
  refine ⟨?_,?_,?_⟩
  · intro hx
    rw [← moving_carried]
    exact a.core_disk ha hu hw hd ht _ hx
  · intro hx
    rw [← moving_carried]
    exact a.plateau_disk ha hu hw hd ht _ (by linarith only [hx])
  · have hl := a.first.lpos
    have hk := a.second.lpos
    refine norm_fderiv_le_of_lip' ℝ (by positivity) (Eventually.of_forall fun y => ?_)
    exact moving_pair_slope p (a.slopes ha hu hw hd t ht) y x

end Gsqg.Plane.Exterior
