module

public import Gsqg.Plane.Local.Variation
public import Gsqg.Plane.Local.FlowContinuity
public import Gsqg.Plane.Exterior.Coordinates

/-!
# Translation by one material centre

A single material point is subtracted from every trajectory. This fixes the
origin in relative coordinates for arbitrary data. All time variables used
in the flow maps are clamped to the closed slab. Smoothness and transport
are asserted only on that slab.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Local

variable {S t α : ℝ} {v : Velocity} {X : Type*} [TopologicalSpace X]

namespace SmoothField

/-- The reference point with initial value `a`. -/
def center (h : SmoothField S v) (a : Point) (r : ℝ) : Point := h.forward r a

/-- Velocity relative to this point. -/
def relative (h : SmoothField S v) (a : Point) : Velocity :=
  fun r z => v r (z + h.center a r) - v r (h.center a r)

theorem center_zero (h : SmoothField S v) (a : Point) : h.center a 0 = a := by
  rw [center,h.forward_zero]; rfl

theorem center_trajectory (h : SmoothField S v) (a : Point) :
    Transport.Trajectory S v (h.center a) :=
  h.forward_trajectory a

theorem center_smooth (h : SmoothField S v) (a : Point) :
    ContDiffOn ℝ ∞ (h.center a) (Icc 0 S) :=
  h.forward_smooth.comp (contDiffOn_id.prodMk (contDiffOn_const (c := a)))
    (fun _ ht => ⟨ht,trivial⟩)

@[simp] theorem relative_zero (h : SmoothField S v) (a : Point) (t : ℝ) :
    h.relative a t 0 = 0 := by
  rw [relative,zero_add,sub_self]

theorem relative_deriv (h : SmoothField S v) (a : Point) (t : ℝ) (x : Point) :
    fderiv ℝ (h.relative a t) x = fderiv ℝ (v t) (x + h.center a t) := by
  unfold relative
  rw [fderiv_sub_const, fderiv_comp_add_right]

private theorem lift_smooth (h : SmoothField S v) (a : Point) :
    ContDiffOn ℝ ∞ (fun p : Z => (p.1,p.2 + h.center a p.1)) (Slab S) :=
  contDiffOn_fst.prodMk (contDiffOn_snd.add ((h.center_smooth a).comp
    contDiffOn_fst (fun _ hp => hp.1)))

theorem relative_smooth (h : SmoothField S v) (a : Point) :
    ContDiffOn ℝ ∞ (h.relative a).uncurry (Slab S) := by
  have hc : ContDiffOn ℝ ∞ (fun p : Z => (p.1,h.center a p.1)) (Slab S) :=
    contDiffOn_fst.prodMk ((h.center_smooth a).comp contDiffOn_fst (fun _ hp => hp.1))
  exact (h.smooth.comp (h.lift_smooth a) (fun _ hp => ⟨hp.1,trivial⟩)).sub
    (h.smooth.comp hc (fun _ hp => ⟨hp.1,trivial⟩))

/-- The translated field has all the hypotheses needed by the global
bounded-flow construction. -/
theorem move (h : SmoothField S v) (a : Point) : SmoothField S (h.relative a) := by
  obtain ⟨M,hM⟩ := h.bounded
  refine ⟨h.positive,h.relative_smooth a,M+M,?_⟩
  intro r hr x
  constructor
  · exact (norm_sub_le _ _).trans (add_le_add (hM r hr _).1 (hM r hr _).1)
  · rw [h.relative_deriv]
    exact (hM r hr _).2.trans (le_add_of_nonneg_right
      ((norm_nonneg _).trans (hM r hr x).1))

theorem relative_div (h : SmoothField S v) (hd : DivergenceFree S v) (a : Point) :
    DivergenceFree S (h.relative a) := by
  intro r hr z
  rw [h.relative_deriv]
  exact hd r hr _

theorem forward_proj (h : SmoothField S v) (t : ℝ) :
    h.forward (projIcc 0 S h.positive.le t) = h.forward t :=
  h.forward_eq (projIcc 0 S h.positive.le t).property

/-- Moving one reference point translates every characteristic by the
same amount at each time. -/
theorem move_forward (h : SmoothField S v) (a : Point) (t : ℝ) (z : Point) :
    (h.move a).forward t z = h.forward t (z+a) - h.center a t := by
  have hp : Transport.Trajectory S (h.relative a)
      (fun r => h.forward r (z+a) - h.center a r) := by
    intro r hr
    rw [relative,sub_add_cancel]
    exact (h.forward_trajectory (z+a) r hr).sub (h.center_trajectory a r hr)
  have he := (h.move a).trajectory_unique (left_mem_Icc.mpr h.positive.le)
    ((h.move a).forward_trajectory z) hp
    (by rw [h.forward_zero, h.center_zero, (h.move a).forward_zero, id_eq, id_eq,
      add_sub_cancel_right])
    (projIcc 0 S h.positive.le t).property
  simpa only [center, SmoothField.forward_proj] using he

theorem move_backward (h : SmoothField S v) (a : Point) (t : ℝ) (z : Point) :
    (h.move a).backward t z = h.backward t (z+h.center a t) - a := by
  have he : (h.move a).forward t (h.backward t (z+h.center a t) - a) = z := by
    rw [h.move_forward,sub_add_cancel,h.right_inverse t,add_sub_cancel_right]
  exact (congrArg ((h.move a).backward t) he.symm).trans ((h.move a).left_inverse t _)

@[simp] theorem move_forward_zero (h : SmoothField S v) (a : Point) (t : ℝ) :
    (h.move a).forward t 0 = 0 := by
  rw [h.move_forward, zero_add, center, sub_self]

@[simp] theorem move_backward_zero (h : SmoothField S v) (a : Point) (t : ℝ) :
    (h.move a).backward t 0 = 0 := by
  rw [h.move_backward,zero_add,center,h.left_inverse t,sub_self]

theorem move_forward_deriv (h : SmoothField S v) (a : Point) (t : ℝ) (z : Point) :
    fderiv ℝ ((h.move a).forward t) z = fderiv ℝ (h.forward t) (z+a) := by
  rw [funext (h.move_forward a t), fderiv_sub_const, fderiv_comp_add_right]

theorem move_backward_deriv (h : SmoothField S v) (a : Point) (t : ℝ) (z : Point) :
    fderiv ℝ ((h.move a).backward t) z =
      fderiv ℝ (h.backward t) (z+h.center a t) := by
  rw [funext (h.move_backward a t), fderiv_sub_const, fderiv_comp_add_right]

/-- Both flow maps preserve planar area after recentering, with no
assumption on parity. -/
theorem move_preserving (h : SmoothField S v) (hd : DivergenceFree S v)
    (a : Point) (t : ℝ) :
    MeasurePreserving ((h.move a).forward t) ∧ MeasurePreserving ((h.move a).backward t) :=
  ⟨(h.move a).forward_preserving (h.relative_div hd a) t,
   (h.move a).backward_preserving (h.relative_div hd a) t⟩

theorem move_jacobian (h : SmoothField S v) (hd : DivergenceFree S v)
    (a : Point) (t : ℝ) (z : Point) :
    (fderiv ℝ ((h.move a).forward t) z).det = 1 ∧
      (fderiv ℝ ((h.move a).backward t) z).det = 1 :=
  ⟨(h.move a).forward_det (h.relative_div hd a) t z,
   (h.move a).flow_det (h.relative_div hd a) (projIcc 0 S h.positive.le t) (h.move a).start z⟩

/-- The deformation of the recentered flow at the origin follows the
velocity gradient at the actual material point. -/
theorem move_variation (h : SmoothField S v) (a : Point) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => fderiv ℝ ((h.move a).forward r) 0)
      ((fderiv ℝ (v t) (h.center a t)).comp (fderiv ℝ ((h.move a).forward t) 0))
      (Icc 0 S) t := by
  have he := (h.move a).forward_rate ht 0
  rw [h.move_forward_zero,h.relative_deriv,zero_add] at he
  exact he

/-- A passive scalar follows the translated inverse characteristics. -/
theorem move_pullback (h : SmoothField S v) {f : Field} {b : Path}
    (hp : Passive S f b v) (a : Point) (ht : t ∈ Icc 0 S) :
    (fun z => b t (z + h.center a t)) = (fun y => f (y+a)) ∘ (h.move a).backward t := by
  funext z
  rw [h.pullback hp ht,Function.comp_apply,Function.comp_apply,h.move_backward,sub_add_cancel]

theorem move_passive (h : SmoothField S v) {f : Field} {b : Path}
    (hp : Passive S f b v) (a : Point) :
    Passive S (fun y => f (y+a)) (fun r z => b r (z+h.center a r)) (h.relative a) := by
  let B : Path := fun r z => b r (z+h.center a r)
  have hb : ContDiffOn ℝ ∞ B.uncurry (Slab S) :=
    hp.smooth.comp (h.lift_smooth a) (fun _ hr => ⟨hr.1,trivial⟩)
  have hi : B 0 = (fun y => f (y+a)) := by
    funext z
    dsimp only [B]
    rw [h.center_zero,hp.initial]
  refine ⟨h.positive,hi,hb,h.relative_smooth a,?_⟩
  intro r hr z
  obtain ⟨Y,hY,rfl⟩ := (h.move a).exists_trajectory hr z
  apply transport_of_constant h.positive hb hr hY
  intro s hs
  have he : B s = (fun y => f (y+a)) ∘ (h.move a).backward s := h.move_pullback hp a hs
  rw [he,hi,Function.comp_apply,(h.move a).backward_trace hY hs]

end SmoothField

section Physical

open MomentCorrection Spatial.Translation

variable {f : Data} {θ : ScalarPath} {u : VectorPath}

/-- The translated total scalar is the pullback of the translated datum
by the inverse flow in moving coordinates. -/
theorem moved_data (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (a : Point) (ht : t ∈ Icc 0 S) :
    let p := physical ha hb h
    (shift (-(L (p.center a t))) (θ t) : E → ℝ) =
      fun y => f (L ((p.move a).backward t (L.symm y) + a)) := by
  funext y
  have he := congrFun ((physical ha hb h).move_pullback (ofSolves h) a ht) (L.symm y)
  simpa only [shift_apply, sub_neg_eq_add, Function.comp_apply, pull, map_add,
    L.apply_symm_apply] using he

/-- The relative velocity is the increment of the kernel of the moved
scalar. This identity holds without any vanishing assumption on the
original velocity at the origin. -/
theorem relative_inc (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (a : Point) (ht : t ∈ Icc 0 S) :
    let p := physical ha hb h
    p.relative a t = Exterior.inc α (shift (-(L (p.center a t))) (θ t)) := by
  let p := physical ha hb h
  have he : pull (shift (-(L (p.center a t))) (θ t)) =
      (fun z => pull (θ t) (z+p.center a t)) := by
    funext z
    simp only [pull,shift_apply,sub_neg_eq_add,map_add]
  funext z
  change pullVelocity u t (z+p.center a t) - pullVelocity u t (p.center a t) =
    Exterior.inc α (shift (-(L (p.center a t))) (θ t)) z
  rw [Exterior.inc_data ha hb, he, K_translate, K_translate, zero_add, pullVelocity_eq h ht]

theorem relative_inc_pullback (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) :
    let p := physical ha hb h
    p.relative 0 t = Exterior.inc α (fun y => f (L ((p.move 0).backward t (L.symm y)))) := by
  dsimp only
  have he := moved_data ha hb h 0 ht
  simp only [add_zero] at he
  rw [relative_inc ha hb h 0 ht,he]

end Physical

section Families
variable {f : X → Data} {θ : X → ScalarPath} {u : X → VectorPath}

/-- The initial point of the material centre may also depend on the
parameter of the trial family. -/
theorem continuous_center (ha : 0 < α) (hb : α < 1)
    (hf : Continuous f) (h : ∀ a, Solves α (f a) S (θ a) (u a))
    {a : X → Point} (hc : Continuous a) :
    Continuous (fun p : X × Icc (0 : ℝ) S => (physical ha hb (h p.1)).center (a p.1) p.2) :=
  (continuous_forward ha hb hf h).comp
    (continuous_fst.prodMk (continuous_snd.prodMk (hc.comp continuous_fst)))

theorem continuous_pullVelocity (ha : 0 < α) (hb : α < 1)
    (hf : Continuous f) (h : ∀ a, Solves α (f a) S (θ a) (u a)) :
    Continuous (fun p : X × Icc (0 : ℝ) S × Point => pullVelocity (u p.1) p.2.1 p.2.2) :=
  L.symm.continuous.comp ((continuous_values ha hb hf h).snd.comp
    ((continuous_fst.prodMk continuous_snd.fst).prodMk (L.continuous.comp continuous_snd.snd)))

/-- The three maps are jointly continuous in parameter, time and position. -/
theorem continuous_moving (ha : 0 < α) (hb : α < 1)
    (hf : Continuous f) (h : ∀ x, Solves α (f x) S (θ x) (u x))
    {a : X → Point} (hc : Continuous a) :
    Continuous (fun p : X × Icc (0 : ℝ) S × Point =>
      let w := physical ha hb (h p.1)
      (w.relative (a p.1) p.2.1 p.2.2, (w.move (a p.1)).forward p.2.1 p.2.2,
        (w.move (a p.1)).backward p.2.1 p.2.2)) := by
  let Y := X × Icc (0 : ℝ) S × Point
  have ht : Continuous (fun p : Y => p.2.1) := continuous_snd.fst
  have hx : Continuous (fun p : Y => p.2.2) := continuous_snd.snd
  have hx₀ : Continuous (fun p : Y => a p.1) := hc.comp continuous_fst
  have hc' := (continuous_center ha hb hf h hc).comp (continuous_fst.prodMk ht)
  have hv := continuous_pullVelocity ha hb hf h
  have htr := continuous_fst.prodMk (ht.prodMk (hx.add hc'))
  simp only [SmoothField.move_forward, SmoothField.move_backward, SmoothField.relative]
  exact ((hv.comp htr).sub (hv.comp (continuous_fst.prodMk (ht.prodMk hc')))).prodMk
    ((((continuous_forward ha hb hf h).comp
      (continuous_fst.prodMk (ht.prodMk (hx.add hx₀)))).sub hc').prodMk
      (((continuous_backward ha hb hf h).comp htr).sub hx₀))

end Families

end Gsqg.Plane.Local
