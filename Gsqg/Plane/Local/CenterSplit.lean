module

public import Gsqg.Plane.Local.MovingCenter
public import Gsqg.Plane.Local.Dependence
public import Gsqg.Plane.Local.FlowDerivatives
public import Gsqg.Plane.Core.Motion

/-!
# Material-centre motion as input for separation of the components

A smooth unforced solution with arbitrary real data gives one common motion
for all of its transported components. The velocity and its first spatial
derivative are jointly continuous on parameter families on the same slab.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Local

variable {α S t : ℝ} {v Φ Ψ : Velocity}

/-- A bounded smooth incompressible vector field gives a motion without
requiring parity or a fixed origin. -/
theorem SmoothField.motion (h : SmoothField S v) (hd : DivergenceFree S v) :
    Core.Motion S v h.forward h.backward :=
  ⟨h.positive,h.smooth,h.forward_smooth,h.backward_smooth,h.forward_zero,
    fun t _ => h.left_inverse t, fun t _ => h.right_inverse t,
    fun t _ => h.forward_preserving hd t, h.forward_trajectory⟩

/-- The centred flow fixes zero and has unit Jacobian. Its smooth motion
is available to estimates that do not require reflection symmetry. -/
theorem moving_motion (ha : 0 < α) (hb : α < 1)
    {f : Data} {θ : ScalarPath} {u : VectorPath} (h : Solves α f S θ u) (a : Point) :
    let p := physical ha hb h
    Core.Motion S (p.relative a) (p.move a).forward (p.move a).backward :=
  ((physical ha hb h).move a).motion
    ((physical ha hb h).relative_div (physical_div ha hb h) a)

/-- The first variational equation requires only the kinematic hypotheses. -/
theorem motion_variation (h : Core.Motion S v Φ Ψ) (ht : t ∈ Icc 0 S) (x : Point) :
    HasDerivWithinAt (fun r => fderiv ℝ (Φ r) x)
      ((fderiv ℝ (v t) (Φ t x)).comp (fderiv ℝ (Φ t) x)) (Icc 0 S) t :=
  variational_equation h.positive h.smooth h.forward h.trajectory ht x

variable {X : Type*} [TopologicalSpace X] {f : X → Data}
  {θ : X → ScalarPath} {u : X → VectorPath}

/-- Differentiation removes the constant velocity of the moving origin. -/
theorem continuous_relative_deriv (ha : 0 < α) (hb : α < 1)
    (hf : Continuous f) (h : ∀ x, Solves α (f x) S (θ x) (u x))
    {a : X → Point} (hc : Continuous a) :
    Continuous (fun p : X × Icc (0 : ℝ) S × Point =>
      fderiv ℝ ((physical ha hb (h p.1)).relative (a p.1) p.2.1) p.2.2) := by
  let Y := X × Icc (0 : ℝ) S × Point
  have ht : Continuous (fun p : Y => (p.1,p.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have hx : Continuous (fun p : Y => p.2.2) := continuous_snd.snd
  have hc' := (continuous_center ha hb hf h hc).comp ht
  have htr := ht.prodMk (L.continuous.comp (hx.add hc'))
  have hd := Exterior.continuous_inChartD.comp ((continuous_velocity_deriv ha hb hf h).comp htr)
  refine hd.congr ?_
  intro p
  rw [SmoothField.relative_deriv]
  have hu := Spatial.Translation.slice_smooth (h p.1).velocitySmooth p.2.1.property
  exact (Exterior.inChart_deriv ((hu.differentiable (by simp) _).hasFDerivAt)).fderiv.symm

theorem continuous_relative_deriv_zero (ha : 0 < α) (hb : α < 1)
    (hf : Continuous f) (h : ∀ x, Solves α (f x) S (θ x) (u x))
    {a : X → Point} (hc : Continuous a) :
    Continuous (fun p : X × Icc (0 : ℝ) S =>
      fderiv ℝ ((physical ha hb (h p.1)).relative (a p.1) p.2) 0) :=
  (continuous_relative_deriv ha hb hf h hc).comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

/-- A common translation of all trajectories preserves joint continuity
of the higher spatial derivatives of both flow maps. -/
theorem continuous_moving_derivatives (ha : 0 < α) (hb : α < 1)
    (hf : Continuous f) (h : ∀ x, Solves α (f x) S (θ x) (u x))
    {a : X → Point} (hc : Continuous a) {m : ℕ} (hm : 1 ≤ m) :
    Continuous (fun p : X × Icc (0 : ℝ) S × Point =>
      let w := (physical ha hb (h p.1)).move (a p.1)
      (iteratedFDeriv ℝ m (w.forward p.2.1) p.2.2,
        iteratedFDeriv ℝ m (w.backward p.2.1) p.2.2)) := by
  let Y := X × Icc (0 : ℝ) S × Point
  have ht : Continuous (fun p : Y => p.2.1) := continuous_snd.fst
  have hx : Continuous (fun p : Y => p.2.2) := continuous_snd.snd
  have hc' := (continuous_center ha hb hf h hc).comp (continuous_fst.prodMk ht)
  have ha' : Continuous (fun p : Y => a p.1) := hc.comp continuous_fst
  have hd := continuous_flow_derivatives ha hb hf h m
  have h₁ := hd.fst.comp (continuous_fst.prodMk (ht.subtypeVal.prodMk (hx.add ha')))
  have h₂ := hd.snd.comp (continuous_fst.prodMk (ht.subtypeVal.prodMk (hx.add hc')))
  refine (h₁.prodMk h₂).congr ?_
  intro p
  let w := physical ha hb (h p.1)
  dsimp only
  rw [funext (w.move_forward (a p.1) p.2.1), funext (w.move_backward (a p.1) p.2.1),
    iteratedFDeriv_sub_const_apply hm, iteratedFDeriv_sub_const_apply hm,
    iteratedFDeriv_comp_add_right, iteratedFDeriv_comp_add_right]
  rfl

end Gsqg.Plane.Local
