module

public import Gsqg.Plane.Local.Characteristic
public import Gsqg.FlowJacobian

/-!
# The inverse variational equation and area preservation

The reverse map is constant along every characteristic. Differentiating
this fact on the closed time slab gives the full matrix equation for the
inverse gradient, also at the two endpoints. The determinant calculation
uses the two-dimensional identities of `Gsqg.FlowJacobian`.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Local.SmoothField

open Gsqg.Transport (Trajectory)
open Gsqg.FlowJacobian (wedge wedge_rate det_eq UnitJacobian)

variable {S t : ℝ} {v : Velocity} {X : ℝ → Point}

private def includeSpace : Point →L[ℝ] Z :=
  (0 : Point →L[ℝ] ℝ).prod (.id ℝ Point)

private def total (h : SmoothField S v) := fderivWithin ℝ h.backward.uncurry (Slab S)

private theorem total_smooth (h : SmoothField S v) :
    ContDiffOn ℝ ∞ h.total (Slab S) :=
  h.backward_smooth.fderivWithin ((uniqueDiffOn_Icc h.positive).prod uniqueDiffOn_univ)
    (by simp)

private theorem spatial_eq (h : SmoothField S v) (ht : t ∈ Icc 0 S) (x : Point) :
    fderiv ℝ (h.backward t) x = (h.total (t,x)).comp includeSpace := by
  have hd : HasFDerivWithinAt h.backward.uncurry (h.total (t,x)) (Slab S) (t,x) :=
    (h.backward_smooth.differentiableOn (by simp) _ ⟨ht,trivial⟩).hasFDerivWithinAt
  have he : HasFDerivAt (h.backward t) ((h.total (t,x)).comp includeSpace) x :=
    hd.comp_hasFDerivAt x
      ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
      (Eventually.of_forall fun _ => ⟨ht,trivial⟩)
  exact he.fderiv

private theorem material (h : SmoothField S v) (ht : t ∈ Icc 0 S) (x : Point) :
    h.total (t,x) (1,v t x) = 0 := by
  obtain ⟨Y,hY,rfl⟩ := h.exists_trajectory ht x
  have hd : HasFDerivWithinAt h.backward.uncurry (h.total (t,Y t)) (Slab S) (t,Y t) :=
    (h.backward_smooth.differentiableOn (by simp) _ ⟨ht,trivial⟩).hasFDerivWithinAt
  have hp : HasDerivWithinAt (fun s => h.backward s (Y s))
      (h.total (t,Y t) (1,v t (Y t))) (Icc 0 S) t :=
    hd.comp_hasDerivWithinAt (l := h.backward.uncurry) (l' := h.total (t,Y t)) (t := Slab S) t
      ((hasDerivWithinAt_id t (Icc 0 S)).prodMk (hY t ht)) (fun _ hs => ⟨hs,trivial⟩)
  have hc : HasDerivWithinAt (fun s => h.backward s (Y s)) 0 (Icc 0 S) t :=
    (hasDerivWithinAt_const t (Icc 0 S) (Y 0)).congr_of_mem (fun _ hs => h.backward_trace hY hs) ht
  exact (hp.derivWithin (uniqueDiffOn_Icc h.positive t ht)).symm.trans
    (hc.derivWithin (uniqueDiffOn_Icc h.positive t ht))

private theorem mixed_rate (h : SmoothField S v) (ht : t ∈ Icc 0 S) (x e : Point) :
    fderivWithin ℝ h.total (Slab S) (t,x) (1,v t x) (0,e) =
      -(fderiv ℝ (h.backward t) x (fderiv ℝ (v t) x e)) := by
  have hp : (t,x) ∈ Slab S := ⟨ht,trivial⟩
  have hu : UniqueDiffOn ℝ (Slab S) := (uniqueDiffOn_Icc h.positive).prod uniqueDiffOn_univ
  have hi : Ioo 0 S ×ˢ (univ : Set Point) ⊆ interior (Slab S) :=
    interior_maximal (prod_mono_left Ioo_subset_Icc_self) (isOpen_Ioo.prod isOpen_univ)
  have hcl : Slab S ⊆ closure (interior (Slab S)) := by
    simpa only [closure_prod_eq, closure_Ioo h.positive.ne, closure_univ] using closure_mono hi
  have hs := (h.backward_smooth _ hp).isSymmSndFDerivWithinAt (by simp) hu (hcl hp) hp
  have hd := (h.total_smooth.differentiableOn (by simp) _ hp).hasFDerivWithinAt
  have hd' := hd.comp_hasFDerivAt x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
    (Eventually.of_forall fun _ => ⟨ht,trivial⟩)
  have hv := ((h.slice ht).differentiable (by simp) x).hasFDerivAt
  have hvar := hd'.clm_apply ((hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x).prodMk hv)
  have hz : HasFDerivAt (fun y => h.total (t,y) (1,v t y)) 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : Point) x).congr_of_eventuallyEq
      (Eventually.of_forall (h.material ht))
  have hval := congrArg (fun A : Point →L[ℝ] Point => A e) (hvar.unique hz)
  change h.total (t,x) (0,fderiv ℝ (v t) x e) +
    fderivWithin ℝ h.total (Slab S) (t,x) (0,e) (1,v t x) = 0 at hval
  refine (hs.eq (1,v t x) (0,e)).trans ?_
  rw [h.spatial_eq ht x]
  exact eq_neg_of_add_eq_zero_right hval

/-- The inverse gradient solves a matrix ODE on the entire closed slab. -/
theorem inverse_rate (h : SmoothField S v) (hX : Trajectory S v X) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun s => fderiv ℝ (h.backward s) (X s))
      (-((fderiv ℝ (h.backward t) (X t)).comp (fderiv ℝ (v t) (X t)))) (Icc 0 S) t := by
  have hd := (h.total_smooth.differentiableOn (by simp) (t,X t) ⟨ht,trivial⟩).hasFDerivWithinAt
  have hp := hd.comp_hasDerivWithinAt (l := h.total) (t := Slab S) t
    ((hasDerivWithinAt_id t (Icc 0 S)).prodMk (hX t ht)) (fun _ hr => ⟨hr,trivial⟩)
  have hc := hp.clm_comp (hasDerivWithinAt_const t (Icc 0 S) includeSpace)
  refine (hc.congr_deriv ?_).congr_of_mem (fun _ hs => h.spatial_eq hs _) ht
  rw [ContinuousLinearMap.comp_zero, add_zero]
  exact ContinuousLinearMap.ext (h.mixed_rate ht (X t))

private theorem wedge_derivativeWithin {Y : ℝ → Point} {v w : Point} (hx : HasDerivWithinAt X v (Icc 0 S) t)
    (hy : HasDerivWithinAt Y w (Icc 0 S) t) : HasDerivWithinAt (fun s => wedge (X s) (Y s))
      (wedge v (Y t) + wedge (X t) w) (Icc 0 S) t := by
  have h₁ : HasDerivWithinAt (fun s => (X s).1) v.1 (Icc 0 S) t := by
    simpa using hx.hasFDerivWithinAt.fst.hasDerivWithinAt
  have h₂ : HasDerivWithinAt (fun s => (X s).2) v.2 (Icc 0 S) t := by
    simpa using hx.hasFDerivWithinAt.snd.hasDerivWithinAt
  have h₃ : HasDerivWithinAt (fun s => (Y s).1) w.1 (Icc 0 S) t := by
    simpa using hy.hasFDerivWithinAt.fst.hasDerivWithinAt
  have h₄ : HasDerivWithinAt (fun s => (Y s).2) w.2 (Icc 0 S) t := by
    simpa using hy.hasFDerivWithinAt.snd.hasDerivWithinAt
  exact ((h₁.mul h₄).sub (h₃.mul h₂)).congr_deriv (by simp [wedge]; ring)

theorem determinant_derivative (h : SmoothField S v) (hd : DivergenceFree S v)
    (hX : Trajectory S v X) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun s => (fderiv ℝ (h.backward s) (X s)).det) 0 (Icc 0 S) t := by
  have hc (e : Point) : HasDerivWithinAt (fun s => fderiv ℝ (h.backward s) (X s) e)
      (-(fderiv ℝ (h.backward t) (X t) (fderiv ℝ (v t) (X t) e))) (Icc 0 S) t := by
    refine ((h.inverse_rate hX ht).clm_apply (hasDerivWithinAt_const t (Icc 0 S) e)).congr_deriv ?_
    rw [map_zero,add_zero]
    rfl
  simp only [det_eq]
  exact (wedge_derivativeWithin (hc (1,0)) (hc (0,1))).congr_deriv
    (wedge_rate _ _ (hd t ht (X t)))

theorem backward_det (h : SmoothField S v) (hd : DivergenceFree S v)
    (ht : t ∈ Icc 0 S) (x : Point) : (fderiv ℝ (h.backward t) x).det = 1 := by
  obtain ⟨Y,hY,rfl⟩ := h.exists_trajectory ht x
  have he := (convex_Icc (0 : ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => (fderiv ℝ (h.backward r) (Y r)).det) (f' := fun _ => (0 : ℝ))
    (C := 0) (fun _ hr => h.determinant_derivative hd hY hr)
    (by simp) (left_mem_Icc.mpr h.positive.le) ht
  have h0 : (fderiv ℝ (h.backward 0) (Y 0)).det = 1 := by
    rw [h.backward_zero, det_eq]
    simp [wedge]
  simpa only [h0,zero_mul,norm_le_zero_iff,sub_eq_zero] using he

theorem backward_jacobian (h : SmoothField S v) (hd : DivergenceFree S v) (a : Icc 0 S) :
    UnitJacobian (flow h a (start h)) := by
  rw [← backward_eq h a.property]
  exact ⟨(backward_smooth h).comp_contDiff
    ((contDiff_const (c := a.val)).prodMk contDiff_id) (fun _ => ⟨a.property,trivial⟩),
    backward_det h hd a.property⟩

/-- The two-time flow and its inverse have determinant one. -/
theorem flow_jacobian (h : SmoothField S v) (hd : DivergenceFree S v) (a b : Icc 0 S) :
    UnitJacobian (flow h a b) := by
  have he : ⇑(flow h a b) = (flow h b (start h)).symm ∘ flow h a (start h) :=
    funext fun x => (flow_trans h a (start h) b x).symm
  rw [he]
  exact (backward_jacobian h hd b).inverse.comp (backward_jacobian h hd a)

theorem flow_area (h : SmoothField S v) (hd : DivergenceFree S v) (a b : Icc 0 S)
    {s : Set Point} (hs : MeasurableSet s) : volume (flow h a b '' s) = volume s :=
  (flow_jacobian h hd a b).image hs

theorem flow_preserving (h : SmoothField S v) (hd : DivergenceFree S v) (a b : Icc 0 S) :
    MeasurePreserving (flow h a b) :=
  (flow_jacobian h hd a b).preserving

theorem flow_det (h : SmoothField S v) (hd : DivergenceFree S v) (a b : Icc 0 S) (x : Point) :
    (fderiv ℝ (flow h a b) x).det = 1 :=
  (flow_jacobian h hd a b).det x

/-- The measurable equivalence used in the scaled integral estimates. -/
def measurableFlow (h : SmoothField S v) (a b : Icc 0 S) : Point ≃ᵐ Point where
  toEquiv := flow h a b
  measurable_toFun := (h.flow_smooth a b).continuous.measurable
  measurable_invFun := (h.flow_smooth b a).continuous.measurable

theorem measurableFlow_preserving (h : SmoothField S v) (hd : DivergenceFree S v) (a b : Icc 0 S) :
    MeasurePreserving (measurableFlow h a b) :=
  flow_preserving h hd a b

theorem integral_flow (h : SmoothField S v) (hd : DivergenceFree S v) (a b : Icc 0 S)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Point → E) (s : Set Point) :
    (∫ x in flow h a b '' s, g x) = ∫ y in s, g (flow h a b y) :=
  (measurableFlow_preserving h hd a b).setIntegral_image_emb
    (measurableFlow h a b).measurableEmbedding g s

theorem forward_preserving (h : SmoothField S v) (hd : DivergenceFree S v) (t : ℝ) :
    MeasurePreserving (h.forward t) :=
  h.flow_preserving hd h.start (projIcc 0 S h.positive.le t)

theorem backward_preserving (h : SmoothField S v) (hd : DivergenceFree S v) (t : ℝ) :
    MeasurePreserving (h.backward t) :=
  h.flow_preserving hd (projIcc 0 S h.positive.le t) h.start

end Gsqg.Plane.Local.SmoothField
