module

public import Gsqg.FlowSmooth
public import Gsqg.CenterCell
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-!
# Jacobian and area of the lifted flow

For the trajectories of ou:local and ou:C3, first differentiate the map
taking a space-time point back to its label at time zero. The two spatial
columns satisfy the inverse variational equation along a trajectory.
Incompressibility gives a constant determinant. Continuity up to both
endpoints suffices, so mixed derivatives are only taken in the interior.
-/

noncomputable section
namespace Gsqg.FlowJacobian

open MeasureTheory Filter Set Module Gsqg.Transport Gsqg.FrozenTransport
open scoped ContDiff Topology

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {α S t : ℝ} {f : Field} {θ : Path} {u : Velocity} {X : ℝ → Point}

def start (h : Solves α f S θ u) : Icc 0 S := ⟨0,left_mem_Icc.mpr h.positive.le⟩

def path (h : Solves α f S θ u) (p : ℝ × Point) : ℝ → Point :=
  if hp : p.1 ∈ Icc 0 S then tracePath h ⟨p.1,hp⟩ p.2 else 0

def back (h : Solves α f S θ u) : Velocity := fun r x => path h (r,x) 0

theorem back_eq (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) :
    back h t = flow h ⟨t,ht⟩ (start h) := by
  funext x
  simp only [back,path,dite_eq_left ht]
  rfl

theorem back_zero (h : Solves α f S θ u) : back h 0 = id := by
  funext x
  rw [back_eq h (left_mem_Icc.mpr h.positive.le)]
  exact trace_start h (start h) x

theorem back_smooth (h : Solves α f S θ u) :
    ContDiffOn ℝ ∞ (back h).uncurry (slab S) := by
  refine FlowSmooth.smooth_backwards h.positive u h.velocitySmooth h.velocityPeriodic (path h) ?_ ?_
  · intro p hp
    rw [path, dite_eq_left hp.1]
    exact trace_solves h _ _
  · intro p hp
    rw [path, dite_eq_left hp.1]
    exact trace_start h ⟨p.1,hp.1⟩ _

theorem back_trace (h : Solves α f S θ u) (hX : Trajectory S u X)
    (ht : t ∈ Icc 0 S) : back h t (X t) = X 0 := by
  rw [back_eq h ht]
  exact trajectory_unique h ht (trace_solves h ⟨t,ht⟩ _) hX (trace_start h _ _)
    (left_mem_Icc.mpr h.positive.le)

theorem back_interior (h : Solves α f S θ u)
    (ht : t ∈ Ioo 0 S) (x : Point) : ContDiffAt ℝ ∞ (back h).uncurry (t,x) :=
  (back_smooth h).contDiffAt (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem)

theorem space_eval (h : Solves α f S θ u)
    (ht : t ∈ Ioo 0 S) (x e : Point) :
    fderiv ℝ (back h).uncurry (t,x) (0,e) = fderiv ℝ (back h t) x e := by
  let D := fderiv ℝ (back h).uncurry (t,x)
  have hd := ((back_interior h ht x).differentiableAt (by simp)).hasFDerivAt
  have he : HasFDerivAt (back h t) (D.comp ((0 : Point →L[ℝ] ℝ).prod (.id ℝ Point))) x :=
    hd.comp x ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  rw [he.fderiv]
  rfl

theorem back_material (h : Solves α f S θ u)
    (ht : t ∈ Ioo 0 S) (x : Point) :
    fderiv ℝ (back h).uncurry (t,x) (1,u t x) = 0 := by
  obtain ⟨Y,rfl,hY⟩ := exists_trajectory h (Ioo_subset_Icc_self ht) x
  have hd := ((back_interior h ht (Y t)).differentiableAt (by simp)).hasFDerivAt
  have hp := hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk
    ((hY t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
  have hc : HasDerivAt (fun s => back h s (Y s)) 0 t :=
    (hasDerivAt_const t (Y 0)).congr_of_eventuallyEq (by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact back_trace h hY hs)
  exact hp.unique hc

theorem mixed_rate (h : Solves α f S θ u)
    (ht : t ∈ Ioo 0 S) (x e : Point) :
    fderiv ℝ (fderiv ℝ (back h).uncurry) (t,x) (1,u t x) (0,e) =
      -(fderiv ℝ (back h t) x (fderiv ℝ (u t) x e)) := by
  have hm := back_interior h ht x
  rw [(hm.isSymmSndFDerivAt (by simp)).eq]
  have hd := ((hm.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hd' := hd.comp x ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) x))
  have hu := ((velocity_slice h (Ioo_subset_Icc_self ht)).differentiable (by simp) x).hasFDerivAt
  have hvar := hd'.clm_apply ((hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x).prodMk hu)
  have hz : HasFDerivAt (fun y => fderiv ℝ (back h).uncurry (t,y) (1,u t y)) 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0:Point) x).congr_of_eventuallyEq
      (Eventually.of_forall (back_material h ht))
  have hval := congrArg (fun L : Point →L[ℝ] Point => L e) (hvar.unique hz)
  change fderiv ℝ (back h).uncurry (t,x) (0,fderiv ℝ (u t) x e) +
    fderiv ℝ (fderiv ℝ (back h).uncurry) (t,x) (0,e) (1,u t x) = 0 at hval
  rw [space_eval h ht] at hval
  exact eq_neg_of_add_eq_zero_right hval

/-- The inverse variational equation tested on an arbitrary spatial vector. -/
theorem column_derivative (h : Solves α f S θ u)
    (hX : Trajectory S u X) (ht : t ∈ Ioo 0 S) (e : Point) :
    HasDerivAt (fun s => fderiv ℝ (back h s) (X s) e)
      (-(fderiv ℝ (back h t) (X t) (fderiv ℝ (u t) (X t) e))) t := by
  have hm := back_interior h ht (X t)
  have hd := ((hm.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hp := hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk
    ((hX t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
  rw [← mixed_rate h ht]
  apply (hp.clm_apply (hasDerivAt_const t ((0:ℝ),e))).congr_deriv _ |>.congr_of_eventuallyEq
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (space_eval h hs (X s) e).symm
  · simp

def wedge (x y : Point) : ℝ := x.1 * y.2 - y.1 * x.2

theorem det_eq (D : Point →L[ℝ] Point) :
    D.det = wedge (D (1,0)) (D (0,1)) := by
  change LinearMap.det D.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Basis.coe_finTwoProd_repr, wedge]

theorem wedge_derivative {Y : ℝ → Point} {v w : Point} (hx : HasDerivAt X v t)
    (hy : HasDerivAt Y w t) : HasDerivAt (fun s => wedge (X s) (Y s))
      (wedge v (Y t) + wedge (X t) w) t := by
  have h₁ : HasDerivAt (fun s => (X s).1) v.1 t := by
    simpa using hx.hasFDerivAt.fst.hasDerivAt
  have h₂ : HasDerivAt (fun s => (X s).2) v.2 t := by
    simpa using hx.hasFDerivAt.snd.hasDerivAt
  have h₃ : HasDerivAt (fun s => (Y s).1) w.1 t := by
    simpa using hy.hasFDerivAt.fst.hasDerivAt
  have h₄ : HasDerivAt (fun s => (Y s).2) w.2 t := by
    simpa using hy.hasFDerivAt.snd.hasDerivAt
  exact ((h₁.mul h₄).sub (h₃.mul h₂)).congr_deriv (by simp [wedge]; ring)

theorem trace_zero (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) (x : Point) :
    (fderiv ℝ (u t) x (1,0)).1 + (fderiv ℝ (u t) x (0,1)).2 = 0 := by
  have hd := ((velocity_slice h ht).differentiable (by simp) x).hasFDerivAt
  have he := congrFun (FourierDeriv.solution_divergence_free h ht) x
  unfold FourierDeriv.divergence at he
  rw [hd.fst.fderiv, hd.snd.fderiv] at he
  exact he

theorem vector_components (A : Point →L[ℝ] Point) (z : Point) :
    A z = z.1 • A (1,0) + z.2 • A (0,1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

theorem wedge_rate (A D : Point →L[ℝ] Point)
    (hD : (D (1,0)).1 + (D (0,1)).2 = 0) :
    wedge (-(A (D (1,0)))) (A (0,1)) + wedge (A (1,0)) (-(A (D (0,1)))) = 0 := by
  rw [vector_components A (D (1,0)), vector_components A (D (0,1))]
  simp only [wedge, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, eq_neg_of_add_eq_zero_left hD]
  ring

theorem determinant_derivative (h : Solves α f S θ u)
    (hX : Trajectory S u X) (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun s => (fderiv ℝ (back h s) (X s)).det) 0 t := by
  have hd := wedge_derivative (column_derivative h hX ht (1,0))
    (column_derivative h hX ht (0,1))
  simp only [det_eq]
  exact hd.congr_deriv (wedge_rate _ _ (trace_zero h (Ioo_subset_Icc_self ht) (X t)))

theorem determinant_continuous (h : Solves α f S θ u)
    (hX : Trajectory S u X) :
    ContinuousOn (fun s => (fderiv ℝ (back h s) (X s)).det) (Icc 0 S) := by
  have hc := (ContDiffOn.fderiv_right (n := ∞) (f := back h) isOpen_univ
    (back_smooth h)).continuousOn
  have hx : ContinuousOn (fun s => (s,X s)) (Icc 0 S) :=
    continuousOn_id.prodMk (HasDerivWithinAt.continuousOn hX)
  have hd := hc.comp hx (fun _ ht => ⟨ht,trivial⟩)
  have h₁ := hd.clm_apply (continuousOn_const (c := ((1,0) : Point)))
  have h₂ := hd.clm_apply (continuousOn_const (c := ((0,1) : Point)))
  simp only [det_eq]
  exact (h₁.fst.mul h₂.snd).sub (h₂.fst.mul h₁.snd)

/-- Determinant one everywhere on the lifted plane, including both time faces. -/
theorem back_det (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) (x : Point) : (fderiv ℝ (back h t) x).det = 1 := by
  have hz (y : Point) : (fderiv ℝ (back h 0) y).det = 1 := by
    rw [back_zero h, det_eq]
    simp [wedge]
  rcases ht.1.eq_or_lt with h0 | hp
  · subst t
    exact hz x
  obtain ⟨Y,rfl,hY⟩ := exists_trajectory h ht x
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) hp
    ((determinant_continuous h hY).mono (Icc_subset_Icc_right ht.2))
    (fun r hr => determinant_derivative h hY ⟨hr.1,hr.2.trans_le ht.2⟩)
  rw [hz, sub_zero, eq_div_iff hp.ne', zero_mul] at he
  exact sub_eq_zero.mp he.symm

/-- Spatial smoothness and oriented Jacobian on the lifted plane. -/
structure UnitJacobian (F : Point → Point) : Prop where
  smooth : ContDiff ℝ ∞ F
  det : ∀ x, (fderiv ℝ F x).det = 1

theorem UnitJacobian.comp {F G : Point → Point} (hF : UnitJacobian F)
    (hG : UnitJacobian G) : UnitJacobian (F ∘ G) := by
  refine ⟨hF.smooth.comp hG.smooth,fun x => ?_⟩
  rw [fderiv_comp x (hF.smooth.differentiable (by simp) (G x))
    (hG.smooth.differentiable (by simp) x)]
  have he : (fderiv ℝ F (G x)).det * (fderiv ℝ G x).det = 1 := by
    rw [hF.det, hG.det, one_mul]
  exact (LinearMap.det_comp _ _).trans he

theorem UnitJacobian.inverse {F : Point ≃ Point} (hF : UnitJacobian F) :
    UnitJacobian F.symm := by
  have hinv : ContDiff ℝ ∞ F.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    obtain ⟨x,rfl⟩ := F.surjective y
    have hu : IsUnit (LinearMap.det (fderiv ℝ F x).toLinearMap) := by
      change IsUnit (fderiv ℝ F x).det
      rw [hF.det]
      exact isUnit_one
    let D := (LinearMap.equivOfIsUnitDet hu).toContinuousLinearEquiv
    have hd : HasFDerivAt F (D : Point →L[ℝ] Point) x := by
      have he : (D : Point →L[ℝ] Point) = fderiv ℝ F x := by
        apply ContinuousLinearMap.ext
        intro z
        exact LinearMap.equivOfIsUnitDet_apply hu z
      rw [he]
      exact (hF.smooth.differentiable (by simp) x).hasFDerivAt
    have hc := hF.smooth.contDiffAt (x := x)
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    apply (hc.to_localInverse hd hn).congr_of_eventuallyEq
    filter_upwards [(hc.hasStrictFDerivAt hd hn).eventually_right_inverse] with z hz
    exact F.injective ((F.apply_symm_apply z).trans hz.symm)
  refine ⟨hinv,fun x => ?_⟩
  have hc := fderiv_comp x (hF.smooth.differentiable (by simp) (F.symm x))
    (hinv.differentiable (by simp) x)
  have he : (fderiv ℝ F (F.symm x)).det * (fderiv ℝ F.symm x).det = 1 := by
    change LinearMap.det (fderiv ℝ F (F.symm x)).toLinearMap *
      LinearMap.det (fderiv ℝ F.symm x).toLinearMap = 1
    rw [← LinearMap.det_comp]
    change ((fderiv ℝ F (F.symm x)).comp (fderiv ℝ F.symm x)).det = 1
    rw [← hc, show F ∘ F.symm = id by funext z; exact F.apply_symm_apply z, det_eq]
    simp [wedge]
  rwa [hF.det, one_mul] at he

theorem UnitJacobian.image {F : Point ≃ Point} (hF : UnitJacobian F)
    {s : Set Point} (hs : MeasurableSet s) : volume (F '' s) = volume s := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hs
    (fun x _ => (hF.smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    F.injective.injOn]
  simp [hF.det]

theorem UnitJacobian.preserving {F : Point ≃ Point} (hF : UnitJacobian F) :
    MeasurePreserving F := by
  refine ⟨hF.smooth.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hF.smooth.continuous.measurable hs]
  have hi := hF.image (hF.smooth.continuous.measurable hs)
  rw [image_preimage_eq _ F.surjective] at hi
  exact hi.symm

theorem backward_jacobian (h : Solves α f S θ u) (a : Icc 0 S) :
    UnitJacobian (flow h a (start h)) := by
  rw [← back_eq h a.property]
  exact ⟨(back_smooth h).comp_contDiff
    ((contDiff_const (c := a.val)).prodMk contDiff_id) (fun _ => ⟨a.property,trivial⟩),
    back_det h a.property⟩

/-- The two-time flow and its inverse have determinant one. -/
theorem flow_jacobian (h : Solves α f S θ u) (a b : Icc 0 S) :
    UnitJacobian (flow h a b) := by
  have he : ⇑(flow h a b) = (flow h b (start h)).symm ∘ flow h a (start h) :=
    funext fun x => (flow_trans h a (start h) b x).symm
  rw [he]
  exact (backward_jacobian h b).inverse.comp (backward_jacobian h a)

theorem flow_area (h : Solves α f S θ u) (a b : Icc 0 S)
    {s : Set Point} (hs : MeasurableSet s) : volume (flow h a b '' s) = volume s :=
  (flow_jacobian h a b).image hs

theorem flow_preserving (h : Solves α f S θ u) (a b : Icc 0 S) :
    MeasurePreserving (flow h a b) :=
  (flow_jacobian h a b).preserving

theorem flow_det (h : Solves α f S θ u) (a b : Icc 0 S) (x : Point) :
    (fderiv ℝ (flow h a b) x).det = 1 :=
  (flow_jacobian h a b).det x

/-- The measurable equivalence used in the scaled integral estimates. -/
def measurableFlow (h : Solves α f S θ u) (a b : Icc 0 S) : Point ≃ᵐ Point where
  toEquiv := flow h a b
  measurable_toFun := (flow_preserving h a b).measurable
  measurable_invFun := (flow_preserving h b a).measurable

theorem measurableFlow_preserving (h : Solves α f S θ u) (a b : Icc 0 S) :
    MeasurePreserving (measurableFlow h a b) :=
  flow_preserving h a b

theorem integral_flow (h : Solves α f S θ u) (a b : Icc 0 S)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Point → E) (s : Set Point) :
    (∫ x in flow h a b '' s, g x) = ∫ y in s, g (flow h a b y) :=
  (measurableFlow_preserving h a b).setIntegral_image_emb
    (measurableFlow h a b).measurableEmbedding g s

open CenterCell

/-- The area step in ou:C3 (6.51) for an actual physical flow, pulled back
through the two frames. Only the geometric inclusion and the integrand
conditions remain in this estimate. -/
theorem frame_transport (h : Solves α f S θ u) (a b : Icc 0 S)
    {δa δb : ℝ} {Oa Ob : Point →ₗ[ℝ] Point}
    (ha : 0 < δa) (hOa : LinearMap.det Oa = 1)
    (hb : 0 < δb) (hOb : LinearMap.det Ob = 1)
    (s R : Set Point)
    (hincl : MapsTo (fun z => (frame hb hOb).symm (flow h a b (frame ha hOa z))) s R)
    (g : Field) (hg : ∀ z, 0 ≤ g z) (hgi : IntegrableOn g R) :
    IntegrableOn (fun z => g ((frame hb hOb).symm (flow h a b (frame ha hOa z)))) s
      (ENNReal.ofReal (δa ^ 2) • volume) ∧
    δa ^ 2 * (∫ z in s, g ((frame hb hOb).symm (flow h a b (frame ha hOa z)))) ≤
    δb ^ 2 * (∫ z in R, g z) :=
  real_transport_bound ha hOa hb hOb (measurableFlow h a b)
    (measurableFlow_preserving h a b) s R hincl g hg hgi

end Gsqg.FlowJacobian
