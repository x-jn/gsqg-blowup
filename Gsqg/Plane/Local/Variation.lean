module

public import Gsqg.Plane.Local.PhysicalFlow
public import Gsqg.Plane.SobolevScaleTranslation

/-!
# First variation along the true material flow

The variational equation follows by differentiating the characteristic
equation in space on the closed slab. We prove the coordinate-free version
first, so the matrix transport can be used both on product coordinates
and on the Euclidean plane. The deformation in the translated scalar
estimates is then the actual derivative of the flow.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff

namespace Gsqg.Plane.Local

variable {S t : ℝ}

section Variation
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {v Φ : ℝ → F → F}

private abbrev slabF (S : ℝ) (F : Type*) := Icc 0 S ×ˢ (univ : Set F)

private def spatialInclusion (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    F →L[ℝ] ℝ × F := (0 : F →L[ℝ] ℝ).prod (.id ℝ F)

private theorem spatial_deriv (hΦ : ContDiffOn ℝ ∞ Φ.uncurry (slabF S F))
    (ht : t ∈ Icc 0 S) (x : F) :
    fderiv ℝ (Φ t) x =
      (fderivWithin ℝ Φ.uncurry (slabF S F) (t,x)).comp (spatialInclusion F) := by
  have hd := (hΦ.differentiableOn (by simp) (t,x) ⟨ht,trivial⟩).hasFDerivWithinAt
  exact (hd.comp_hasFDerivAt x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
    (Eventually.of_forall fun _ => ⟨ht,trivial⟩)).fderiv

/-- Spatial variation of a smooth solution of the flow equation, including
the one-sided derivatives on the two time faces. -/
theorem variational_equation
    (hS : 0 < S) (hv : ContDiffOn ℝ ∞ v.uncurry (Icc 0 S ×ˢ univ))
    (hΦ : ContDiffOn ℝ ∞ Φ.uncurry (Icc 0 S ×ˢ univ))
    (hX : ∀ x r, r ∈ Icc 0 S →
      HasDerivWithinAt (fun s => Φ s x) (v r (Φ r x)) (Icc 0 S) r)
    (ht : t ∈ Icc 0 S) (x : F) :
    HasDerivWithinAt (fun r => fderiv ℝ (Φ r) x)
      ((fderiv ℝ (v t) (Φ t x)).comp (fderiv ℝ (Φ t) x)) (Icc 0 S) t := by
  let A := slabF S F
  let D := fderivWithin ℝ Φ.uncurry A
  have hu : UniqueDiffOn ℝ A := (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ
  have hp : (t,x) ∈ A := ⟨ht,trivial⟩
  have hi : Ioo 0 S ×ˢ (univ : Set F) ⊆ interior A :=
    interior_maximal (prod_mono_left Ioo_subset_Icc_self) (isOpen_Ioo.prod isOpen_univ)
  have hcl : A ⊆ closure (interior A) := by
    simpa only [closure_prod_eq, closure_Ioo hS.ne, closure_univ] using closure_mono hi
  have hs := (hΦ _ hp).isSymmSndFDerivWithinAt (by simp) hu (hcl hp) hp
  have htime (z : F) : D (t,z) (1,0) = v t (Φ t z) := by
    have hd := (hΦ.differentiableOn (by simp) (t,z) ⟨ht,trivial⟩).hasFDerivWithinAt
    have hd' : HasDerivWithinAt (fun s => Φ s z) (D (t,z) (1,0)) (Icc 0 S) t :=
      hd.comp_hasDerivWithinAt (l := Φ.uncurry) (t := A) t
        ((hasDerivWithinAt_id t (Icc 0 S)).prodMk (hasDerivWithinAt_const t (Icc 0 S) z))
        (fun _ hr => ⟨hr,trivial⟩)
    exact (uniqueDiffOn_Icc hS _ ht).eq_deriv _ hd' (hX z t ht)
  have hd : HasFDerivWithinAt D (fderivWithin ℝ D A (t,x)) A (t,x) :=
    ((hΦ.fderivWithin hu (m := ∞) (by simp)).differentiableOn (by simp) _ hp).hasFDerivWithinAt
  have hdspace := hd.comp_hasFDerivAt x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
    (Eventually.of_forall fun _ => ⟨ht,trivial⟩)
  have hvar := hdspace.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (1,(0 : F)) x)
  have hv' : ContDiff ℝ ∞ (v t) :=
    hv.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)
  have hΦ' : ContDiff ℝ ∞ (Φ t) :=
    hΦ.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)
  have hprod : HasFDerivAt (fun z => D (t,z) (1,0))
      ((fderiv ℝ (v t) (Φ t x)).comp (fderiv ℝ (Φ t) x)) x :=
    (((hv'.differentiable (by simp) (Φ t x)).hasFDerivAt.comp x
      (hΦ'.differentiable (by simp) x).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall htime))
  have hc := (hd.comp_hasDerivWithinAt (l := D) (t := A) t
    ((hasDerivWithinAt_id t (Icc 0 S)).prodMk (hasDerivWithinAt_const t (Icc 0 S) x))
    (fun _ hr => ⟨hr,trivial⟩)).clm_comp
    (hasDerivWithinAt_const t (Icc 0 S) (spatialInclusion F))
  refine (hc.congr_deriv ?_).congr_of_mem (fun _ hr => spatial_deriv hΦ hr x) ht
  rw [ContinuousLinearMap.comp_zero, add_zero]
  apply ContinuousLinearMap.ext
  intro e
  refine (hs.eq (1,0) (0,e)).trans ?_
  have hval := congrArg (fun A : F →L[ℝ] F => A e) (hvar.unique hprod)
  change D (t,x) 0 + fderivWithin ℝ D A (t,x) (0,e) (1,0) = _ at hval
  rw [map_zero, zero_add] at hval
  exact hval

end Variation

namespace SmoothField

variable {v : Velocity}

theorem forward_rate (h : SmoothField S v) (ht : t ∈ Icc 0 S) (x : Point) :
    HasDerivWithinAt (fun r => fderiv ℝ (h.forward r) x)
      ((fderiv ℝ (v t) (h.forward t x)).comp (fderiv ℝ (h.forward t) x)) (Icc 0 S) t :=
  variational_equation h.positive h.smooth h.forward_smooth h.forward_trajectory ht x

theorem forward_det (h : SmoothField S v) (hd : DivergenceFree S v) (t : ℝ) (x : Point) :
    (fderiv ℝ (h.forward t) x).det = 1 :=
  h.flow_det hd h.start (projIcc 0 S h.positive.le t) x

/-- The physical flow in Euclidean coordinates. -/
def forwardE (h : SmoothField S v) : VectorPath :=
  fun r z => L (h.forward r (L.symm z))

theorem forwardE_zero (h : SmoothField S v) : h.forwardE 0 = id := by
  funext z
  rw [forwardE, h.forward_zero, id_eq, L.apply_symm_apply, id_eq]

theorem forwardE_smooth (h : SmoothField S v) :
    ContDiffOn ℝ ∞ h.forwardE.uncurry (Icc 0 S ×ˢ univ) := by
  have hp : ContDiff ℝ ∞ (fun p : ℝ × E => (p.1,L.symm p.2)) :=
    contDiff_fst.prodMk (L.symm.contDiff.comp contDiff_snd)
  exact L.contDiff.comp_contDiffOn (h.forward_smooth.comp hp.contDiffOn
    (fun _ hm => ⟨hm.1,trivial⟩))

theorem forwardE_det (h : SmoothField S v) (hd : DivergenceFree S v)
    (t : ℝ) (z : E) : (fderiv ℝ (h.forwardE t) z).det = 1 := by
  have hp : ContDiff ℝ ∞ (h.forward t) :=
    h.flow_smooth h.start (projIcc 0 S h.positive.le t)
  have hr := L.hasFDerivAt.comp z
    (((hp.differentiable (by simp) (L.symm z)).hasFDerivAt).comp z L.symm.hasFDerivAt)
  have he : h.forwardE t = L ∘ h.forward t ∘ L.symm := rfl
  rw [he, hr.fderiv]
  exact (LinearMap.det_conj (fderiv ℝ (h.forward t) (L.symm z)).toLinearMap
    L.toLinearEquiv).trans (h.forward_det hd t (L.symm z))

end SmoothField

variable {α : ℝ} {f : Data} {θ : ScalarPath} {u : VectorPath}

theorem SmoothField.forwardE_trajectory (h : SmoothField S (pullVelocity u))
    (a : E) (t : ℝ) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => h.forwardE r a) (u t (h.forwardE t a)) (Icc 0 S) t := by
  have hd := L.hasFDerivAt.comp_hasDerivWithinAt t (h.forward_trajectory (L.symm a) t ht)
  refine hd.congr_deriv ?_
  change L (L.symm (u t (L (h.forward t (L.symm a))))) = _
  exact L.apply_symm_apply _

/-- The derivative of the exact flow supplies the full matrix in the
material deformation estimate. -/
theorem physical_variation (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (a : E) (t : ℝ) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => fderiv ℝ ((physical ha hb h).forwardE r) a)
      ((fderiv ℝ (u t) ((physical ha hb h).forwardE t a)).comp
        (fderiv ℝ ((physical ha hb h).forwardE t) a)) (Icc 0 S) t :=
  variational_equation h.positive h.velocitySmooth (physical ha hb h).forwardE_smooth
    (physical ha hb h).forwardE_trajectory ht a

/-- Initial values and determinant of the first variation. -/
theorem physical_frame (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u) (a : E) :
    let Φ := (physical ha hb h).forwardE
    Φ 0 a = a ∧ fderiv ℝ (Φ 0) a = ContinuousLinearMap.id ℝ E ∧
    ∀ t : ℝ, (fderiv ℝ (Φ t) a).det = 1 := by
  dsimp only
  refine ⟨?_,?_,fun r => (physical ha hb h).forwardE_det (physical_div ha hb h) r a⟩
  · rw [SmoothField.forwardE_zero]; rfl
  · rw [SmoothField.forwardE_zero]
    exact (hasFDerivAt_id a).fderiv

/-- Quadratic scalar drift in the actual first-order material coordinates.
The constant may depend on the chosen solution, slab and initial point. -/
theorem physical_deformed_increment (ha : 0 < α) (hb : α < 1)
    (h : Solves α f S θ u) (a : E) :
    let Φ := (physical ha hb h).forwardE
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖x‖ ≤ 1 → ∀ r ∈ Icc 0 S,
      ‖θ r (fderiv ℝ (Φ r) a x + Φ r a) - f (x + a)‖ ≤ C * ‖x‖ ^ 2 * r := by
  have he := Spatial.Translation.deformed_increment h
    ((physical ha hb h).forwardE_trajectory a) (physical_variation ha hb h a)
  obtain ⟨ha₀,hA₀,_⟩ := physical_frame ha hb h a
  simpa only [ha₀, hA₀, ContinuousLinearMap.id_apply] using he

/-- The initial odd part is retained without any symmetry hypothesis. -/
theorem physical_odd_difference (ha : 0 < α) (hb : α < 1)
    (h : Solves α f S θ u) (a : E) :
    let Φ := (physical ha hb h).forwardE
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖x‖ ≤ 1 → ∀ r ∈ Icc 0 S,
      ‖(θ r (Φ r a - fderiv ℝ (Φ r) a x) - θ r (Φ r a + fderiv ℝ (Φ r) a x)) -
        (f (a - x) - f (a + x))‖ ≤ C * ‖x‖ ^ 2 * r := by
  have he := Spatial.Translation.odd_difference h
    ((physical ha hb h).forwardE_trajectory a) (physical_variation ha hb h a)
  obtain ⟨ha₀,hA₀,_⟩ := physical_frame ha hb h a
  simpa only [ha₀, hA₀, ContinuousLinearMap.id_apply] using he

end Gsqg.Plane.Local
