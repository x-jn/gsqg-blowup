module

public import Gsqg.Plane.Local.Comparison
public import Gsqg.Plane.Local.ToSolves

/-!
# Reflection about the origin on the plane

Central reflection acts on a scalar by spatial pullback and on the
velocity by conjugation. The reflected solution has the same initial
datum in the even case, so uniqueness fixes both transformations.
-/

@[expose] public section
noncomputable section
namespace Gsqg.Plane.Exterior

open Set MeasureTheory
open scoped ContDiff

private def scalarReflection : Data →L[ℝ] Data :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (LinearIsometryEquiv.neg ℝ (E := E))

private theorem reflected_velocity (α : ℝ) (g : Data) (x : E) :
    velocity α (scalarReflection g) x = -velocity α g (-x) := by
  rw [velocity, velocity,
    ← integral_neg_eq_self (fun z : E => scalarReflection g z • kernel α (x - z)) volume,
    ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change g (- -z) • kernel α (x - -z) = -(g z • kernel α (-x - z))
  rw [neg_neg, show x - -z = -(-x - z) by simp [sub_eq_add_neg, add_comm], kernel_neg, smul_neg]

private theorem reflected_deriv (g : Data) (x z : E) :
    fderiv ℝ (scalarReflection g : E → ℝ) x (-z) = fderiv ℝ (g : E → ℝ) (-x) z := by
  have hd : HasFDerivAt (scalarReflection g : E → ℝ)
      ((fderiv ℝ g (-x)).comp (-(ContinuousLinearMap.id ℝ E))) x :=
    (g.differentiable (-x)).hasFDerivAt.comp x (hasFDerivAt_id (𝕜 := ℝ) x).neg
  rw [hd.fderiv]
  exact congrArg (fderiv ℝ (g : E → ℝ) (-x)) (neg_neg z)

variable {α S : ℝ} {f : Data} {θ : ScalarPath} {u : VectorPath}

private theorem reflected_solution (ha : 0 < α) (hu : α < 1)
    (hf : Central f) (h : Solves α f S θ u) :
    Solves α f S (fun t => scalarReflection (θ t)) (fun t x => -u t (-x)) := by
  let F : ℝ × E → ℝ × E := fun p => (p.1, -p.2)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk contDiff_snd.neg
  have hm : MapsTo F (Icc 0 S ×ˢ univ) (Icc 0 S ×ˢ univ) := fun _ hp => ⟨hp.1, trivial⟩
  refine ⟨h.positive, ?_, scalarReflection.continuous.comp_continuousOn h.decay,
    h.smooth.comp hF.contDiffOn hm, (h.velocitySmooth.comp hF.contDiffOn hm).neg, ?_, ?_⟩
  · rw [h.initial]
    exact SchwartzMap.ext hf
  · intro t ht
    apply (law_iff ha hu _ _).mpr
    funext x
    rw [reflected_velocity, (h.law t ht).eq_velocity]
  · intro t ht x
    rw [reflected_deriv]
    exact h.transport t ht (-x)

/-- Both parity identities hold on the whole closed interval. -/
theorem physical_parity (ha : 0 < α) (hu : α < 1) (hf : Central f)
    (h : Solves α f S θ u) :
    ∀ t ∈ Icc 0 S, Central (θ t) ∧ ∀ x : E, u t (-x) = -(u t x) := by
  obtain ⟨he, ho⟩ := Local.unique_closed ha hu h (reflected_solution ha hu hf h)
  intro t ht
  refine ⟨fun x => (congrArg (fun g : Data => g x) (he ht)).symm, fun x => ?_⟩
  have hx := congrFun (ho ht) (-x)
  change u t (-x) = -(u t (- -x)) at hx
  rwa [neg_neg] at hx

/-- Oddness of the physical velocity in the coordinates of the flow. -/
theorem physical_odd {α S : ℝ} (ha : 0 < α) (hu : α < 1) {f : Data}
    (hf : Central f) {θ : ScalarPath} {u : VectorPath} (h : Solves α f S θ u) :
    ∀ t ∈ Icc 0 S, ∀ x, Local.pullVelocity u t (-x) = -(Local.pullVelocity u t x) := by
  intro t ht x
  simp only [Local.pullVelocity, map_neg, (physical_parity ha hu hf h t ht).2]

/-- Reflection identity for `Local.K`. Integrability of the convolution
in the evolution is supplied separately by the velocity law. -/
theorem K_odd (α : ℝ) {a : Field} (he : ∀ x, a (-x) = a x) (x : Point) :
    Local.K α a (-x) = -(Local.K α a x) := by
  unfold Local.K
  rw [← map_neg]
  apply congrArg Local.L.symm
  let g : E → E := fun z => a (-x - Local.L.symm z) • kernel α z
  refine (integral_neg_eq_self g volume).symm.trans ?_
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only [g]
  rw [map_neg, show -x - -Local.L.symm z = -(x - Local.L.symm z) by
    simp [sub_eq_add_neg, add_comm], he, kernel_neg, smul_neg]

private theorem odd_zero {v : Point → Point} (h : ∀ x, v (-x) = -(v x)) : v 0 = 0 := by
  have hh := h 0
  rw [neg_zero] at hh
  have hs : (2 : ℝ) • v 0 = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hh
  exact (smul_eq_zero.mp hs).resolve_left two_ne_zero

theorem K_zero (α : ℝ) {a : Field} (he : ∀ x, a (-x) = a x) :
    Local.K α a 0 = 0 :=
  odd_zero (K_odd α he)

theorem physical_zero {α S : ℝ} (ha : 0 < α) (hu : α < 1) {f : Data}
    (hf : Central f) {θ : ScalarPath} {u : VectorPath} (h : Solves α f S θ u) :
    ∀ t ∈ Icc 0 S, Local.pullVelocity u t 0 = 0 :=
  fun t ht => odd_zero (physical_odd ha hu hf h t ht)

end Gsqg.Plane.Exterior
