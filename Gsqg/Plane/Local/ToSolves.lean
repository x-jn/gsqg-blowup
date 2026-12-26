module

public import Gsqg.Plane.Local.Kernel

/-!
# Passing between Euclidean solutions and product coordinates

We conjugate trajectories and transport by the fixed coordinate equivalence.
The convolution is evaluated using Euclidean volume throughout.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace Gsqg.Plane.Local

variable {α S : ℝ} {f : Data}

theorem pull_deriv (g : Data) (x z : Point) :
    fderiv ℝ (pull g) x z = fderiv ℝ (g : E → ℝ) (L x) (L z) := by
  have he : HasFDerivAt (pull g) ((fderiv ℝ g (L x)).comp (L : Point →L[ℝ] E)) x :=
    ((g.smooth 1).differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt
  rw [he.fderiv]
  rfl

/-- Initial values of a pulled back path determine the Euclidean datum. -/
theorem initial_of_passive {θ : ScalarPath} {u : Velocity}
    (h : Passive S (pull f) (fun t => pull (θ t)) u) : θ 0 = f := by
  ext x
  simpa only [pull, L.apply_symm_apply] using congrFun h.initial (L.symm x)

/-- The passive equation in product coordinates, closed by the genuine
velocity law, gives the prescribed solution in Euclidean coordinates. -/
theorem toSolves (θ : ScalarPath) (u : Velocity)
    (h : Passive S (pull f) (fun t => pull (θ t)) u)
    (hinit : θ 0 = f) (hdecay : ContinuousOn θ (Icc 0 S))
    (hu : ∀ t ∈ Icc 0 S, u t = K α (pull (θ t))) (ha : 0 < α) (hb : α < 1) :
    Solves α f S θ (fun t x => L (u t (L.symm x))) := by
  let F : ℝ × E → Z := fun p => (p.1, L.symm p.2)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk (L.symm.contDiff.comp contDiff_snd)
  have hm : MapsTo F (Icc 0 S ×ˢ univ) (Slab S) := fun _ hp => ⟨hp.1,trivial⟩
  refine ⟨h.positive,hinit,hdecay,?_,?_,?_,?_⟩
  · refine (h.smooth.comp hF.contDiffOn hm).congr ?_
    intro p _
    change θ p.1 p.2 = θ p.1 (L (L.symm p.2))
    rw [L.apply_symm_apply]
  · exact L.contDiff.comp_contDiffOn (h.velocitySmooth.comp hF.contDiffOn hm)
  · intro t ht
    apply (law_iff ha hb (θ t) _).mpr
    funext x
    rw [hu t ht, K_pull, L.apply_symm_apply, L.apply_symm_apply]
  · intro t ht x
    have hd := h.transport t ht (L.symm x)
    rw [pull_deriv, L.apply_symm_apply] at hd
    simpa only [pull, L.apply_symm_apply] using hd

/-- The physical velocity expressed in product coordinates. -/
def pullVelocity (u : VectorPath) : Velocity := fun t x => L.symm (u t (L x))

/-- Conversely each Euclidean solution gives an exact passive transport
in product coordinates. -/
theorem ofSolves {θ : ScalarPath} {u : VectorPath} (h : Solves α f S θ u) :
    Passive S (pull f) (fun t => pull (θ t)) (pullVelocity u) := by
  let F : Z → ℝ × E := fun p => (p.1, L p.2)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk (L.contDiff.comp contDiff_snd)
  have hm : MapsTo F (Slab S) (Icc 0 S ×ˢ univ) := fun _ hp => ⟨hp.1,trivial⟩
  refine ⟨h.positive,congrArg pull h.initial, h.smooth.comp hF.contDiffOn hm,
    L.symm.contDiff.comp_contDiffOn (h.velocitySmooth.comp hF.contDiffOn hm),?_⟩
  intro t ht x
  rw [pull_deriv, pullVelocity, L.apply_symm_apply]
  exact h.transport t ht (L x)

theorem pullVelocity_eq {θ : ScalarPath} {u : VectorPath} (h : Solves α f S θ u)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    pullVelocity u t = K α (pull (θ t)) := by
  funext x
  rw [K_pull, pullVelocity, (h.law t ht).eq_velocity]

end Gsqg.Plane.Local
