module

public import Gsqg.Plane.Core.General.Basic
public import Gsqg.Plane.Core.Terminal.Plateau
public import Gsqg.Plane.Recovery.OldStrip
public import Gsqg.Plane.Seed.MotionTransport

/-!
# Continuity of the gradient of a carried wave

The inverse maps fix the origin since the motion is measured from the
material center. Compactness transports a common initial plateau to a
common disk for each fixed wave, without any parity condition.
-/

@[expose] public section
noncomputable section

open Set Function Metric Filter TopologicalSpace
open scoped Topology

namespace Gsqg.Plane.Core.General.Family

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {f u : X → Field}
  {α C η T : ℝ} (F : Family α C η T f)

/-- A common small disk for a fixed wave on the entire closed slab. -/
theorem transported_plateau (h : ∀ᶠ z in 𝓝 (0 : Point), ∀ x, u x z = 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : X × Icc (0 : ℝ) T,
      ∀ z : Point, Kernel.radius z < 2*r → u p.1 (F.Ψ p.1 p.2 z) = 1 := by
  obtain ⟨U,hU,ho,h₀⟩ := _root_.mem_nhds_iff.mp h
  have hp : (univ : Set (X × Icc (0 : ℝ) T)) ×ˢ ({0} : Set Point) ⊆
      (fun p : (X × Icc (0 : ℝ) T) × Point => F.Ψ p.1.1 p.1.2 p.2) ⁻¹' U := by
    rintro ⟨⟨x,t⟩,z⟩ ⟨_,hz⟩
    change z = 0 at hz
    change F.Ψ x t z ∈ U
    have hi := (F.flow x).left _ t.property 0
    rw [F.fixed x _ t.property] at hi
    rwa [hz,hi]
  obtain ⟨A,B,_,hB,hA,h₀B,hAB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton
      (ho.preimage (Terminal.joint F.Ψ F.continuous_Ψ)) hp
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (hB.mem_nhds (h₀B (mem_singleton _)))
  refine ⟨r/2,half_pos hr,fun p z hz => ?_⟩
  have hzr : ‖z‖ ≤ r := (Kernel.norm_le_radius z).trans (by linarith)
  exact hU (hAB (show (p,z) ∈ A ×ˢ B from
    ⟨hA (mem_univ _),hb (mem_closedBall_zero_iff.mpr hzr)⟩)) p.1

/-- Only continuity of the scalar and of the inverse maps is used in
the trial parameter. -/
theorem plateau_gradient_continuous [FirstCountableTopology X]
    (ha : 0 < α) (hb : α < 1)
    (hu : Continuous (uncurry u)) (hc : ∀ x, HasCompactSupport (u x))
    (hv : ∀ x z, u x z ∈ Icc (0 : ℝ) 1)
    (hp : ∀ᶠ z in 𝓝 (0 : Point), ∀ x, u x z = 1) :
    Continuous fun p : X × Icc (0 : ℝ) T =>
      fderiv ℝ (Local.K α (u p.1 ∘ F.Ψ p.1 p.2)) 0 := by
  obtain ⟨r,hr,h⟩ := F.transported_plateau hp
  apply Recovery.Old.K_derivative_continuous ha hb hr
    (f := fun p : X × Icc (0 : ℝ) T => u p.1 ∘ F.Ψ p.1 p.2)
  · exact hu.comp (continuous_fst.fst.prodMk (Terminal.joint F.Ψ F.continuous_Ψ))
  · exact fun p => (hc p.1).comp_homeomorph ((F.flow p.1).homeomorph p.2.property).symm
  · exact fun p z => hv p.1 _
  · exact h

end Gsqg.Plane.Core.General.Family
