module

public import Gsqg.Plane.Torus.Basic

/-!
# Prescribing all lattice modes on finitely many lines
-/

@[expose] public section
noncomputable section

open scoped Real ENNReal

namespace Gsqg.Plane.Torus

/-- The lattice points on a finite union of real frequency lines. -/
def LineGap (F : Finset Mode) (b : Field) : Prop :=
  ∀ k ∈ F, ∀ j : Mode, ∀ t : ℝ,
    ((j.1 : ℝ), (j.2 : ℝ)) = t • ((k.1 : ℝ), (k.2 : ℝ)) → Gsqg.fourier b j = 0

theorem LineGap.gap {F : Finset Mode} {b : Field} (h : LineGap F b) :
    ∀ k ∈ F, Gsqg.fourier b k = 0 := fun k hk => h k hk k 1 (one_smul ℝ _).symm

/-- Simultaneous cancellation at every lattice point on each selected line.
The support, pointwise and Sobolev bounds refer to this same perturbation. -/
def LineStatement (e : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Field, SmoothPeriodic f → Symmetry e f →
    ∀ s : ℝ, s < 1 + α → ∀ ε τ r : ℝ, 0 < ε → 0 < τ → 0 < r → ∀ F : Finset Mode,
      ∃ b : Field, SmoothPeriodic b ∧ Symmetry e b ∧
        (∀ x ∈ cell, r ≤ ‖x‖ → b x = 0) ∧ LineGap F b ∧ (∀ x, ‖b x‖ < ε) ∧
        Summable (Replica.energy s b) ∧ (2 * π)^2 * (∑' k, Replica.energy s b k) < ε^2 ∧
        0 < Gsqg.lifetime α (f+b) ∧ Gsqg.lifetime α (f+b) < ENNReal.ofReal τ

theorem LineStatement.finite {e : Bool} (h : LineStatement e) : Statement e := by
  intro α ha hu f hf hp s hs ε τ r he ht hr F
  obtain ⟨b,hb,hp',hr',hg,_,hq⟩ := h α ha hu f hf hp s hs ε τ r he ht hr F
  exact ⟨b,hb,hp',hr',hg.gap,hq⟩

end Gsqg.Plane.Torus
