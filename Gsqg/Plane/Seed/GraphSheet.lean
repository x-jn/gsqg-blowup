module

public import Gsqg.SlowProfile
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smooth joint evaluation of a family of vertical jets

At the edge of either band we use the relative derivative on that
band. Each differentiation in the vertical parameter consumes one
component of the jet; the other directions differentiate the family.
-/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff

namespace Gsqg.Plane.Seed.Reference

open VerticalJet SlowProfile

theorem smooth_sheet {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {E : Set ℝ} [CompactSpace E] {m n j : ℕ}
    {S : Set X} {F : X → Jet E m} (hE : LocalPieces E)
    (hu : UniqueDiffOn ℝ E) (hs : UniqueDiffOn ℝ S)
    (hj : j+n ≤ m) (hF : ContDiffOn ℝ n F S) :
    ContDiffOn ℝ n (sheet j F) (S ×ˢ E) := by
  induction n generalizing j F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact sheet_cont hF.continuousOn j
  | succ n ih =>
    let D := fderivWithin ℝ F S
    have hD : ContDiffOn ℝ n D S := hF.fderivWithin hs (by simp)
    have ha : ContDiffOn ℝ n (differential F j D) (S ×ˢ E) := by
      rw [contDiffOn_clm_apply]
      intro v
      have h₁ := ih (j := j) (by omega) (hD.clm_apply (contDiffOn_const (c := v.1)))
      have h₂ := ih (j := j+1) (by omega) (hF.of_le (by simp))
      exact h₁.add (h₂.mul contDiffOn_const)
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (hs.prod hu)]
    exact ⟨by simp,_,ha,sheet_has hE (by omega) hF.continuousOn
      (fun x hx => (hF.differentiableOn (by simp) x hx).hasFDerivWithinAt)⟩

end Gsqg.Plane.Seed.Reference
