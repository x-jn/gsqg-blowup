module

public import Gsqg.Plane.Tests.Basic
public import Gsqg.Plane.Moments
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Simultaneous moments and local analytic equations
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Gsqg.Plane.Tests

variable {ι : Type} {φ : ι → E → ℝ} {g : Data}

abbrev Degrees (m : ℕ) :=
  {k : Fin (m+1) × Fin (m+1) // k.1.val + k.2.val ≤ m}

/-- Adjoin exactly the monomials through total order m. -/
def withMoments (m : ℕ) (φ : ι → E → ℝ) : ι ⊕ Degrees m → E → ℝ :=
  Sum.elim φ fun k => monomial (k.val.1.val,k.val.2.val)

theorem analytic_withMoments (m : ℕ) (h : ∀ i, AnalyticAt ℝ (φ i) 0) :
    ∀ i, AnalyticAt ℝ (withMoments m φ i) 0 := by
  rintro (i | k)
  · exact h i
  · have hp (j : Fin 2) : AnalyticAt ℝ (fun x : E => x j) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).analyticAt 0
    exact ((hp 0).pow k.val.1.val).mul ((hp 1).pow k.val.2.val)

theorem vanishes_withMoments (m : ℕ) :
    Vanishes (withMoments m φ) g ↔ Vanishes φ g ∧ Moments m g := by
  constructor
  · intro h
    refine ⟨fun i => h (.inl i),?_⟩
    rintro ⟨i,j⟩ hij
    change i + j ≤ m at hij
    exact h (.inr ⟨(⟨i,by omega⟩,⟨j,by omega⟩),hij⟩)
  · rintro ⟨hφ,hm⟩ (i | k)
    · exact hφ i
    · exact hm (k.val.1.val,k.val.2.val) k.property

theorem analytic_translate {a : E} (h : ∀ i, AnalyticAt ℝ (φ i) a) :
    ∀ i, AnalyticAt ℝ (fun x => φ i (x+a)) 0 := by
  have ht : AnalyticAt ℝ (fun x : E => x+a) 0 := analyticAt_id.add analyticAt_const
  exact fun i => (h i).comp_of_eq ht (zero_add _)

theorem Vanishes.translate {a : E}
    (h : Vanishes (fun i x => φ i (x+a)) g) :
    Vanishes φ (MomentCorrection.shift a g) := by
  intro i
  let F : E → ℝ := fun x => φ i (x+a) * g x
  have he : (fun x => φ i x * MomentCorrection.shift a g x) = fun x => F (x + -a) := by
    funext x
    simp only [F, add_assoc, neg_add_cancel, add_zero]
    rfl
  rw [he]
  exact ⟨(measurePreserving_add_right volume (-a)).integrable_comp_of_integrable (h i).1,
    (integral_add_right_eq_self F (-a)).trans (h i).2⟩

end Gsqg.Plane.Tests
