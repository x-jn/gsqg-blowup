module

public import Gsqg.GeneralInputs
public import Gsqg.StripSource

/-!
# Truncating a physical source in strip coordinates

Use the same fixed rectangle for all parameters. No pointwise regularity
along the boundary is required after truncation.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Real

namespace Gsqg.Plane.Core

open GeneralInputs (Params)
open ExteriorGaussian (Rough Source)
open StripSource (region region_compact region_symm truncated_ae truncated_continuous)

variable {s : Params} {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  [LocallyCompactSpace X]

theorem source_lift {θ : X → Field} (hc : Continuous (Function.uncurry θ))
    (he : ∀ x y, θ x (-y) = θ x y) (hb : ∀ x y, |θ x y| ≤ exp (-(s.c₁*s.L))) :
    ∃ q : C(X,Source), (∀ x, q x =ᵐ[volume] (region s.γ s.R).indicator (θ x)) ∧
      (∀ x, Rough s.R s.γ s.c₁ s.L (q x)) ∧
      ∀ x, ∀ᵐ y ∂volume, q x (-y) = q x y := by
  let q : C(X,Source) := ⟨_,truncated_continuous (region_compact s.γ s.R) hc volume⟩
  have hq (x : X) : q x =ᵐ[volume] (region s.γ s.R).indicator (θ x) :=
    truncated_ae (region_compact s.γ s.R) hc volume x
  refine ⟨q,hq,fun x => ⟨?_,?_⟩,fun x => ?_⟩
  · filter_upwards [hq x] with y hy
    rw [hy]
    by_cases h : y ∈ region s.γ s.R
    · rw [indicator_of_mem h]
      exact hb x y
    · rw [indicator_of_notMem h,abs_zero]
      exact (exp_pos _).le
  · filter_upwards [hq x] with y hy
    intro hn
    by_contra h
    exact hn (hy.trans (indicator_of_notMem h _))
  · have hp : MeasurePreserving Neg.neg (volume : Measure Point) volume := by
      rw [Measure.volume_eq_prod]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
        (Measure.measurePreserving_neg (volume : Measure ℝ))
    filter_upwards [hq x,hp.quasiMeasurePreserving.ae (hq x)] with y hy hy'
    rw [hy,hy']
    by_cases h : y ∈ region s.γ s.R <;> simp [region_symm,h,he]

end Gsqg.Plane.Core
