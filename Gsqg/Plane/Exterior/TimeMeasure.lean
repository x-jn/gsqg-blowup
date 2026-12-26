module

public import Gsqg.Plane.Local.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Preservation of volume in the Euclidean coordinates of the planar kernel
-/

@[expose] public section

open MeasureTheory

namespace Gsqg.Plane.Exterior

theorem measurePreserving_L : MeasurePreserving Local.L := by
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm _)

theorem measurePreserving_L_symm : MeasurePreserving Local.L.symm := by
  exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- Conjugation by the fixed coordinate map preserves area. -/
theorem measurePreserving_conj {u : Point → Point} (hu : MeasurePreserving u) :
    MeasurePreserving (Local.L ∘ u ∘ Local.L.symm) :=
  measurePreserving_L.comp (hu.comp measurePreserving_L_symm)

end Gsqg.Plane.Exterior
