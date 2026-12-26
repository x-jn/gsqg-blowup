module

public import Gsqg.Plane.Core.General
public import Gsqg.Plane.Insertion.Implications
public import Gsqg.Plane.Local.Infinity
public import Gsqg.Plane.Local.PrescribedPlacement
public import Gsqg.Plane.Torus.Prescribed
public import Gsqg.Plane.Torus

/-!
# Insertion without a symmetry hypothesis

The general strip theorem and the moving material frame discharge the
last geometric input to both insertion constructions. The placement
theorem gives the same perturbation for the lifespan, size, spectrum
or moments, and spatial localization assertions in each alternative.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Gsqg.Plane

/-- Local insertion on the plane at any chosen site. -/
theorem placed : PlacementResult false := placed_of_moving Core.General.statement

/-- Theorem D, in the original quantifiers without any parity constraint. -/
theorem theoremD : DStatement :=
  ⟨placed.localB.basic, placed.jointC.basic, density_of_frequency false placed.jointC.basic⟩

theorem unrestricted_moments : MomentResult false := placed.localB.result

theorem unrestricted_gap : GapResult false := placed.jointC.result

theorem prescribed_all : PrescribedResult false := prescribed_result theoremD.1 theoremD.2.1

theorem density_all : ApproximationResult false := approximation_result theoremD.1 theoremD.2.1

theorem prescribed_placed_even : PrescribedPlacementResult true :=
  placed_even.prescribe

theorem prescribed_placed : PrescribedPlacementResult false :=
  placed.prescribe

/-- A common singular point for all local critical and higher integrals.
This applies to every finite-lifetime planar datum. -/
theorem singular_point (α : ℝ) (ha : 0 < α) (hu : α < 1) (f : Data)
    (θ : ScalarPath) (u : VectorPath) (hm : Maximal α f θ u)
    (T : ℝ) (ht : 0 < T) (he : lifetime α f = ENNReal.ofReal T) :
    IsCompact (Local.singularSet T θ) ∧
      ∃ x ∈ Local.singularSet T θ, ∀ U : Set E, IsOpen U → x ∈ U → ∀ q : ℝ, α ≤ q →
        (∫⁻ t in Ico 0 T, eLpNorm (fun y => ‖fderiv ℝ (θ t) y‖) ⊤ (volume.restrict U) ^ q) = ⊤ := by
  obtain ⟨hc,_,h⟩ := Local.compact_singularSet ha hu ht hm he
  exact ⟨hc,h⟩

namespace Torus

theorem placed : PlacedStatement false := placed_of_general Core.General.statement

theorem density_all : PlacedDensityStatement false :=
  placed_density_of_general Core.General.statement

theorem centered_lines : CenteredLineStatement false :=
  centered_lines_of_general Core.General.statement

theorem prescribed_placed_even : PrescribedStatement true :=
  prescribed_of_placed even_placed

theorem prescribed_placed : PrescribedStatement false :=
  prescribed_of_placed placed

end Torus
end Gsqg.Plane
