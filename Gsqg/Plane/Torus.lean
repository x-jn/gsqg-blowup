module

public import Gsqg.Plane.Torus.PlacedDensity

/-!
# Local insertion and affine density on the angular torus

`even_placed` confines the perturbation and all spatial limits of
unbounded gradients to a prescribed ball, with joint subcritical Hölder
and Sobolev bounds. The multiplier, lifespan and gradient integral are
the original periodic ones. For general backgrounds only the planar
obstruction changes, through `placed_of_general`.

Finite sets of prescribed coefficients require no extra regularity for
the target in the density theorem. Entire lines can be prescribed exactly
when the retained coefficients are rapidly decreasing.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Torus

theorem even_centered : CenteredStatement true :=
  centered_of_insertion even

theorem even_centered_lines : CenteredLineStatement true :=
  centered_of_lines even_lines

theorem even_density : DensityStatement true :=
  density_of_insertion even

theorem even_centered_density : CenteredDensityStatement true :=
  centered_density even_density

theorem even_line_density : LineDensityStatement true :=
  line_density even_lines

theorem centered_of_general (h : Core.General.Statement) : CenteredStatement false :=
  centered_of_insertion (of_general h)

theorem centered_lines_of_general (h : Core.General.Statement) : CenteredLineStatement false :=
  centered_of_lines (lines_of_general h)

theorem density_of_general (h : Core.General.Statement) : DensityStatement false :=
  density_of_insertion (of_general h)

theorem centered_density_of_general (h : Core.General.Statement) : CenteredDensityStatement false :=
  centered_density (density_of_general h)

theorem line_density_of_general (h : Core.General.Statement) : LineDensityStatement false :=
  line_density (lines_of_general h)

end Gsqg.Plane.Torus
