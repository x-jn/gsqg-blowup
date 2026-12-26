module

public import Gsqg.Main
public import Gsqg.Plane

/-!
# Solution for the periodic and whole-plane theorems

The public import makes the original theorems available under their
original names. These checks also spell out the outer quantifiers.
-/

public section

example : ∀ α : ℝ, 0 < α → α < 1 →
    ∃ (f : Gsqg.Field) (T : ℝ), Gsqg.BlowupAt α T f :=
  Gsqg.main

example : ∀ α : ℝ, 0 < α → α < 1 →
    ∀ T : ℝ, 0 < T → ∃ f : Gsqg.Field, Gsqg.BlowupAt α T f :=
  Gsqg.prescribed

example : Gsqg.Plane.AStatement := Gsqg.Plane.compact_peak
example : Gsqg.Plane.BStatement true := Gsqg.Plane.moments
example : Gsqg.Plane.CStatement true := Gsqg.Plane.frequency_gap
example : Gsqg.Plane.DensityStatement true := Gsqg.Plane.dense
example : Gsqg.Plane.LocalB true := Gsqg.Plane.local_moments
example : Gsqg.Plane.JointC true := Gsqg.Plane.joint_gap
example : Gsqg.Replica.Statement := Gsqg.Replica.small

example : Gsqg.Plane.RegularityResult := Gsqg.Plane.regularity
example : Gsqg.Plane.PeakResult := Gsqg.Plane.theoremA
example : Gsqg.Plane.MomentResult true := Gsqg.Plane.theoremB
example : Gsqg.Plane.GapResult true := Gsqg.Plane.theoremC
example : Gsqg.Plane.PrescribedResult true := Gsqg.Plane.prescribed_even
example : Gsqg.Plane.ApproximationResult true := Gsqg.Plane.density_even

example : Gsqg.Plane.DStatement := Gsqg.Plane.theoremD
example : Gsqg.Plane.MomentResult false := Gsqg.Plane.unrestricted_moments
example : Gsqg.Plane.GapResult false := Gsqg.Plane.unrestricted_gap
example : Gsqg.Plane.PrescribedResult false := Gsqg.Plane.prescribed_all
example : Gsqg.Plane.ApproximationResult false := Gsqg.Plane.density_all
example : Gsqg.Plane.LocalPeakResult := Gsqg.Plane.placed_peak
example : Gsqg.Plane.PlacementResult true := Gsqg.Plane.placed_even
example : Gsqg.Plane.PlacementResult false := Gsqg.Plane.placed
example : Gsqg.Plane.Torus.PlacedStatement true := Gsqg.Plane.Torus.even_placed
example : Gsqg.Plane.Torus.PlacedStatement false := Gsqg.Plane.Torus.placed
example : Gsqg.Plane.Torus.PlacedDensityStatement true := Gsqg.Plane.Torus.even_placed_density
example : Gsqg.Plane.Torus.PlacedDensityStatement false := Gsqg.Plane.Torus.density_all
example : Gsqg.Plane.PrescribedPlacementResult true := Gsqg.Plane.prescribed_placed_even
example : Gsqg.Plane.PrescribedPlacementResult false := Gsqg.Plane.prescribed_placed
example : Gsqg.Plane.Torus.PrescribedStatement true := Gsqg.Plane.Torus.prescribed_placed_even
example : Gsqg.Plane.Torus.PrescribedStatement false := Gsqg.Plane.Torus.prescribed_placed
