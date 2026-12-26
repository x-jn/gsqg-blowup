module

public import Gsqg.Plane.Core
public import Gsqg.Plane.Exterior
public import Gsqg.Plane.Insertion.Localized
public import Gsqg.Plane.AffineDensity

/-!
# Finite-time singularities on the plane with central symmetry

The core and the two exterior components are prepared for an entire
parameter family. Failure of a common smooth continuation gives one
datum in that family. No point of breakdown is specified.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane

theorem Insertion.inputs : Insertion.Inputs :=
  Insertion.inputs_of_core_transfer Core.even (fun _ ha hu => Exterior.exists_transfer ha hu)

/-- A nonnegative compact datum with a unique strict, infinitely flat
maximum and an arbitrary prescribed positive maximal lifetime. -/
theorem compact_peak : AStatement := Insertion.A_of_inputs Insertion.inputs

/-- Theorem B with arbitrarily small support and simultaneous Hölder control. -/
theorem local_moments : LocalB true := Insertion.localB_of_inputs Insertion.inputs

/-- Theorem C with simultaneous Hölder control. -/
theorem joint_gap : JointC true := Insertion.jointC_of_inputs Insertion.inputs

theorem moments : BStatement true := local_moments.basic

theorem frequency_gap : CStatement true := joint_gap.basic

theorem dense : DensityStatement true := density_of_frequency true frequency_gap

theorem even : AStatement ∧ BStatement true ∧ CStatement true ∧ DensityStatement true :=
  ⟨compact_peak, moments, frequency_gap, dense⟩

end Gsqg.Plane
