module

public import Gsqg.Plane.Core.General.Conjoin
public import Gsqg.Plane.Core.General.Kinematics
public import Gsqg.Plane.Recovery.General

/-!
# The real strip implies the material-frame core

The recovery theorem supplies the comparison estimates on the same
closed amplitude set on which the four data paths are constructed.
The only profile selection in this implication is the real strip at
the given exponent.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Core.General

theorem of_strip {α K k r j a₀ C₂ ψ t U : ℝ} {ha : 0 < α} {hu : α < 1}
    {S : UniformSelection.Selection ha hu k r j a₀ C₂ ψ t U}
    {P : Weighted.Front} {hP : P.ε ≤ ψ} {hf : CriticalBand.Thin α P}
    (hK : 1 ≤ K) (hst : RealStrip.GeneralStrip.Statement S P hP hf) :
    Nonempty (Bundle α K) :=
  of_moving hK
    (fun {_ _} hγ hγ' hκ => Recovery.Offset.eventually_ready ha hu hγ hγ' hκ) hst

end Gsqg.Plane.Core.General
