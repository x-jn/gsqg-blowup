module

public import Gsqg.Plane.Core.General.Physical
public import Gsqg.Plane.RealStrip.MainStrip

/-! # The planar core in a moving material frame -/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Core.General

theorem statement : Statement := by
  intro α ha hu K hK
  obtain ⟨k,r,j,a₀,C₂,ψ,t,U,S,P,_,hP,hf,hst⟩ :=
    RealStrip.GeneralStrip.proposition ha hu zero_lt_one
  exact of_strip hK hst

end Gsqg.Plane.Core.General
