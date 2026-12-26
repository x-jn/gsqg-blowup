module

public import Gsqg.LateSourceScale

@[expose] public section

/-! # Physical reality of the integrable part of the late source -/

noncomputable section
open scoped ComplexConjugate
namespace Gsqg.Plane.RealStrip.LateSourceAssembly
open Weighted (Front)
open LateSpace (Params)

variable {F : Front} {p : Params}

/-- Reality holds at each physical point, without a relation between
opposite horizontal positions or the two vertical bands. -/
def Symmetric (p : Params) (U : Gsqg.LateSourceScale.Field F p) : Prop :=
  ∀ t x y, conj (U t x y) = U t x y

theorem Symmetric.add {U V : Gsqg.LateSourceScale.Field F p}
    (h : Symmetric p U) (g : Symmetric p V) : Symmetric p (U+V) := by
  intro t x y
  simp only [Pi.add_apply, map_add, h t x y, g t x y]

end Gsqg.Plane.RealStrip.LateSourceAssembly
