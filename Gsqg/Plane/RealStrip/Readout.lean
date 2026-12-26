module

public import Gsqg.Plane.RealStrip.Input
public import Gsqg.Plane.RealStrip.Offset
public import Gsqg.LevelVelocity

@[expose] public section

/-! # Velocity and matrix evaluated at the prescribed path -/

noncomputable section
namespace Gsqg.Plane.RealStrip

open GeneralInputs (Params)
open GevreyBump (ρ)
open LevelVelocity (Kd)
open StripTimes (epsilon)

variable {T l : ℝ}

def sampleValue (α d : ℝ) (W : Path) (a : Offset T l) (t : ℝ) : Point :=
  Kd ρ α d (W t) (Compactness.rep a.val t)

def sampleMatrix (α d : ℝ) (W : Path) (a : Offset T l) (t : ℝ) : Point →L[ℝ] Point :=
  fderiv ℝ (Kd ρ α d (W t)) (Compactness.rep a.val t)

structure Readout (s : Params) (D : ℝ) (W : Datum s → Path) : Prop where
  joint : Continuous (fun v : (Datum s × Offset s.T s.l) × s.I =>
    sampleValue s.α s.d (W v.1.1) v.1.2 v.2)
  matrix : Continuous (fun v : (Datum s × Offset s.T s.l) × s.I =>
    sampleMatrix s.α s.d (W v.1.1) v.1.2 v.2)
  remainder : ∀ (x : Datum s) (a : Offset s.T s.l) (t : s.I),
    ‖sampleValue s.α s.d (W x) a t - sampleMatrix s.α s.d (W x) a t (a.val t)‖ ≤
      epsilon s.l ^ (5/4:ℝ) + D * ‖a.val t‖^2

end Gsqg.Plane.RealStrip
