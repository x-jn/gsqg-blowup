module

public import Gsqg.Plane.Torus.ChartBasic
public import Gsqg.Plane.Torus.ChartFourier

/-!
# Passing planar Fourier constraints through the periodic chart

All frequencies here are angular. Multiplication of the profile by a
constant amplitude preserves the zero coefficients below.
-/

@[expose] public section
noncomputable section

open scoped Real

namespace Gsqg.Plane.Torus

open Local

variable {S δ : ℝ} {q : Data}

theorem lift_fourier_eq (hS : 0 < S) (hd : 0 < δ) (hb : δ * S < 1)
    (hq : ∀ y : E, S < ‖y‖ → q y = 0) (k : Mode) :
    Gsqg.fourier (lift δ q) k = ((2 * π) ^ 2)⁻¹ •
      (δ ^ 2 • Plane.fourier q (δ • L ((k.1 : ℝ), (k.2 : ℝ)))) :=
  chart_fourier_eq hS hd hb hq (lift_cell hS hd hb hq) k

theorem lift_fourier (hS : 0 < S) (hd : 0 < δ) (hb : δ * S < 1)
    (hq : ∀ y : E, S < ‖y‖ → q y = 0) (k : Mode)
    (hz : Plane.fourier q (δ • L ((k.1 : ℝ), (k.2 : ℝ))) = 0) :
    Gsqg.fourier (lift δ q) k = 0 :=
  chart_fourier hS hd hb hq (lift_cell hS hd hb hq) k hz

end Gsqg.Plane.Torus
