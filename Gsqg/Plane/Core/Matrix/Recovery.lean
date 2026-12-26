module

public import Gsqg.LaterStretch

/-!
# Matrix estimates from the planar comparison

The physical matrix N is compared to a prediction B. The rate estimate
on N is independent of the rate estimate on B. Both are used to bound
the difference on the terminal time window.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Core.Matrix

open Set MovingFrame LaterStretch

def Rate (T τ L H CA : ℝ) (B : ℝ → Mat) : Prop :=
  ∀ z ∈ interval T τ L H, ∀ w ∈ interval T τ L H,
    ‖B z - B w‖ ≤ PredictionRate.bound CA * H^2 * (L⁻¹)^78 * |z-w|

/-- Conclusions of the physical comparison at one ordinary scale. -/
structure Recovered (T τ L H : ℝ) (N B : ℝ → Mat) : Prop where
  continuous : ContinuousOn N (Icc 0 T)
  trace : ∀ t ∈ Icc 0 T, traceless (N t)
  small : ∀ t ∈ Icc 0 T, FirstStretch.Box (N t - B t) (FirstStretch.error L / 2)
  lip : ∀ z ∈ interval T τ L H, ∀ w ∈ interval T τ L H,
    ‖N z - N w‖ ≤ H^2 * L / 2 * |z-w|

end Gsqg.Plane.Core.Matrix
