module

public import Gsqg.Plane.Core.Input.Read
public import Gsqg.Plane.Core.Packets.Geometry

/-!
# Recovery of the physical clock and normalized L¹ contribution

After amplitude matching, the coefficient in strip coordinates is
the exact time-change speed of the prescribed strip. The spatial
rectangle in the younger source is unchanged by this identification.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace Gsqg.Plane.Core

open MovingFrame
open GeneralInputs (Params)
open StripSpace (Parameters)
open StripSource (region)
open VelocitySplit (mass)

set_option maxRecDepth 8000
set_option maxHeartbeats 500000

theorem amplitude_speed {a : Parameters} {x : a.enlarge.space} {n : ℕ}
    {T : ℝ} {M : ℝ → Mat} {F : Frame T M}
    (ha : a.amplitude x.val (n+1) = StripMap.imageAmplitude a n (F.g T))
    (t : Icc 0 T) :
    a.amplitude x.val (n+1) * (F.δ (a.width n) t)^(-a.α) =
      TimeChange.speed a.α (Scales.H (a.L 0) (n+1)) T F.g t := by
  rw [ha]
  exact Widths.amplitude_identity (l := a.L n) (F.positive _ t.property)
    (F.positive _ (right_mem_Icc.mpr (t.property.1.trans t.property.2)))

namespace InputReads

variable {s : Params} {u : GeneralInputs.Datum s} {M : ℝ → Mat} {b : ℝ → ℝ}
  {F : Frame s.T M} {V : s.I → Point → Point} {θ : s.I → Field}

theorem speed (h : InputReads u M b F V θ) (α H : ℝ) :
    EqOn (TimeChange.speed α H s.T u.frame.g) (TimeChange.speed α H s.T F.g) s.I := by
  intro t ht
  rw [TimeChange.speed,TimeChange.speed,h.length ht,
    h.length (right_mem_Icc.mpr (ht.1.trans ht.2))]

theorem drift (h : InputReads u M b F V θ) :
    EqOn u.frame.drift F.drift s.I := by
  intro t ht
  funext z
  rw [Frame.drift,Frame.drift,h.matrix ht,h.axis ht]

variable {a : Parameters} {x : a.enlarge.space} {n : ℕ} {Ψ : Velocity}

theorem normalized_convolution
    (h : InputReads u M b F V
      (fun t z => (F.δ (a.width n) t)^(-a.α) * rest a x (n+1) (Ψ t (F.A (a.width n) t z))))
    (ha : Box a) (t : s.I) (k : Point → Point) (z : Point) :
    Kernel.convolve k (u.θ t) z =
      (a.amplitude x.val (n+1) * (F.δ (a.width n) t)^(-a.α) *
        (mass x (n+1) / a.amplitude x.val (n+1))) •
          Kernel.convolve k ((region s.γ s.R).indicator
            (fun y => normalized a x n (Ψ t (F.A (a.width n) t y)))) z := by
  rw [h.convolve,Kernel.convolve_eq,Kernel.convolve_eq,← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ region s.γ s.R
  · rw [indicator_of_mem hy,indicator_of_mem hy,smul_smul,ha.scaled_normalized]
  · rw [indicator_of_notMem hy,indicator_of_notMem hy,zero_smul,smul_zero]

end InputReads
end Gsqg.Plane.Core
