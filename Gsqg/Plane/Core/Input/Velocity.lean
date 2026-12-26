module

public import Gsqg.Plane.Core.Input.Identity
public import Gsqg.ComparisonAssembly
public import Gsqg.GevreyBump

/-!
# Assigned velocity in the planar comparison

The three terms are evaluated exactly as in the ordinary strip
equation, with a harmless extension in time. The comparison uses the
physical frame and the unprojected field only on the closed square.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Real

namespace Gsqg.Plane.Core

open MovingFrame
open GeneralInputs (Params Valid)
open StripSpace (Parameters)
open StripSource (region)
open StripProjection (coord decode)
open Compactness (box rep_of_mem)
open VelocitySplit (mass)

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {s : Params} {u : GeneralInputs.Datum s} {M : ℝ → Mat} {b : ℝ → ℝ}
  {F : Frame s.T M} {V : s.I → Point → Point} {θ : s.I → Field}

def stripSelf (u : GeneralInputs.Datum s) (W : Path) : Velocity :=
  fun t z => TimeChange.speed s.α s.H s.T u.frame.g t •
    Kernel.convolve (VelocityPhysical.cutoff s.α GevreyBump.ρ s.d) (W t) z

def stripExternal (u : GeneralInputs.Datum s) (t : s.I) (z : Point) : Point :=
  coord (u.p t) [] z + Kernel.convolve (HeatAnalytic.plane s.α) (u.θ t) z

open Classical in
def stripVelocity (u : GeneralInputs.Datum s) (W : Path) : Velocity :=
  fun t z => if ht : t ∈ s.I then stripExternal u ⟨t,ht⟩ z + stripSelf u W t z else 0

theorem stripVelocity_at (u : GeneralInputs.Datum s) (W : Path) (t : s.I) (z : Point) :
    stripVelocity u W t z = stripExternal u t z + stripSelf u W t z := by
  rw [stripVelocity,dite_eq_left t.property]

namespace InputReads

theorem residual_eq (h : InputReads u M b F V θ) (w : ℝ) (v : Velocity) :
    EqOn (u.frame.residual w v) (F.residual w v) s.I := by
  intro t ht
  funext z
  rw [Frame.residual,Frame.residual,h.B w ht,h.A w ht,h.matrix ht]

theorem assigned (h : InputReads u M b F V θ) (W : Path) (t : s.I)
    (z : Point) (hz : z ∈ box s.R) :
    stripVelocity u W t z = V t z +
      Kernel.convolve (HeatAnalytic.plane s.α) ((region s.γ s.R).indicator (θ t)) z +
      TimeChange.speed s.α s.H s.T F.g t •
        Kernel.convolve (VelocityPhysical.cutoff s.α GevreyBump.ρ s.d) (W t) z := by
  rw [stripVelocity_at,stripExternal,stripSelf,h.field t hz,h.convolve,h.speed _ _ t.property]

/-- Both normalized and unnormalized formulas are useful. In the
normalized version the relative mass is explicit in the rough term. -/
theorem assigned_normalized {a : Parameters} {x : a.enlarge.space} {n : ℕ} {Ψ : Velocity}
    (h : InputReads u M b F V
      (fun t z => (F.δ (a.width n) t)^(-a.α) * rest a x (n+1) (Ψ t (F.A (a.width n) t z))))
    (ha : Box a) (W : Path) (t : s.I) (z : Point) (hz : z ∈ box s.R) :
    stripVelocity u W t z = V t z +
      (a.amplitude x.val (n+1) * (F.δ (a.width n) t)^(-a.α) *
        (mass x (n+1) / a.amplitude x.val (n+1))) •
          Kernel.convolve (HeatAnalytic.plane s.α) ((region s.γ s.R).indicator
            (fun y => normalized a x n (Ψ t (F.A (a.width n) t y)))) z +
      TimeChange.speed s.α s.H s.T F.g t •
        Kernel.convolve (VelocityPhysical.cutoff s.α GevreyBump.ρ s.d) (W t) z := by
  rw [stripVelocity_at,stripExternal,stripSelf,h.field t hz,
    h.normalized_convolution ha,h.speed _ _ t.property]

end InputReads

theorem stripSelf_continuous (hs : Valid s) (u : GeneralInputs.Datum s) {W : Path}
    (hw : ContinuousOn W.uncurry (s.I ×ˢ (univ : Set Point)))
    (hb : ∀ r ∈ s.I, ∀ z, W r z ∈ Icc (0:ℝ) 1) :
    Continuous fun p : s.I × Point => stripSelf u W p.1 p.2 := by
  have hc := GevreyBump.cutoff
  have hki : Integrable (VelocityPhysical.cutoff s.α GevreyBump.ρ s.d) :=
    Kernel.velocity_integrable s.α _ hs.alpha hs.upper (hc.smooth.of_le (by simp))
      (fun _ hr => hc.support _ hr.le) (inv_pos.mpr s.d_pos)
  have hwt : Continuous (fun q : s.I × Point => W q.1 q.2) :=
    hw.comp_continuous (continuous_fst.subtypeVal.prodMk continuous_snd)
      (fun p => ⟨p.1.property,trivial⟩)
  have hv := ComparisonField.smooth_cont (W := fun t : s.I => W t)
    hki hwt (fun t => hb t t.property)
  have hsp : ContinuousOn (TimeChange.speed s.α s.H s.T u.frame.g) s.I :=
    fun r hr => (TimeChange.speed_derivative s.α _
      (u.frame.positive _ (right_mem_Icc.mpr hs.time.le)) (u.frame.positive r hr)
      (χ := fun r => chi (u.M r) (u.frame.e r)) (u.frame.dg r hr)).continuousWithinAt
  exact ((continuousOn_iff_continuous_domRestrict.mp hsp).comp continuous_fst).smul hv

theorem stripField_continuous (u : GeneralInputs.Datum s) :
    Continuous fun p : s.I × box s.R => coord (u.p p.1) [] p.2 := by
  have h : Continuous fun p : s.I × box s.R => (u.p p.1).val [] p.2 :=
    ((continuous_apply []).comp (u.p.continuous.comp continuous_fst).subtypeVal).eval
      continuous_snd
  exact (decode.continuous.comp h).congr fun p => by rw [coord,rep_of_mem _ p.2.property]; rfl

end Gsqg.Plane.Core
