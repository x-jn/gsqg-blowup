module

public import Gsqg.Plane.Core.General.Input.Read
public import Gsqg.GeneralEarly
public import Gsqg.ComparisonAssembly
public import Gsqg.GevreyBump

/-!
# The assigned field in the translated real coordinates

The three terms are evaluated exactly as in the ordinary strip
equation, with a harmless extension in time. The comparison uses the
physical frame and the unprojected field only on the closed square.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Real

namespace Gsqg.Plane.Core.General

open MovingFrame
open GeneralInputs (Params Valid)
open StripSource (region)
open RealStrip (coord)
open StripProjection (decode)
open Compactness (box rep_of_mem)

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {s : Params} {u : RealStrip.Datum s} {M : ℝ → Mat} {b : ℝ → ℝ}
  {F : Frame s.T M} {V : s.I → Point → Point} {θ : s.I → Field}

def stripSelf (u : RealStrip.Datum s) (W : Path) : Velocity :=
  fun t z => TimeChange.speed s.α s.H s.T u.frame.g t •
    Kernel.convolve (VelocityPhysical.cutoff s.α GevreyBump.ρ s.d) (W t) z

def stripExternal (u : RealStrip.Datum s) (t : s.I) (z : Point) : Point :=
  coord (u.p t) [] z + Kernel.convolve (HeatAnalytic.plane s.α) (u.θ t) z

open Classical in
def stripVelocity (u : RealStrip.Datum s) (W : Path) : Velocity :=
  fun t z => if ht : t ∈ s.I then stripExternal u ⟨t,ht⟩ z + stripSelf u W t z else 0

theorem stripVelocity_at (u : RealStrip.Datum s) (W : Path) (t : s.I) (z : Point) :
    stripVelocity u W t z = stripExternal u t z + stripSelf u W t z := by
  rw [stripVelocity,dite_eq_left t.property]

theorem stripVelocity_general (u : RealStrip.Datum s) (W : Path) (t : s.I) (z : Point) :
    stripVelocity u W t z = GeneralEarly.assigned u.frame s.α s.CM s.l s.Hp
      (fun r => RealStrip.coord (u.p r) []) u.θ W t z :=
  stripVelocity_at u W t z

namespace InputReads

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

/-- The unprojected H3 input has the same actual derivative tower even
on the edges of the closed box. No extension off the box is used. -/
theorem derivatives (h : InputReads u M b F V θ) (t : s.I) (w : List (Fin 2)) :
    EqOn (StripProjection.within s.R w (V t))
      (coord (u.p t) (w.map StripProjection.axis)) (box s.R) := by
  induction w with
  | nil => exact (h.field t).symm
  | cons i w ih =>
    intro y hy
    simp only [StripProjection.within,List.map_cons,fderivWithin_congr ih (ih hy),
      RealStrip.coord_derivative s.R_pos (u.p t) _ y hy]
    fin_cases i <;> simp [StripProjection.axis]

/-- Two choices of jets and L¹ representatives yield the same datum. -/
theorem unique {u' : RealStrip.Datum s} (h : InputReads u M b F V θ)
    (h' : InputReads u' M b F V θ) : u = u' := by
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · apply ContinuousMap.ext
    intro t
    exact (rep_of_mem u.val.1 t.property).symm.trans
      (((h.matrix.trans h'.matrix.symm) t.property).trans (rep_of_mem u'.val.1 t.property))
  · apply ContinuousMap.ext
    intro t
    exact (rep_of_mem u.val.2.1 t.property).symm.trans
      (((h.reference.trans h'.reference.symm) t.property).trans
        (rep_of_mem u'.val.2.1 t.property))
  · exact ContinuousMap.ext fun t =>
      RealStrip.coord_injective s.R_pos ((h.field t).trans (h'.field t).symm)
  · exact ContinuousMap.ext fun t => Lp.ext ((h.source t).trans (h'.source t).symm)

end InputReads

theorem stripSelf_continuous (hs : Valid s) (u : RealStrip.Datum s) {W : Path}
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

theorem stripField_continuous (u : RealStrip.Datum s) :
    Continuous fun p : s.I × box s.R => coord (u.p p.1) [] p.2 := by
  have h : Continuous fun p : s.I × box s.R => (u.p p.1).val [] p.2 :=
    ((continuous_apply []).comp (u.p.continuous.comp continuous_fst).subtypeVal).eval
      continuous_snd
  exact (decode.continuous.comp h).congr fun p => by rw [coord,rep_of_mem _ p.2.property]; rfl

end Gsqg.Plane.Core.General
