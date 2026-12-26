module

public import Gsqg.Plane.RealStrip.GeneralInputsOdd
public import Gsqg.Plane.RealStrip.LateSourceReality

@[expose] public section

/-!
# Reality of the source for the full space of strip data

For fixed parameters, all four input paths vary independently subject
to (H1)–(H4). The regular stream is evaluated on the actual slow graph
and on the graph including the correction. The rough stream uses the
same representative as the transport equation. The two wave profiles
are distinguished from the frozen first harmonic.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralSymmetry
open Set MeasureTheory Filter
open scoped Gsqg.GraphFront
open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves params)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields)
open Gsqg.Plane.RealStrip.GeneralExteriorIdentity (path model real_smooth real)
open Gsqg.Plane.RealStrip.GeneralForcingFamily (assigned)
open ComparisonLateOn (Λ)
open Gsqg.LateSourceLimit (SmallAt)
open Gsqg.Plane.RealStrip.LateSourceLimit (input)
open Gsqg.Plane.RealStrip.LateSourceReality (Laws)
open Gsqg.Plane.RealStrip.LateSourceAssembly (Symmetric)
open Gsqg.Plane.RealStrip.LateSourceRealizes (potential)
open Gsqg.Plane.RealStrip.LateSpectralLimit (Disc)
open Gsqg.LateParameters (Prepared)

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo f U D V N R Z C' A K B lo' : ℝ}
    {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {m n₆ n₇ : ℕ} {b : Clock s lo U f}
    {Y : Datum s → LevelGraph.Point → ℝ}
    {ha : 0 < s.α} {hu : s.α < 1}

/-- The six identities concern the paths on the entire comparison
window, including the constant extensions before the joining time. -/
theorem laws (w : Waves F he b U D V N) (y : Family F m K b Y) (h : Fields s)
    (x : Datum s) : Laws (assigned w y h x) :=
  ⟨RealStrip.GeneralInputsOdd.slow y x,RealStrip.GeneralInputsOdd.varying w x,
    RealStrip.GeneralInputsOdd.tower w x,RealStrip.GeneralInputsOdd.frozen w x,
    real_smooth h b x,real h b x⟩

variable (r : Prepared ha hu hf R s.l f Z C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) (y : Family F m K b Y) (h : Fields s)
    (hd : 8 ≤ s.d) (x : Datum s)

/-- Each correction in the closed ball gives a real source potential
before the horizontal projection. -/
theorem symmetric
    (hsmall : ∀ z : Disc F (params r w x), SmallAt (w.trace x) (assigned w y h x) (input z.val)) :
    ∀ z : Disc F (params r w x),
      Symmetric (params r w x)
        ((potential (params r w x) ha hu hd (w.trace x) (assigned w y h x)).total z.val) := by
  obtain ⟨ρ,hρ,hr,C,hC⟩ := RealStrip.GeneralForcingFamily.analytic w y
    (path b (model h).smooth) (path b (model h))
  have hR : Gsqg.LateSynthesis.radiusOK (params r w x) ρ :=
    ⟨hρ,fun t => hr.trans ((r.radius_lower (w.trace x)).2 t)⟩
  intro z
  exact RealStrip.LateSourceReality.symmetric (F := F) (p := params r w x)
    (h := assigned w y h x) (C := C) (ρ := ρ) he ha hu hd (w.trace x)
    (laws w y h x) z hR (hC x) (hsmall z)

end Gsqg.Plane.RealStrip.GeneralSymmetry
