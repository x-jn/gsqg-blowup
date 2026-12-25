module

public import Gsqg.GeneralInputsOdd
public import Gsqg.GeneralForcingFamily
public import Gsqg.GeneralExteriorIdentity
public import Gsqg.LateSourceBridge
public import Gsqg.LateSourceReality

@[expose] public section

/-!
# Symmetry of the source on the full space of strip data

For fixed parameters, all four input paths vary independently subject
to (H1)–(H4). The regular stream is evaluated on the actual slow graph
and on the graph including the correction. The rough stream uses the
same representative as the transport equation. The two wave profiles
are distinguished from the frozen first harmonic.
-/

noncomputable section
namespace Gsqg.GeneralSymmetry
open Set MeasureTheory Filter
open scoped Gsqg.GraphFront
open Weighted (Front)
open GeneralInputs (Params)
open GeneralClock (Clock)
open GeneralWaves (Waves params)
open GeneralSlowPath (Family)
open GeneralExterior (Fields)
open GeneralExteriorIdentity (path model even_smooth even)
open GeneralForcingFamily (assigned)
open ComparisonLateOn (Λ)
open LateSourceLimit (SmallAt input)
open LateSourceReality (Laws)
open LateSourceAssembly (Symmetric)
open LateSourceBridge (fields)
open LateSpectralLimit (Disc)
open LateParameters (Prepared)

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo f U D V N R Z C' A K B lo' : ℝ}
    {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {m n₆ n₇ : ℕ} {b : Clock s lo U f}
    {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}
    {ha : 0 < s.α} {hu : s.α < 1}

/-- The six identities concern the paths on the entire comparison
window, including the constant extensions before the joining time. -/
theorem laws (w : Waves F he b U D V N) (y : Family F m K b Y) (h : Fields s)
    (x : GeneralInputs.Datum s) : Laws (assigned w y h x) :=
  ⟨GeneralInputsOdd.slow y x,GeneralInputsOdd.varying w x,
    GeneralInputsOdd.tower w x,GeneralInputsOdd.frozen w x,
    even_smooth h b x,even h b x⟩

variable (r : Prepared ha hu hf R s.l f Z C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) (y : Family F m K b Y) (h : Fields s)
    (hd : 8 ≤ s.d) (x : GeneralInputs.Datum s)

/-- Each correction in the same closed ball gives a real, centrally
even source potential before the horizontal projection. -/
theorem symmetric
    (hsmall : ∀ z : Disc F (params r w x), SmallAt (w.trace x) (assigned w y h x) (input z.val)) :
    ∀ z : Disc F (params r w x),
      Symmetric (params r w x) ((fields r (w.trace x) hd (assigned w y h x)).total z.val) := by
  obtain ⟨ρ,hρ,hr,C,hC⟩ := GeneralForcingFamily.analytic w y
    (path b (model h).smooth) (path b (model h))
  have hR : LateSynthesis.radiusOK (params r w x) ρ :=
    ⟨hρ,fun t => hr.trans ((r.radius_lower (w.trace x)).2 t)⟩
  intro z
  exact LateSourceReality.symmetric (F := F) (p := params r w x)
    (h := assigned w y h x) (C := C) (ρ := ρ) he ha hu hd (w.trace x)
    (laws w y h x) z hR (hC x) (hsmall z)

end Gsqg.GeneralSymmetry
