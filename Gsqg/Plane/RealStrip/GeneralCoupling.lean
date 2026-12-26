module

public import Gsqg.GeneralCoupling
public import Gsqg.Plane.RealStrip.GeneralSlowPath
public import Gsqg.Plane.RealStrip.GeneralWaves
public import Gsqg.Plane.RealStrip.SourceCouplingSlow

@[expose] public section

/-!
# Coupling a real slow path to the two wave windows

The slow input depends on the full H3 path and has no integer atoms.
The tail depends only on the matrix and the reference shear, so the
price of the same frozen series transfers from the common clock.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralCoupling
open Set MeasureTheory Filter
open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves strip params)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.ComparisonSourceScale (Data)
open Gsqg.ComparisonLateOn (Λ time_eq)
open TimeChange (freq physical)
open SlowFixedContinuous (retime)
open StripWaveTail (coeff)
open WaveAssembly (seed)
open Gsqg.SourceShearWindows (inverseClock)
open Gsqg.SourceCouplingSlow (path loss)
open Gsqg.SourceCouplingInputs (Stage Packet FieldPath)

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo f U D V N R Z C' B K : ℝ}
    {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {m n₆ n₇ k : ℕ} {b : Clock s lo U f}
    {Y : Datum s → LevelGraph.Point → ℝ}

abbrev slow (y : Family F m K b Y) (x : Datum s) : FieldPath F :=
  path F (show 1 ≤ m+2 by omega) (y.u x)
    (inverseClock (retime (y.p x)) (b.joining x) (rate x))

theorem slow_int (y : Family F m K b Y) (x : Datum s) (t : ℝ) (j : ℤ) :
    slow y x t j = 0 := Gsqg.SourceCouplingSlow.path_int _ _ _

variable (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
    lo B s.CM n₆ n₇ k)
    (w : Waves F he b U D V N) (y : Family F m K b Y) (x : Datum s)

/-- The clock used by the solution of the slow equation, including the
terminal endpoint and the junction, is the one in the source estimates. -/
theorem stage :
    Stage (params A.prepared w x) (w.trace x).κ (slow y x)
      (w.z x) (coeff w.tower) (seed w.g 1)
      f (loss lo) U V D N (Λ s.α) s.l := by
  let p := retime (y.p x)
  let j := strip b x
  have hc := (b.join x).late
  have hd : 0 ≤ b.joining x := (b.join x).start.le
  have heq (t : p.I) : p.scale t = freq f p.T x.frame.g t :=
    ((y.witness x).scale t t.property).1
  have hT : 0 ≤ FirstScale.duration s.c₀ f s.L := A.prepared.pos.le.trans_eq (time_eq _ _ _)
  obtain ⟨ht,hs⟩ := Gsqg.SourceShearWindows.physical_frequency (p₀ := p) hc hd hT heq
  have hfinal : p.scale p.T = f := by
    have h₀ := hc.coefficients.final
    rw [Function.comp_apply,hc.rescale.final] at h₀
    exact (heq ⟨_,p.time_pos.le,le_rfl⟩).trans h₀
  have hk (r : ℝ) (hr : r ∈ Icc j.start 0) :
      j.κ r = p.scale (inverseClock p (b.joining x) (rate x) r) := by
    have h := hc.rescale.back hr
    rw [heq,inverseClock,SlowStrip.Scales.clamp,projIcc_of_mem _ (show
      physical (b.joining x) p.T (rate x) r ∈ p.I from ⟨hd.trans h.1,h.2⟩)]
    rfl
  refine RealStrip.SourceCouplingSlow.stage (by omega) (y.witness x).result w.lower A.frequency.1
    hfinal ht hk (fun r hr => (hs r hr).trans_eq (hk r hr).symm) le_rfl
    (w.mode x).continuous w.frozen.tail.major ?_ A.prices.mode
    (Gsqg.LateAssignedTransport.rate_eq _ _) rfl
  change StripWaveAssembly.SourceReady j.start (Gsqg.LateParameters.T s.l f s.c₀)
    s.Q s.L f (Λ s.α) U D V N (StripTimes.epsilon s.l) j.κ (w.z x)
    (seed w.g 1) (coeff w.tower)
  rw [time_eq]
  exact w.ready x

/-- In this packet the slow cost is uniform on the entire interval.
Both wave pieces have distinct early and late budgets. -/
def packet : Packet (params A.prepared w x) (w.trace x).κ (slow y x)
    (w.z x) (coeff w.tower) f (loss lo) U V N :=
  Gsqg.SourceCouplingInputs.packet rfl (Gsqg.LateClock.physical A.prepared (w.trace x))
    (stage A w y x)

/-- The common scale also pays for the two tail terms. In particular
the cutoff exponent is CM itself. -/
theorem paid : ∃ hd : 8 ≤ s.d, SourceTailInitial.Paid hd (w.trace x).κ
    w.tower (params A.prepared w x) (w.z x) :=
  Gsqg.GeneralCoupling.paid A w.original (x.base b.valid)

end Gsqg.Plane.RealStrip.GeneralCoupling
