module

public import Gsqg.GeneralShearFamily
public import Gsqg.Plane.RealStrip.GeneralSlowBridge
public import Gsqg.Plane.RealStrip.GeneralForcingFamily
public import Gsqg.Plane.RealStrip.LateSpectralLimit.Space

@[expose] public section

/-!
# Common shear clock on the full space of real data

The background and transverse shears are exactly the shears of the
common wave clock. The slow density and the real correction use a
constant extension with this same joining time.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralShearFamily

open Set Filter MeasureTheory
open scoped Topology Gsqg.GraphFront
open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves params)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.ComparisonLateOn (Λ)
open Mixed (mixed)
open Gsqg.EarlySpectral (Scale)
open Gsqg.LateShearProfiles (row)
open Gsqg.GeneralShearFamily (row_extends)
open Gsqg.LateShearLimit (Extends joined)
open Gsqg.LateSpectralInput (join)
open Gsqg.LateExteriorLimit (project)
open Gsqg.Plane.RealStrip.LateSpectralLimit (embed)

set_option maxRecDepth 15000
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo hi f U D V N R Z C' B K A lo' : ℝ}
    {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {m n₆ n₇ : ℕ} {b : Clock s lo hi f}
    {Y : Datum s → LevelGraph.Point → ℝ}
    {ha : 0 < s.α} {hu : s.α < 1}

/-- This physical shear is normalized by the true clock speed. -/
def actual (b : Clock s lo hi f) (x : Datum s) :=
  SourceShear.shear (b.joining x) s.T (rate x) (TimeChange.transverse x.frame)

abbrev bhat (b : Clock s lo hi f) (x : Datum s) : C(Scale s.Q,ℝ) :=
  RealStrip.GeneralForcingFamily.bhat b x

theorem bhat_continuous (b : Clock s lo hi f) : Continuous (bhat b) :=
  RealStrip.GeneralForcingFamily.bhat_continuous b

variable (r : Gsqg.LateParameters.Prepared ha hu hf R s.l f Z C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) (y : Family F m K b Y) (x : Datum s)

theorem background (t : Icc (params r w x).a 0) :
    LateSymbolLimit.background (w.trace x) ((params r w x).clamp t) = (w.trace x).B t :=
  Gsqg.GeneralShearFamily.background r w.original (x.base b.valid) t

theorem transverse (t : Icc (params r w x).a 0) :
    bhat b x ((params r w x).clamp t) = actual b x t :=
  Gsqg.GeneralShearFamily.transverse r w.original (x.base b.valid) t

theorem converges {u : ℕ → Datum s} (h : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => LateSymbolLimit.background (w.trace (u n)) - bhat b (u n))
      atTop (𝓝 (LateSymbolLimit.background (w.trace x) - bhat b x)) :=
  (LateSymbolLimit.clocks (w.trace_limit h)).2.sub (((bhat_continuous b).tendsto x).comp h)

theorem correction_extends {p : LateSpace.Params} (z : Correction.Space F p) :
    Extends (join p) (embed z) := by
  filter_upwards [RealStrip.LateSpectralLimit.embed_ae z] with k hk
  rw [hk]
  exact (Correction.rep_valid z k).ext

/-- Before the joining time the entire output stays constant. The slow
density, the two discrete waves and the correction use the same clock. -/
theorem shear_extends (z : Correction.Space F (params r w x)) :
    Extends (join (params r w x))
      (project (joined (LateSymbolLimit.background (w.trace x)) (bhat b x)
        (row F (y.fb x) (y.extended.integrable x))
        (row F (w.leading x) (w.leading_part.integrable x))
        (row F (w.tail x) (w.tail_part.integrable x)) (embed z))) := by
  let p := params r w x
  refine LateShearLimit.extends_joined ?_ ?_ ?_ ?_ ?_ (correction_extends z)
  · intro t
    change (w.trace x).B (max p.a (max p.a t.val)) = (w.trace x).B (max p.a t.val)
    rw [max_eq_right (le_max_left p.a t.val)]
  · intro t
    change actual b x (max (max p.a t.val) p.a) = actual b x (max t.val p.a)
    rw [max_eq_left (le_max_left p.a t.val),max_comm]
  · exact row_extends (p := p) (F := F) _ (y.extended.integrable x) (y.extended.extension x)
  · exact row_extends (p := p) (F := F) _ (w.leading_part.integrable x) (w.leading_part.extension x)
  · exact row_extends (p := p) (F := F) _ (w.tail_part.integrable x) (w.tail_part.extension x)

end Gsqg.Plane.RealStrip.GeneralShearFamily
