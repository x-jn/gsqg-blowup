module

public import Gsqg.GeneralSlowBridge
public import Gsqg.GeneralEarlyModes
public import Gsqg.LateShearLimit
public import Gsqg.LateSpectralInput

@[expose] public section

/-!
# The two shears on the full ordinary-strip data space

Use the crossing supplied by the matrix and the reference shear in
(H1) and (H2). The two coefficient paths and all graph paths use the
same constant extension. The equalities below include both endpoints
of the closed interval and the atom at zero.
-/

noncomputable section
namespace Gsqg.GeneralShearFamily

open Set Filter MeasureTheory
open scoped Topology Gsqg.GraphFront
open Weighted (Front)
open GeneralInputs (Params)
open GeneralClock (Clock rate)
open GeneralWaves (Waves params start)
open GeneralSlowPath (Family)
open ComparisonLateOn (Λ)
open Mixed (mixed)
open EarlySpectral (Scale)
open LateShearProfiles (row clamped)
open LateShearLimit (Extends joined)
open LateSpectralInput (join)
open LateExteriorLimit (project)
open LateSpectralLimit (embed)

set_option maxRecDepth 15000
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo hi f U D V N R Z C' B K A lo' : ℝ}
    {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {m n₆ n₇ : ℕ} {b : Clock s lo hi f}
    {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}
    {ha : 0 < s.α} {hu : s.α < 1}

/-- This physical shear is normalized by the true clock speed. -/
def actual (b : Clock s lo hi f) (x : GeneralInputs.Datum s) :=
  SourceShear.shear (b.joining x) s.T (rate x) (TimeChange.transverse x.frame)

def bhat (b : Clock s lo hi f) (x : GeneralInputs.Datum s) : C(Scale s.Q,ℝ) :=
  let V : C(GeneralInputs.Datum s × Scale s.Q,ℝ) := ⟨_,b.coefficients.Bhat⟩
  V.curry x

theorem bhat_continuous (b : Clock s lo hi f) : Continuous (bhat b) := by
  let V : C(GeneralInputs.Datum s × Scale s.Q,ℝ) := ⟨_,b.coefficients.Bhat⟩
  exact V.curry.continuous

variable (r : LateParameters.Prepared ha hu hf R s.l f Z C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) (y : Family F m K b Y) (x : GeneralInputs.Datum s)

theorem background (t : Icc (params r w x).a 0) :
    LateSymbolLimit.background (w.trace x) ((params r w x).clamp t) = (w.trace x).B t := by
  change (w.trace x).B (max (params r w x).a ((params r w x).clamp t).val) = _
  rw [clamped,max_eq_right t.property.1]

theorem transverse (t : Icc (params r w x).a 0) :
    bhat b x ((params r w x).clamp t) = actual b x t := by
  change actual b x (max ((params r w x).clamp t).val (params r w x).a) = _
  rw [clamped,max_eq_left t.property.1]

theorem converges {u : ℕ → GeneralInputs.Datum s} (h : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => LateSymbolLimit.background (w.trace (u n)) - bhat b (u n))
      atTop (𝓝 (LateSymbolLimit.background (w.trace x) - bhat b x)) :=
  (LateSymbolLimit.clocks (w.trace_limit h)).2.sub (((bhat_continuous b).tendsto x).comp h)

theorem row_extends {p : LateSpace.Params} (u : EarlySpectral.Fourier p.Q F.ε)
    (h : Integrable u mixed)
    (hc : ∀ᵐ k ∂mixed, ∀ t t' : p.I, t.val ≤ t'.val → t'.val = p.a → u k t = u k t') :
    Extends (join p) (row F u h) := by
  filter_upwards [LateShearProfiles.row_ae F u h,hc] with k hk h'
  intro t
  rw [hk,hk]
  apply congrArg
  change u k (p.join t) = u k t
  rcases le_total t.val p.a with ht|ht
  · exact (h' t (p.join t) (le_max_right ..) (max_eq_left ht)).symm
  · rw [show p.join t = t from Subtype.ext (max_eq_right ht)]

theorem correction_extends {p : LateSpace.Params} (z : LateSpace.Space F p) :
    Extends (join p) (embed z) := by
  filter_upwards [LateSpectralLimit.embed_ae z] with k hk
  rw [hk]
  exact (LateSpace.rep_valid z k).ext

/-- Before the joining time the entire output stays constant. The slow
density, the two discrete waves and the correction use the same clock. -/
theorem shear_extends (z : LateSpace.Space F (params r w x)) :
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

end Gsqg.GeneralShearFamily
