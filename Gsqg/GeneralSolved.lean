module

public import Gsqg.GeneralEarlyModes
public import Gsqg.GeneralExterior
public import Gsqg.LateSpectralLimit

@[expose] public section

/-!
# Selection on the entire admissible space of the general strip

Each physical datum has its own initial rescaled time. We solve on
that actual interval. The stability conclusion compares constant
extensions to the common interval in the integrated sup norm.
-/

noncomputable section
namespace Gsqg.GeneralSolved

open Set Filter MeasureTheory
open Weighted (Front)
open EarlySpectral (Primed)
open Mixed (mixed)
open GeneralInputs (Params)
open GeneralClock (Clock rate)
open GeneralWaves (Waves params Correction graph spectrum)
open ComparisonProfiles (Late)
open TimeChange (freq transverse)
open ComparisonLateOn (Λ)
open GeneralExterior (potential)
open scoped Topology

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {s : Params} {lo hi f U D V N : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {b : Clock s lo hi f} {w : Waves F he b U D V N}
  {ha : 0 < s.α} {hu : s.α < 1} {hf : CriticalBand.Thin s.α F}
  {R Z₀ C' A lo' B : ℝ} {n₆ n₇ : ℕ}
  {r : LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇}

abbrev Forcing (r : LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) :=
  ∀ x : GeneralInputs.Datum s, LateSpectralLimit.Data r (w.trace x)

namespace Forcing
variable (E : Forcing r w)

def solution : Correction r w := fun x => (E x).solution

theorem bound (x : GeneralInputs.Datum s) :
    ‖E.solution x‖ ≤ LateContraction.ball s.Q :=
  (E x).equation.1

theorem selected (x : GeneralInputs.Datum s) :
    ‖E.solution x‖ ≤ LateContraction.ball s.Q ∧
    ∃ source, LateSelection.Regular (params r w x) source ∧
      LateSpace.rep (E.solution x) =ᵐ[mixed] (r.problem (w.trace x)).result source :=
  ⟨E.bound x,(E x).f (E.solution x),(E x).strip.regular (E x).strip.solution,
    (E x).equation.2.1⟩

theorem data (x : GeneralInputs.Datum s) :
    LateTime.Data ha hu hf (w.trace x).data (StripLinearLow.tiny s.L)
      (E.solution x) ((E x).f (E.solution x)) :=
  (E x).equation.2.2

def Converges : Prop :=
  ∀ (x : GeneralInputs.Datum s) (u : ℕ → GeneralInputs.Datum s), Tendsto u atTop (𝓝 x) →
    LateSpectralLimit.Sources (p := params r w x)
      (a := LateSpectralLimit.starts (P := r) (w.trace) x) (LateSpectralLimit.datum E x) x u

theorem limit (h : E.Converges) :
    ∀ (u : ℕ → GeneralInputs.Datum s) x, Tendsto u atTop (𝓝 x) →
      Primed (spectrum w E.solution) x u :=
  (LateSpectralLimit.prepared_output E (fun _ _ => w.trace_limit) h).limit

def Evolves (Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ) : Prop :=
  ∀ i, Late F s.T (b.joining i) s.α s.d
    (freq f s.T i.frame.g) (rate i) (transverse i.frame) (potential i) (graph w Y E.solution i)

end Forcing

end Gsqg.GeneralSolved
