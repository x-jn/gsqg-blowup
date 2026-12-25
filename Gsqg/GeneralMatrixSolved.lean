module

public import Gsqg.GeneralMatrixProfiles
public import Gsqg.GeneralWindowsTraces
public import Gsqg.GeneralSlowBridge

@[expose] public section

/-!
# Fixed-order ordinary strip on the full admissible input space

The three physical outputs come from the same early witness and the
selected late solution. No graph, source-space, or intermediate clock
assumption occurs in the output specification.
-/

noncomputable section
namespace Gsqg.GeneralMatrixSolved

open Set Filter
open scoped Topology
open Weighted (Front)
open GeneralInputs (Params)
open GeneralClock (Clock rate)
open GeneralWaves (Waves Correction graph spectrum)
open GeneralExterior (Fields V₀ V₁ potential)
open GeneralProfiles (constants)
open GeneralMatrixProfiles (branchRates At)
open GeneralOutputsAssembly (field Local)
open GeneralWindowsTraces (Selected)
open GeneralSlowPath (Family)
open ComparisonSourceScale (Data)
open FirstScale (duration)
open TimeChange (freq transverse)
open EarlySpectral (Primed)

set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s : Params} {lo f U D V N R Z C' B K cA CA : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {n₆ n₇ m : ℕ} {hf : CriticalBand.Thin s.α F} {b : Clock s lo U f}
  {w : Waves F he b U D V N} {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}
  {Cn : ℕ → ℝ}

/-- The complete fixed-order output, with the matrix defined by
differentiating the actual velocity of the selected scalar. -/
structure Solved (F : Front) (he : F.ε ≤ 1/10) (b : Clock s lo U f) (m : ℕ)
    (cA CA : ℝ) (Cn : ℕ → ℝ) (W : GeneralInputs.Datum s → Path)
    (q₀ : GeneralInputs.Datum s → Field) : Prop where
  scalar : ∀ x : GeneralInputs.Datum s, GeneralEarly.Result x.frame s.α s.CM s.l s.Hp s.γ s.w
    (field x) x.θ (V₀ x) (V₁ x) (W x) (q₀ x) m (EarlyFinal.referenceBound F he)
  matrix : ∀ x : GeneralInputs.Datum s,
    GeneralMatrix.Result F s.α s.d s.l s.T (duration s.c₀ f s.L) f cA CA Cn (rate x) (W x)
  outputs : GeneralOutputs.S5 s.R s.w s.T q₀ (fun x => StripVelocityEarly.matrix s.α s.d (W x))

/-- The spectral limit hypothesis concerns only the mixed correction.
The slow component and both wave components are handled internally. -/
theorem select
    (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
      lo B s.CM n₆ n₇ m)
    (y : Family F m K b Y) (z : Correction A.prepared w)
    (d : Fields s) (ht : At F (branchRates b) b cA CA Cn)
    (hl : Local F he (constants s (branchRates b) m) s.α s.γ s.CM m s.l)
    (hz : Selected A w z)
    (hgraph : ∀ i : GeneralInputs.Datum s, ComparisonProfiles.Late F s.T (b.joining i) s.α s.d
      (freq f s.T i.frame.g) (rate i) (transverse i.frame) (potential i) (graph w Y z i))
    (hc : ∀ (u : ℕ → GeneralInputs.Datum s) x,
      Tendsto u atTop (𝓝 x) → Primed (spectrum w z) x u) :
    ∃ W : GeneralInputs.Datum s → Path, ∃ q₀ : GeneralInputs.Datum s → Field,
      Solved F he b m cA CA Cn W q₀ := by
  have h := GeneralWindowsTraces.traces A y z d hz hgraph
  have hr := GeneralWindowsTraces.right A y z hz
  have hs := GeneralWaves.Waves.spectral (w := w) (z := z) y.modes hc
  obtain ⟨a,ha,hc',hA⟩ := GeneralMatrixProfiles.select h hl hs ht w.g hr
  exact ⟨EarlyLate.joined F (fun x : GeneralInputs.Datum s => x.frame) f (graph w Y z) a,
    fun x => GeneralEarly.initial s.α s.CM s.l s.w (b.joining x) (a x),
    fun x => (ha x).comparison,hA,hc'⟩

end Gsqg.GeneralMatrixSolved
