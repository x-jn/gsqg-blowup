module

public import Gsqg.GeneralWindowsFamily
public import Gsqg.GeneralProfiles
public import Gsqg.GeneralSlowPath

@[expose] public section

/-!
# The two actual profiles of Proposition 5.1

Assemble the physical traces for (H1) to (H4). The source is
evaluated at the selected correction. Its endpoint identity suffices
for all the derivatives of the terminal comparison. The right window
retains the phase of the same frozen mode for the matrix estimates.
-/

noncomputable section
open Set Filter
open scoped Topology Gsqg.GraphFront
namespace Gsqg.GeneralWindowsTraces

open Weighted (Front)
open GeneralInputs (Params)
open GeneralClock (Clock rate)
open GeneralWaves (Waves strip Correction graph)
open GeneralExterior (Fields potential V₀)
open GeneralSlowPath (Family)
open ComparisonSourceScale (Data)
open ComparisonTerminalAssembly (rates)
open FirstScale (duration)
open TimeChange (freq transverse)
open LateContraction (ball)

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

variable {s : Params} {lo f U D V N R Z C' B K : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {n₆ n₇ m : ℕ} {hf : CriticalBand.Thin s.α F} {b : Clock s lo U f}
  {w : Waves F he b U D V N} {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}

theorem spectral (y : Family F m K b Y) : GeneralWindowsFamily.Slow F m f K Y :=
  fun i => (y.witness i).spectral

theorem slow (y : Family F m K b Y) (i : GeneralInputs.Datum s) :
    GeneralProfiles.Slow F m b i (Y i) := by
  unfold GeneralProfiles.Slow
  rw [funext (GeneralExterior.V₀_restrict i (b.join i).stop.le)]
  exact (y.selection i).slow

variable (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
    lo B s.CM n₆ n₇ m)
  (y : Family F m K b Y)
  (z : Correction A.prepared w)

def Selected (w : Waves F he b U D V N) (z : Correction A.prepared w) : Prop :=
  ∀ i, ‖z i‖ ≤ ball s.Q ∧ ∃ source, LateSelection.Regular
    (GeneralWaves.params A.prepared w i) source ∧
    LateSpace.rep (z i) =ᵐ[Mixed.mixed] (A.prepared.problem (w.trace i)).result source

include y

theorem right (hz : Selected A w z) (i : GeneralInputs.Datum s) :
    StripMatrixLate.Right F (WaveAssembly.seed w.g 0) s.l f (duration s.c₀ f s.L)
      (b.joining i) s.T (rate i) (freq f s.T i.frame.g) (graph w Y z i) :=
  GeneralWindowsFamily.right A (spectral y) z (fun j => (hz j).1) i

theorem traces (d : Fields s) (hz : Selected A w z)
    (hl : ∀ i, ComparisonProfiles.Late F s.T (b.joining i) s.α s.d
      (freq f s.T i.frame.g) (rate i) (transverse i.frame) (potential i) (graph w Y z i)) :
    GeneralProfiles.Traces F (rates b.valid.hc₁ b.valid.hc₀ b.valid.hC b.positive
      (b.frequency.1.trans b.frequency.2)) m d b (graph w Y z) Y := by
  have h : ∀ i, ‖z i‖ ≤ ball s.Q := fun i => (hz i).1
  refine ⟨slow y,hl,GeneralWindowsFamily.windows A (spectral y) z h,?_⟩
  intro i
  obtain ⟨source,hr,heq⟩ := (hz i).2
  exact GeneralWindowsFamily.terminal A z h i hr heq

end Gsqg.GeneralWindowsTraces
