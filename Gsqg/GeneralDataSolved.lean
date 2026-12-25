module

public import Gsqg.GeneralMatrixSolved
public import Gsqg.GeneralScale
public import Gsqg.GeneralSolved
public import Gsqg.GeneralActualStage

@[expose] public section

/-!
# The ordinary strip at any fixed order

All four prescribed data paths vary over the full admissible space.
The background family is selected first, with one frozen tower and
frequency common to the whole space. The late solution is chosen
with its continuous dependence before the early interval is solved.
-/

noncomputable section
namespace Gsqg.GeneralDataSolved

open Weighted (Front)
open GeneralInputs (Params)
open GeneralClock (Clock)
open GeneralExterior (Fields)
open GeneralScale (Data)
open GeneralMatrixSolved (Solved)
open GeneralMatrixProfiles (At branchRates)
open GeneralProfiles (constants)
open GeneralOutputsAssembly (Local)

set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s : Params} {lo f U D V N R Z C' cA CA : ℝ} {F : Front} {he : F.ε ≤ 1/10}
    {n₆ n₇ m : ℕ} {hf : CriticalBand.Thin s.α F} {Cn : ℕ → ℝ}

theorem select (b : Clock s lo U f)
    (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
      lo s.c₁ s.CV s.CM n₆ n₇ m)
    (d : Fields s) (ht : At F (branchRates b) b cA CA Cn)
    (hl : Local F he (constants s (branchRates b) m) s.α s.γ s.CM m s.l)
    (hs : GeneralSlow.Local F m s.α s.C s.CV s.CM lo U s.l) :
    ∃ W : GeneralInputs.Datum s → Path, ∃ q₀ : GeneralInputs.Datum s → Field,
      Solved F he b m cA CA Cn W q₀ := by
  obtain ⟨w⟩ := GeneralWaves.realize b A.scale.regular A.scale.wave
  obtain ⟨K,_,Y,⟨y⟩⟩ := GeneralSlowPath.family b hs
  obtain ⟨E,hc,he⟩ := GeneralSolved.stage A w y d
  exact GeneralMatrixSolved.select A.scale y E.solution d ht hl E.selected he (E.limit hc)

end Gsqg.GeneralDataSolved
