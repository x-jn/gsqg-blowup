module

public import Gsqg.GeneralForcingFamily
public import Gsqg.GeneralEvolution
public import Gsqg.GeneralSolved
public import Gsqg.LateSourceBridge

@[expose] public section

/-!
# Physical forcing and its stability for the unrestricted general strip

All four terms live on the background assigned to each datum. The same
mixed solution gives the physical equation and the limit for every
convergent sequence in the strip input space.
-/

noncomputable section
namespace Gsqg.GeneralSolved

open Set Filter MeasureTheory Metric
open Weighted (Front)
open GeneralInputs (Params)
open GeneralClock (Clock)
open GeneralWaves (Waves params)
open GeneralExterior (Fields)
open GeneralSlowPath (Family)
open GeneralForcingFamily (assigned)
open GeneralExteriorIdentity (path model)
open LateSpectralLimit (Disc)
open LateSourceLimit (SmallAt)
open LateSourceAssembly (Bounds)
open LateSourceBridge (fields)

set_option maxRecDepth 22000
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo f U D V N R Z C' K : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {n₆ n₇ m : ℕ} {hf : CriticalBand.Thin s.α F} {b : Clock s lo U f}
  {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}
  (A : GeneralScale.Data b.valid.alpha b.valid.upper hf he
    s.l f s.c₀ s.c s.C s.τ U D V N R Z C' lo s.c₁ s.CV s.CM n₆ n₇ m)
  (w : Waves F he b U D V N) (y : Family F m K b Y) (d : Fields s)

def Priced (hd : 8 ≤ s.d) (i : GeneralInputs.Datum s) : Prop :=
  let r := A.scale.prepared
  let p := params r w i
  let W := w.trace i
  let G := assigned w y d i
  let Φ := fields r W hd G
  (∀ z : Disc F p, SmallAt W G (LateSourceLimit.input z.val)) ∧
  Bounds b.valid.alpha b.valid.upper hd W.κ
    (SourceCouplingPaid.A b.valid.alpha b.valid.upper F he lo U V N + 2)
    Φ (LateSourceBridge.path r W he hd G) ∧
  ∀ z : Disc F p, ∀ t X Y', (Φ.total z.val t X Y').re =
    GeneralEvolution.actual w i (Y i) z.val t X Y'

theorem from_source (hd : 8 ≤ s.d) (h : ∀ i, Priced A w y d hd i) :
    ∃ E : Forcing A.scale.prepared w, E.Converges ∧ E.Evolves Y := by
  let r := A.scale.prepared
  let E : Forcing r w :=
    fun i => LateSourceAssembly.data r (w.trace i) hd (h i).2.1
  refine ⟨E,?_,?_⟩
  · obtain ⟨ρ,hρ,hr,C,hC⟩ := GeneralForcingFamily.analytic w y
      (path b (model d).smooth) (path b (model d))
    intro i t hi
    exact LateSourceLimit.common (H := assigned w y d) he hd E
      (fun _ _ => rfl) (fun _ _ => rfl) (w.trace_limit hi)
      (GeneralForcingFamily.assigned_converges w y d hi) hρ hr hC (h i).1
  · intro i
    obtain ⟨hR,heq⟩ := LateSourceAssembly.solution r (w.trace i) hd (h i).2.1
    exact GeneralEvolution.assigned A w y d i hd (E.bound i) (E.data i) hR heq
      ((h i).2.2 ⟨E.solution i,mem_closedBall_zero_iff.mpr (E.bound i)⟩)

end Gsqg.GeneralSolved
