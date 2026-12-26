module

public import Gsqg.Plane.RealStrip.GeneralForcingFamily
public import Gsqg.Plane.RealStrip.GeneralEvolution
public import Gsqg.Plane.RealStrip.GeneralSolved
public import Gsqg.Plane.RealStrip.LateSourceBridge

@[expose] public section

/-!
# Physical forcing and its stability for the unrestricted general strip

All four terms live on the background assigned to each datum. The same
mixed solution gives the physical equation and the limit for every
convergent sequence in the strip input space.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralSolved

open Set Filter MeasureTheory Metric
open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves params)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.Plane.RealStrip.GeneralForcingFamily (assigned)
open Gsqg.Plane.RealStrip.GeneralExteriorIdentity (path model)
open Gsqg.Plane.RealStrip.LateSpectralLimit (Disc)
open Gsqg.LateSourceLimit (SmallAt)
open Gsqg.Plane.RealStrip.LateSourceAssembly (Bounds)

set_option maxRecDepth 22000
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo f U D V N R Z C' K : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {n₆ n₇ m : ℕ} {hf : CriticalBand.Thin s.α F} {b : Clock s lo U f}
  {Y : Datum s → LevelGraph.Point → ℝ}
  (A : GeneralScale.Data b.valid.alpha b.valid.upper hf he
    s.l f s.c₀ s.c s.C s.τ U D V N R Z C' lo s.c₁ s.CV s.CM n₆ n₇ m)
  (w : Waves F he b U D V N) (y : Family F m K b Y) (d : Fields s)

def Priced (hd : 8 ≤ s.d) (i : Datum s) : Prop :=
  let r := A.scale.prepared
  let p := params r w i
  let W := w.trace i
  let G := assigned w y d i
  let Φ := LateSourceBridge.fields r W hd G
  (∀ z : Disc F p, SmallAt W G (LateSourceLimit.input z.val)) ∧
  Bounds b.valid.alpha b.valid.upper hd W.κ
    (Gsqg.SourceCouplingPaid.A b.valid.alpha b.valid.upper F he lo U V N + 2)
    Φ (LateSourceBridge.path r W he hd G) ∧
  ∀ z : Disc F p, ∀ t X Y', (Φ.total z.val t X Y').re =
    GeneralEvolution.actual w i (Y i) z.val t X Y'

/-- Full source in the selected equation, including the singular cutoff
difference. Only its regular part needs a pointwise synthesis. -/
def forcing (hd : 8 ≤ s.d) (i : Datum s) :=
  LateSourcePhysical.source b.valid.alpha b.valid.upper hd (w.trace i).κ
    (fun z => LateSpectralInput.read
      (LateSourceBridge.path A.scale.prepared (w.trace i) he hd (assigned w y d i) z))

def assignedForcing (hd : 8 ≤ s.d) (h : ∀ i, Priced A w y d hd i) : Forcing A.scale.prepared w :=
  fun i => LateSourceAssembly.data A.scale.prepared (w.trace i) hd (h i).2.1

/-- The selector reads this full forcing at every candidate correction. -/
theorem assignedForcing_source (hd : 8 ≤ s.d) (h : ∀ i, Priced A w y d hd i) (i : Datum s) :
    (assignedForcing A w y d hd h i).f = forcing A w y d hd i :=
  LateSourceAssembly.data_source A.scale.prepared (w.trace i) hd (h i).2.1

theorem assignedForcing_spec (hd : 8 ≤ s.d) (h : ∀ i, Priced A w y d hd i) :
    (assignedForcing A w y d hd h).Converges ∧ (assignedForcing A w y d hd h).Evolves Y := by
  let r := A.scale.prepared
  let E := assignedForcing A w y d hd h
  constructor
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

theorem from_source (hd : 8 ≤ s.d) (h : ∀ i, Priced A w y d hd i) :
    ∃ E : Forcing A.scale.prepared w, E.Converges ∧ E.Evolves Y :=
  ⟨assignedForcing A w y d hd h, assignedForcing_spec A w y d hd h⟩

end Gsqg.Plane.RealStrip.GeneralSolved
