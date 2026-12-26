module

public import Gsqg.Plane.RealStrip.GeneralTransport
public import Gsqg.Plane.RealStrip.GeneralQuadratic
public import Gsqg.Plane.RealStrip.GeneralCoupling
public import Gsqg.Plane.RealStrip.GeneralShearPhysical
public import Gsqg.Plane.RealStrip.GeneralForcingFamily
public import Gsqg.LateFrozenPotential
public import Gsqg.Plane.RealStrip.LateSourceBridge
public import Gsqg.Plane.RealStrip.LateSourceTransport

@[expose] public section

/-!
# Linear and transport terms of Lemma 5.8 for an arbitrary datum

The first harmonic is evaluated on the correction clock. The tail
has its own frozen frequency. The physical mismatch of the two shear
coefficients is paired with the first residual before adding the tail.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralSource
open Set
open scoped Gsqg.GraphFront
open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves params)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.Plane.RealStrip.ComparisonSourceScale (Data)
open Gsqg.Plane.RealStrip.GeneralForcingFamily (assigned)
open Gsqg.Plane.RealStrip.GeneralTransport (follows cut_continuous delivery cutoff)
open Correction (Space)
open Gsqg.Plane.RealStrip.LateSourcePhysical (Potential)
open Gsqg.Plane.RealStrip.LateSourceParts (discrepancy)
open Gsqg.LateSourceAggregate (Remainder)
open Gsqg.LateQuadraticLimit (backward)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo f U D V N R Z C' B K : ℝ}
    {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {m n₆ n₇ k : ℕ} {b : Clock s lo U f}
    {Y : Datum s → LevelGraph.Point → ℝ}

theorem actual
    (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
      lo B s.CM n₆ n₇ k)
    (w : Waves F he b U D V N) (y : Family F m K b Y) (h : GeneralExterior.Fields s)
    (x : Datum s) (hd : 8 ≤ s.d) :
    Potential.Transport (params A.prepared w x) (w.trace x).κ
      (LateSourceBridge.fields A.prepared (w.trace x) hd (assigned w y h x)) ∧
    ∀ z z' : Space F (params A.prepared w x),
      Remainder (params A.prepared w x) (w.trace x).κ
        (discrepancy b.valid.alpha b.valid.upper hd (w.trace x).κ z -
          discrepancy b.valid.alpha b.valid.upper hd (w.trace x).κ z') ‖z-z'‖ := by
  let r := A.prepared
  obtain ⟨hr,h₂⟩ := cutoff w x A hd
  refine ⟨?_,h₂⟩
  obtain ⟨_,hp⟩ := GeneralCoupling.paid A.toData w x
  have hdv := delivery w x A.toData y
  let p := params r w x
  let H := assigned w y h x
  let X := backward (I := p.I) F H.ell
  let T := backward (I := p.I) F H.tail
  have hX : Gsqg.LateLinearPotential.Matches p X (w.z x) := GeneralQuadratic.leading_coeff r w x
  have hT : Gsqg.LateFrozenPotential.Matches p T w.tower := GeneralQuadratic.tail_coeff r w x
  have hlin := Gsqg.LateFrozenPotential.linear w.frozen hd (w.trace x).data.frequency le_rfl
    (LateSymbolLimit.clock (w.trace x)) X T (follows r w x) hT
  have h₁ := Gsqg.LateLinearPotential.initial b.valid.alpha b.valid.upper hd (w.trace x).data.frequency
    (follows r w x) hX (w.trace x).data.lip.choose_spec.continuousOn
    (fun t ht => (w.trace x).data.frequency.trans_le
      (Gsqg.SourceCutoffPrice.lower (p := p) (w.trace x).data le_rfl t ht))
    (w.trace x).data.lipB.choose_spec.continuousOn (cut_continuous b x)
    (w.mode x).continuous hr
  exact LateSourceTransport.transport (LateSourceBridge.fields r (w.trace x) hd H)
    (w.trace x).data.join rfl hdv hlin (GeneralShearPhysical.formula r w y x) h₁ hp.2.1

end Gsqg.Plane.RealStrip.GeneralSource
