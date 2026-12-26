module

public import Gsqg.Plane.RealStrip.GeneralActual
public import Gsqg.Plane.RealStrip.GeneralAssignedExterior
public import Gsqg.Plane.RealStrip.GeneralEquation
public import Gsqg.Plane.RealStrip.GeneralMass
public import Gsqg.Plane.RealStrip.GeneralQuadraticSource
public import Gsqg.Plane.RealStrip.GeneralSource
public import Gsqg.Plane.RealStrip.GeneralSymmetry

@[expose] public section

/-!
# The late equation under H1–H4

For any uniformly selected slow family, the four physical terms produce
the contraction data. No assumption on the solution of the late equation
or on its input dependence is made.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralSolved

open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves params)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.Plane.RealStrip.GeneralForcingFamily (assigned)
open Gsqg.Plane.RealStrip.GeneralExteriorIdentity (path model)

set_option maxRecDepth 22000
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo f U D V N R Z C' K : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {n₆ n₇ m : ℕ} {hf : CriticalBand.Thin s.α F} {b : Clock s lo U f}
  {Y : Datum s → LevelGraph.Point → ℝ}
  (A : GeneralScale.Data b.valid.alpha b.valid.upper hf he
    s.l f s.c₀ s.c s.C s.τ U D V N R Z C' lo s.c₁ s.CV s.CM n₆ n₇ m)
  (w : Waves F he b U D V N) (y : Family F m K b Y) (d : Fields s)

theorem estimates (hd : 8 ≤ s.d) (i : Datum s) : Priced A w y d hd i := by
  let r := A.scale.prepared
  have hsmall := GeneralMass.assigned A w y d i
  refine ⟨hsmall,?_,?_⟩
  · obtain ⟨ρ,hρ,hr,C,hC⟩ := GeneralForcingFamily.analytic w y
      (path b (model d).smooth) (path b (model d))
    have hR : Gsqg.LateSynthesis.radiusOK (params r w i) ρ :=
      ⟨hρ,fun t => hr.trans ((r.radius_lower (w.trace i)).2 t)⟩
    obtain ⟨ht,h₂⟩ := GeneralSource.actual A.scale w y d i hd
    exact LateSourceBridge.actual r (w.trace i) he hd (assigned w y d i)
      (Gsqg.SourceCouplingPaid.A_nonneg b.valid.alpha b.valid.upper F he lo U V N)
      rfl hR (hC i) hsmall
      (GeneralQuadratic.quadratic A w y d i hd) ht
      (GeneralAssignedExterior.exterior A w y d i hd hsmall) h₂
      (GeneralSymmetry.symmetric r w y d hd i hsmall)
  · obtain ⟨_,htw⟩ := GeneralCoupling.paid A.scale.toData w i
    exact GeneralEquation.identity A w y d i hd hsmall (fun t => htw.1.inf t t.property)

include y d in
theorem stage : ∃ E : Forcing A.scale.prepared w, E.Converges ∧ E.Evolves Y := by
  obtain ⟨hd,_⟩ := A.scale.price
  exact from_source A w y d hd (estimates A w y d hd)

/-- Lemma 5.8. The bound at zero retains the early exponent 2/3.
For every member of the ball, the same source, after subtraction of
the explicit cutoff difference, represents the real physical bracket
modulo its constant in the horizontal variable. -/
theorem st_src (hd : 8 ≤ s.d) (i : Datum s) :
    let p := params A.scale.prepared w i
    let κ := (w.trace i).κ
    let N₀ := forcing A w y d hd i
    Gsqg.LateSourceScale.Origin p κ (N₀ 0) ∧
    Correction.Estimates p κ
      (Gsqg.SourceCouplingPaid.A b.valid.alpha b.valid.upper F he lo U V N + 2) N₀ ∧
    ∀ z : LateSpectralLimit.Disc F p,
      Gsqg.LateSourceScale.Realizes p
        (N₀ z.val - LateSourceParts.discrepancy b.valid.alpha b.valid.upper hd κ z.val)
        (fun t X u => (GeneralEvolution.actual w i (Y i) z.val t X u : ℂ)) := by
  have h := estimates A w y d hd i
  have H := h.2.1
  refine ⟨H.residual,H.costs,?_⟩
  intro z
  have hz := mem_closedBall_zero_iff.mp z.property
  have hR := H.represents z.val hz
  have heq : (fun t X u => (GeneralEvolution.actual w i (Y i) z.val t X u : ℂ)) =
      (LateSourceBridge.fields A.scale.prepared (w.trace i) hd (assigned w y d i)).total z.val := by
    funext t X u
    rw [← h.2.2 z t X u]
    exact Complex.conj_eq_iff_re.mp (H.symmetry _ hz t X u)
  rw [heq]
  unfold forcing LateSourcePhysical.source
  rw [add_sub_cancel_left]
  exact hR

end Gsqg.Plane.RealStrip.GeneralSolved
