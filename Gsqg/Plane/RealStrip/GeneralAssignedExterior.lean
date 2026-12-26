module

public import Gsqg.Plane.RealStrip.GeneralCoupling
public import Gsqg.Plane.RealStrip.GeneralExteriorActual
public import Gsqg.Plane.RealStrip.GeneralMass
public import Gsqg.Plane.RealStrip.GeneralScale
public import Gsqg.Plane.RealStrip.GeneralTransport.Clock
public import Gsqg.Plane.RealStrip.LateSourceBridge
public import Gsqg.Plane.RealStrip.LateAssignedExterior

@[expose] public section

/-!
# The exterior term of Lemma 5.8 for arbitrary strip data

The same datum supplies the clock, both exterior fields, and the
slow graph. Evaluate the weighted estimates on these inputs before
restricting the resulting source to the closed ball of corrections.
The extension used for evaluation outside that ball is immaterial.
-/
noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralAssignedExterior

open Set
open scoped Gsqg.GraphFront
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves params)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.Plane.RealStrip.GeneralForcingFamily (assigned)
open Gsqg.Plane.RealStrip.LateSourceLimit (SmallAt input)
open Gsqg.Plane.RealStrip.LateSourcePhysical (Potential)
open Gsqg.Plane.RealStrip.LateSpectralLimit (Disc)
open Gsqg.Plane.RealStrip.LateSourceExteriorData (of_stage)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields)
open Gsqg.Plane.RealStrip.GeneralExteriorActual (localData initialSlow)
open Gsqg.Plane.RealStrip.GeneralScale (Data)
open Weighted (Front)

set_option maxRecDepth 16000
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 140000

variable {s : Params} {lo f U D V N R Z C' K : ℝ}
    {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {m n₆ n₇ k : ℕ} {b : Clock s lo U f}
    {Y : Datum s → LevelGraph.Point → ℝ}

theorem external (h : Fields s) (b : Clock s lo U f) (x : Datum s) :
    LateSourceExteriorData.External (localData h b x) :=
  ⟨GeneralExteriorIdentity.continuous_rate h b x,
    GeneralExteriorIdentity.jets_measurable h b x,GeneralExteriorIdentity.theta_continuous h b x⟩

/-- The same packet is used for both source estimates. -/
theorem residual_data
    (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
      lo s.c₁ s.CV s.CM n₆ n₇ k)
    (w : Waves F he b U D V N) (y : Family F m K b Y) (h : Fields s)
    (x : Datum s) :
    ∃ G g, StripSourceResidual.Data (localData h b x) F s.c₀ (Gsqg.SourceCouplingSlow.loss lo)
      (8 * Real.exp (U/16) * (1+V) + N) n₆ n₇ (params A.scale.prepared w x).ρ
      (initialSlow h x y) (GeneralExteriorGraphs.atoms w x) G g := by
  let p := params A.scale.prepared w x
  let E := localData h b x
  have hp := GeneralTransport.matching A.scale.prepared w x
  have hw := Gsqg.LateClock.physical A.scale.prepared (w.trace x)
  have ht := GeneralCoupling.stage A.scale.toData w y x
  have hslow (t : Icc (StripSourceResidual.start E) 0) (X : ℝ) (r : ModeLeibniz.profile F.ε) :
      let Y₀ := StripSourceAverage.value (initialSlow h x y t) X r
      Y₀ = (Y₀.re : ℂ) := by
    dsimp only
    rw [GeneralExteriorActual.slow_value h x y,Complex.ofReal_re]
  have hdr := of_stage E he (p := p) rfl (external h b x) hp hw ht
    A.scale.frequency.2 A.scale.pos.le hslow
    (fun _ hh => GeneralExteriorGraphs.travelling_real w x hh)
  exact ⟨_,_,hdr⟩

theorem physical_eq
    (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
      lo s.c₁ s.CV s.CM n₆ n₇ k)
    (w : Waves F he b U D V N) (y : Family F m K b Y) (h : Fields s)
    (x : Datum s) (hd : 8 ≤ s.d)
    (hsmall : ∀ z : Disc F (params A.scale.prepared w x),
      SmallAt (w.trace x) (assigned w y h x) (input z.val)) :
    ∀ z : Disc F (params A.scale.prepared w x),
      (LateSourceBridge.fields A.scale.prepared (w.trace x) hd (assigned w y h x)).exterior z.val =
        LateSourceExterior.physical (localData h b x) (p := params A.scale.prepared w x)
          rfl (GeneralExteriorIdentity.input h b x) (initialSlow h x y)
          (GeneralExteriorGraphs.atoms w x) z.val := by
  let p := params A.scale.prepared w x
  obtain ⟨ρ,hρ,hradius,C₁,han⟩ := GeneralForcingFamily.analytic w y
    (GeneralExteriorIdentity.path b (GeneralExteriorIdentity.model h).smooth)
    (GeneralExteriorIdentity.path b (GeneralExteriorIdentity.model h))
  have hR : Gsqg.LateSynthesis.radiusOK p ρ :=
    ⟨hρ,fun t => hradius.trans ((A.scale.prepared.radius_lower _).2 t)⟩
  intro z
  exact GeneralExteriorActual.physical_eq (data := A.scale.prepared) h w x y z.val hd
    hρ (han x) (LateSourceLimit.input_analytic z hR) (hsmall z)

theorem exterior
    (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
      lo s.c₁ s.CV s.CM n₆ n₇ k)
    (w : Waves F he b U D V N) (y : Family F m K b Y) (h : Fields s)
    (x : Datum s) (hd : 8 ≤ s.d)
    (hsmall : ∀ z : Disc F (params A.scale.prepared w x),
      SmallAt (w.trace x) (assigned w y h x) (input z.val)) :
    Potential.Exterior (params A.scale.prepared w x) (w.trace x).κ
      (LateSourceBridge.fields A.scale.prepared (w.trace x) hd (assigned w y h x)) := by
  let p := params A.scale.prepared w x
  let E := localData h b x
  let G := assigned w y h x
  have hp := GeneralTransport.matching A.scale.prepared w x
  have hw := Gsqg.LateClock.physical A.scale.prepared (w.trace x)
  obtain ⟨_,_,hdr⟩ := residual_data A w y h x
  obtain ⟨_,_,_,_,hspec⟩ := A.exterior
  let source := GeneralExteriorIdentity.input h b x
  let B := initialSlow h x y
  let W := GeneralExteriorGraphs.atoms w x
  let r := LateSourceBridge.fields A.scale.prepared (w.trace x) hd G
  let r₀ := { r with exterior := LateSourceExterior.physical E (p := p) rfl source B W }
  have hr : Potential.Exterior p (w.trace x).κ r₀ :=
    hspec E (p := p) rfl A.scale.frequency.2 hp hw hdr r₀ rfl
  exact ComparisonSolved.exterior_on_ball hr (physical_eq A w y h x hd hsmall)

/-- Both residuals and the difference estimate hold on the assigned
closed ball. In particular, smallness of the graph inputs is supplied
by the mass estimates and is not imposed on the exterior fields. -/
theorem from_data
    (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
      lo s.c₁ s.CV s.CM n₆ n₇ m)
    (w : Waves F he b U D V N) (y : Family F m K b Y) (h : Fields s)
    (x : Datum s) (hd : 8 ≤ s.d) :
    Potential.Exterior (params A.scale.prepared w x) (w.trace x).κ
      (LateSourceBridge.fields A.scale.prepared (w.trace x) hd (assigned w y h x)) :=
  exterior A w y h x hd (GeneralMass.assigned A w y h x)

end Gsqg.Plane.RealStrip.GeneralAssignedExterior
