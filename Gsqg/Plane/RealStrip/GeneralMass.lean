module

public import Gsqg.Plane.RealStrip.ComparisonForcingMass
public import Gsqg.Plane.RealStrip.GeneralForcingFamily
public import Gsqg.Plane.RealStrip.GeneralQuadratic
public import Gsqg.Plane.RealStrip.GeneralScale
public import Gsqg.Plane.RealStrip.LateSourceLimit.Input

@[expose] public section

/-!
# Uniform Fourier masses on the real correction balls

The integral of the time supremum is bounded for the slow input, the
whole graph and the frozen input. Each estimate uses the frequency
of the corresponding clock, also on its left extension.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralMass

open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves start start_nonpos params)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.Plane.RealStrip.GeneralCoupling (slow packet)
open Gsqg.Plane.RealStrip.GeneralForcingFamily (family firstPath firstPath_continuous first_part)
open Gsqg.Plane.RealStrip.GeneralQuadratic (slow_coeff leading_coeff tail_coeff)
open Gsqg.ComparisonForcingMass (tracks)
open Gsqg.ComparisonForcingMass.Calculation (Tight)
open Gsqg.Plane.RealStrip.ComparisonForcingMass.Calculation (assembled)
open Gsqg.LateQuadraticMass (Tracks)
open Gsqg.SourceCouplingPrice (radiusBound radius_pos)
open Gsqg.LateSourceLimit (SmallAt graph frozenGraph)
open Gsqg.Plane.RealStrip.LateSourceLimit (input)
open Gsqg.Plane.RealStrip.LateSpectralLimit (Disc)
open Gsqg.EarlySpectral (Scale)
open StripWave (amplitude_pos amplitude_le)
open StripWaveTail (coeff)
open Weighted (Front)
open scoped Gsqg.GraphFront

set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {s : Params} {lo f U D V N R Z C' K : ℝ}
  {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
  {m n₆ n₇ k : ℕ} {b : Clock s lo U f}
  {Y : Datum s → LevelGraph.Point → ℝ}
  (A : RealStrip.GeneralScale.Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ
    U D V N R Z C' lo s.c₁ s.CV s.CM n₆ n₇ k)
  (w : Waves F he b U D V N)

theorem first (x : Datum s) :
    ‖EarlyModes.path s.Q (start_nonpos b) (z := fun _ => firstPath w)
      (fun _ => (firstPath_continuous w).continuousOn) x‖ ≤
      radiusBound (params A.scale.prepared w x) * V := by
  have hp := radius_pos (params A.scale.prepared w x)
  refine (ContinuousMap.norm_le _ (mul_nonneg hp.le A.scale.pos.le)).mpr ?_
  intro t
  let r := max (start b x) (t:ℝ)
  have hr : r ≤ 0 := max_le (start_nonpos b x) t.property.2
  change ‖firstPath w r‖ ≤ _
  rw [firstPath,norm_smul,Real.norm_of_nonneg (amplitude_pos w.large _ _).le,norm_neg]
  exact mul_le_mul (amplitude_le w.large w.positive hr) (w.bound x) (norm_nonneg _) hp.le

variable (y : Family F m K b Y) (V₀ V₁ : Datum s → Gsqg.LateExteriorLimit.Path (Scale s.Q))
  (x : Datum s) (z : Disc F (params A.scale.prepared w x))

theorem tight :
    let H := family w y V₀ V₁ x
    Tight (LateSymbolLimit.clock (w.trace x)).val H.slow ∧
    Tight (LateSymbolLimit.clock (w.trace x)).val (graph H (input z.val)) ∧
    Tight (Gsqg.LateQuadraticLimit.frozen s.Q f) (frozenGraph H) := by
  let r := A.scale.prepared
  let p := params r w x
  let H := family w y V₀ V₁ x
  have hp := Gsqg.LateClock.physical r (w.trace x)
  obtain ⟨hR,d⟩ := A.prices (p := p) rfl hp
  have ht : Tracks p (slow y x) H.slow :=
    tracks (p := p) (y.spectrum.represents.member x) (y.spectrum.left x)
      (slow_coeff r w y x)
  have hℓ : Tracks p (WaveVarying.modes (w.z x)) H.ell :=
    tracks (p := p) (w.leading_part.integrable x) (w.leading_part.extension x)
      (leading_coeff r w x)
  have hZ : Tracks p (StripWaveAssembly.mode p.L f (coeff w.tower)) H.tail :=
    tracks (p := p) (w.tail_part.integrable x) (w.tail_part.extension x)
      (tail_coeff r w x)
  exact assembled (p := p) (b := H.slow) (ℓ := H.ell) (t := H.tail) (g := H.first)
    (a := input z.val) (w.trace x) rfl (packet A.scale.toData w y x) hp hR d
    A.scale.frequency.2 A.scale.pos.le ht hℓ hZ (first A w x)
    ((first_part w).integrable x).coeFn_toL1 z.val (mem_closedBall_zero_iff.mp z.property)
    (RealStrip.LateSynthesis.integrable z.val).coeFn_toL1

theorem small :
    SmallAt (w.trace x) (family w y V₀ V₁ x) (input z.val) := by
  obtain ⟨hb,hg,hf'⟩ := tight A w y V₀ V₁ x z
  exact ⟨hb.small,hg.small,hf'.small⟩

open Gsqg.Plane.RealStrip.GeneralExteriorIdentity (path model)

/-- The actual exterior data leave all three bounds unchanged. -/
theorem assigned (h : RealStrip.GeneralExterior.Fields s) (x : Datum s)
    (z : Disc F (params A.scale.prepared w x)) :
    SmallAt (w.trace x) (RealStrip.GeneralForcingFamily.assigned w y h x) (input z.val) :=
  small A w y (path b (model h).smooth) (path b (model h)) x z
end Gsqg.Plane.RealStrip.GeneralMass
