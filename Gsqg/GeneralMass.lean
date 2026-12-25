module

public import Gsqg.ComparisonForcingMass
public import Gsqg.GeneralForcingFamily
public import Gsqg.GeneralQuadratic
public import Gsqg.GeneralScale

@[expose] public section

/-!
# Uniform input masses on the whole general strip

For each admissible datum and every correction in its own closed ball,
identify the extended slow path, both varying-wave modes and the tower
with the budgeted coefficients. The supremum uses the clock at the
coefficient time throughout, including the constant extension.
-/

noncomputable section
namespace Gsqg.GeneralMass

open GeneralInputs (Params)
open GeneralClock (Clock)
open GeneralWaves (Waves start start_nonpos params)
open GeneralSlowPath (Family)
open GeneralCoupling (slow packet)
open GeneralForcingFamily (family firstPath firstPath_continuous first_part)
open GeneralQuadratic (slow_coeff leading_coeff tail_coeff)
open ComparisonForcingMass (tracks)
open ComparisonForcingMass.Calculation (Tight assembled)
open LateQuadraticMass (Tracks)
open SourceCouplingPrice (radiusBound radius_pos)
open LateSourceLimit (SmallAt input graph frozenGraph)
open LateSpectralLimit (Disc)
open EarlySpectral (Scale)
open StripWave (amplitude_pos amplitude_le)
open StripWaveTail (coeff)
open Weighted (Front)
open scoped GraphFront

set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {s : Params} {lo f U D V N R Z C' K : ℝ}
  {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
  {m n₆ n₇ k : ℕ} {b : Clock s lo U f}
  {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}
  (A : GeneralScale.Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ
    U D V N R Z C' lo s.c₁ s.CV s.CM n₆ n₇ k)
  (w : Waves F he b U D V N)

theorem first (x : GeneralInputs.Datum s) :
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

variable (y : Family F m K b Y) (V₀ V₁ : GeneralInputs.Datum s → LateExteriorLimit.Path (Scale s.Q))
  (x : GeneralInputs.Datum s) (z : Disc F (params A.scale.prepared w x))

theorem tight :
    let H := family w y V₀ V₁ x
    Tight (LateSymbolLimit.clock (w.trace x)).val H.slow ∧
    Tight (LateSymbolLimit.clock (w.trace x)).val (graph H (input z.val)) ∧
    Tight (LateQuadraticLimit.frozen s.Q f) (frozenGraph H) := by
  let r := A.scale.prepared
  let p := params r w x
  let H := family w y V₀ V₁ x
  have hp := LateClock.physical r (w.trace x)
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
    (a := input z.val) (w.trace x) rfl (packet A.scale w y x) hp hR d
    A.scale.frequency.2 A.scale.pos.le ht hℓ hZ (first A w x)
    ((first_part w).integrable x).coeFn_toL1 z.val (mem_closedBall_zero_iff.mp z.property)
    (LateSynthesis.integrable z.val).coeFn_toL1

theorem small :
    SmallAt (w.trace x) (family w y V₀ V₁ x) (input z.val) := by
  obtain ⟨hb,hg,hf'⟩ := tight A w y V₀ V₁ x z
  exact ⟨hb.small,hg.small,hf'.small⟩

open GeneralExteriorIdentity (path model)

/-- The actual exterior data leave all three bounds unchanged. -/
theorem assigned (h : GeneralExterior.Fields s) (x : GeneralInputs.Datum s)
    (z : Disc F (params A.scale.prepared w x)) :
    SmallAt (w.trace x) (GeneralForcingFamily.assigned w y h x) (input z.val) :=
  small A w y (path b (model h).smooth) (path b (model h)) x z
end Gsqg.GeneralMass
