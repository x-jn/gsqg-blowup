module

public import Gsqg.ComparisonForcingRadius
public import Gsqg.LateSourceLimit
public import Gsqg.LateExteriorSpectrum

@[expose] public section

/-!
# The assigned family in the common analytic space

Extend the three known profiles, the frozen first harmonic and the two
exterior potentials on the same physical clock. Pass to the L¹ classes
only after checking the represented Fourier paths.
-/

noncomputable section
namespace Gsqg.ComparisonForcingFamily

open ComparisonForcingRadius (first first_output)
open ComparisonForcingParts (Slow)
open LateSourceLimit (Background AnalyticAt Converges)
open LateExteriorSpectrum (Model late late_continuous)
open LateRadiusLimit (Analytic)
open Mixed (mixed)
open ComparisonForcingParts (leading tail weighted nonpos leading_output tail_output Selected)
open StripWave (amplitude)
open ComparisonSpectral (Clock WeightedSpace)
open Set Filter MeasureTheory
open Weighted (Front)
open EarlySpectral (Fourier Primed Scale ordinate)
open LateSpectralLimit (Output)
open ComparisonWaves (Waves)
open StripSpace StripSource Outer FirstStretch Scales
open TimeChange (freq clock)
open EarlyUniform (rate)
open ComparisonLateOn (Λ strip)
open ComparisonTerminalAssembly (start)
open SlowFixedContinuous (retime forget_eq)
open SlowProjection (project output_project)
open VerticalJet (Jet domain)
open scoped Topology

set_option maxRecDepth 16000
set_option maxHeartbeats 950000

variable {a : Parameters} {c C τ c₀ lo hi f U D V N γ CV Cw K : ℝ} {n m n₆ n₇ : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {P : Front} {he : P.ε ≤ 1/10} {hf : CriticalBand.Thin a.α P}
  {b : ComparisonClock.Clock s c₀ lo hi f}
  {w : Waves P he b U D V N}
variable {Y : a.enlarge.space → LevelGraph.Point → ℝ}
  {Z : a.enlarge.space → Clock (time (a.L 0))}
  {u : a.enlarge.space → WeightedSpace P m (time (a.L 0))}

public def shear (b : ComparisonClock.Clock s c₀ lo hi f) :
    C(a.enlarge.space × Scale (Q (a.L 0) (n+1)),ℝ) :=
  ⟨_,b.coefficients.Bhat⟩

def bhat (b : ComparisonClock.Clock s c₀ lo hi f) (x : a.enlarge.space) :
    C(Scale (Q (a.L 0) (n+1)),ℝ) :=
  (shear b).curry x

theorem bhat_continuous (b : ComparisonClock.Clock s c₀ lo hi f) :
    Continuous (bhat b) :=
  (shear b).curry.continuous

abbrev Paths (a : Parameters) (n : ℕ) :=
  a.enlarge.space → LateExteriorLimit.Path (Scale (Q (a.L 0) (n+1)))

def family (w : Waves P he b U D V N)
    (hs : Slow (P := P) b Y (weighted Z u b)) (V₀ V₁ : Paths a n) (x : a.enlarge.space) :
    Background (Q (a.L 0) (n+1)) P where
  slow := (hs.integrable x).toL1 (weighted Z u b x)
  ell := ((leading_output w).integrable x).toL1 (leading w x)
  tail := ((tail_output w).integrable x).toL1 (tail w x)
  first := ((first_output w).integrable x).toL1 (first w x)
  bhat := bhat b x
  P := V₀ x
  R := V₁ x

theorem converges (w : Waves P he b U D V N)
    (hs : Slow (P := P) b Y (weighted Z u b)) {V₀ V₁ : Paths a n}
    (h₀ : Continuous fun x => (V₀ x).data) (h₁ : Continuous fun x => (V₁ x).data)
    {r : ℕ → a.enlarge.space} {x : a.enlarge.space} (hx : Tendsto r atTop (𝓝 x)) :
    Converges (fun i => family w hs V₀ V₁ (r i)) (family w hs V₀ V₁ x) := by
  refine ⟨?_,?_,?_,?_,((bhat_continuous b).tendsto x).comp hx,
    (h₀.tendsto x).comp hx,(h₁.tendsto x).comp hx⟩
  · exact (EarlySpectral.primed_iff hs.integrable).mp (hs.limit r x hx)
  · exact (EarlySpectral.primed_iff (leading_output w).integrable).mp ((leading_output w).limit r x hx)
  · exact (EarlySpectral.primed_iff (tail_output w).integrable).mp ((tail_output w).limit r x hx)
  · exact (EarlySpectral.primed_iff (first_output w).integrable).mp ((first_output w).limit r x hx)

theorem analytic (w : Waves P he b U D V N)
    (hy : Selected P m K I b Y Z u)
    (hs : Slow (P := P) b Y (weighted Z u b)) (V₀ V₁ : Paths a n) :
    ∃ ρ > (0:ℝ), ρ ≤ f/16/2 ∧ ∃ B : ℝ, ∀ x, AnalyticAt ρ B (family w hs V₀ V₁ x) := by
  obtain ⟨r,hr,hr',⟨A,hA⟩,⟨B,hB⟩,⟨D,hD⟩,E,hE⟩ := ComparisonForcingRadius.common w hy
  refine ⟨r,hr,hr',max (max A B) (max D E),fun x => ?_⟩
  exact ⟨LateRadiusParts.relax (hA x (hs.integrable x)) le_rfl ((le_max_left _ _).trans (le_max_left _ _)),
    LateRadiusParts.relax (hB x ((leading_output w).integrable x)) le_rfl ((le_max_right _ _).trans (le_max_left _ _)),
    LateRadiusParts.relax (hD x ((tail_output w).integrable x)) le_rfl ((le_max_left _ _).trans (le_max_right _ _)),
    LateRadiusParts.relax (hE x ((first_output w).integrable x)) le_rfl ((le_max_right _ _).trans (le_max_right _ _))⟩

local instance firstCountable (d : Parameters) : FirstCountableTopology d.space := by
  let : TopologicalSpace.MetrizableSpace d.space := d.metrizable
  infer_instance

def path (w : Waves P he b U D V N)
    (J : Model a.enlarge.space (Icc 0 (time (a.L 0))) a.α) : Paths a n :=
  late J b.coefficients w.positive (fun x => (b.join x).start.le)
    (fun x => (b.join x).boundary) (fun x => (b.join x).late)

theorem path_continuous (w : Waves P he b U D V N)
    (J : Model a.enlarge.space (Icc 0 (time (a.L 0))) a.α) :
    Continuous (fun x => (path w J x).data) :=
  late_continuous J b.coefficients w.positive (fun x => (b.join x).start.le)
    (fun x => (b.join x).boundary) (fun x => (b.join x).late)

def assigned (w : Waves P he b U D V N)
    (hs : Slow (P := P) b Y (weighted Z u b))
    (J : Model a.enlarge.space (Icc 0 (time (a.L 0))) a.α) :=
  family w hs (path w J.smooth) (path w J)

theorem assigned_converges (w : Waves P he b U D V N)
    (hs : Slow (P := P) b Y (weighted Z u b))
    (J : Model a.enlarge.space (Icc 0 (time (a.L 0))) a.α)
    {r : ℕ → a.enlarge.space} {x : a.enlarge.space} (hx : Tendsto r atTop (𝓝 x)) :
    Converges (fun i => assigned w hs J (r i)) (assigned w hs J x) :=
  converges w hs (path_continuous w J.smooth) (path_continuous w J) hx

end Gsqg.ComparisonForcingFamily
