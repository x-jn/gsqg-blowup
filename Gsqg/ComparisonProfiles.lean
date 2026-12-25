module

public import Gsqg.OuterResponse
public import Gsqg.ComparisonStability
public import Gsqg.StripVelocityCore

@[expose] public section

/-!
# From the two physical level graphs to a single outer response family

The profile parameters are fixed before the input datum is chosen. Only
the Fourier order varies with the local scale. In particular the two
parts of the exterior potential in the graph equation and in transport
come from the very same projected and rough data.
-/

noncomputable section
namespace Gsqg.ComparisonProfiles

open Set Filter MeasureTheory StripSpace StripSource FirstStretch Scales
open Outer ComparisonAssembly ComparisonExterior
open ComparisonResidual (weight kernel)
open TimeChange (freq clock transverse longitudinal)
open LevelGraph (shape bands)
open LevelVelocity (Gd)
open StripTimes (epsilon nextScale)
open scoped Topology ContDiff GraphFront

set_option maxRecDepth 16000

variable {c₁ C lo hi : ℝ}

/-- The exponent of the terminal perturbation can be smaller than the
frequencies used to determine the late window. -/
structure Rates (c₁ C lo hi : ℝ) where
  perturbation : ℝ
  C₆ : ℝ
  Dg : ℝ
  constant : 1 ≤ C
  positive : 0 < lo
  range : lo ≤ hi
  decay : 0 < perturbation
  small : perturbation ≤ c₁/16

def Rates.k (r : Rates c₁ C lo hi) (α Cw : ℝ) (m : ℕ) :=
  ComparisonExterior.constants α Cw C lo hi r.perturbation c₁ 2
    (m+2).factorial r.C₆ r.Dg r.constant r.positive r.range r.decay r.small
    (by norm_num) (by positivity) m

section Graph
open VerticalJet AnalyticGraph StarProduct GraphIncrement

/-- The scalar graph in physical time. Only the prescribed potential
appears here. No identity about an additional velocity is assumed. -/
structure Late (P : Weighted.Front) (T τ α d : ℝ)
    (lam ν β : ℝ → ℝ) (Ψ : Path) (Z : LevelGraph.Point → ℝ) : Prop where
  smooth : ContDiffOn ℝ 1 Z (shape (Icc τ T) (bands P.ε))
  odd : ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands P.ε, Z ((t,-x),-y) = -Z ((t,x),y)
  spectrum : ∃ (μ : Measure ℝ) (u : ℝ → ℝ → Jet (domain P.ε) 1),
    (∀ t ∈ Icc τ T, AEStronglyMeasurable (u t) μ) ∧
    (∀ t ∈ Icc τ T, mass μ 1 0 (lam t) (u t) ≤ ENNReal.ofReal (1/32)) ∧
    ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands P.ε, Z ((t,x),y) = (profile (synth μ (u t) x) y).re
  equation : ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands P.ε,
    HasDerivWithinAt (fun s => Z ((s,x),y))
      (lam t * deriv (LevelGraph.bracket (Gd GevreyBump.ρ α d)
        (Weighted.p P) lam Z (ν t) (β t) (Ψ t) t y) x) (Icc τ T) t

end Graph

/-- Two pointwise estimates for the selected graph against a normalized
leading mode from the unstable eigenspace. -/
structure Windows (P : Weighted.Front) (l f S τ T : ℝ) (ν : ℝ → ℝ)
    (Z : LevelGraph.Point → ℝ) : Prop where
  first : ∀ t ∈ Icc τ T, clock T ν t ∈ Icc (clock T ν τ) (-S) →
    ∀ x, ∀ y ∈ bands P.ε, |Z ((t,x),y)| ≤ epsilon l^2
  leading : ∃ u : WaveResolvent.Space P 0, ‖u‖ = 1 ∧
    ∀ t ∈ Icc τ T, clock T ν t ∈ Icc (-S) 0 →
    ∀ x, ∀ y ∈ bands P.ε, let r := StripWave.amplitude (nextScale l) f (clock T ν t)
      |Z ((t,x),y) - r * WavePhase.first P u x y| ≤ (nextScale l^75)⁻¹ * r + epsilon l^2

theorem Windows.bound {P : Weighted.Front} {l f S τ T : ℝ} {ν : ℝ → ℝ}
    {Z : LevelGraph.Point → ℝ} (h : Windows P l f S τ T ν Z) :
    ∃ Z₁, ComparisonLate.Windows l f S τ T 2 P.ε ν Z Z₁ := by
  obtain ⟨u,hu,hv⟩ := h.leading
  exact ⟨_,StripVelocityCore.windows hu h.first hv⟩

structure Terminal (P : Weighted.Front) (r : Rates c₁ C lo hi) (m : ℕ) (l T : ℝ)
    (Z Y : LevelGraph.Point → ℝ) : Prop where
  smooth : ContDiffOn ℝ m (LevelComparison.rescale Z T 1 - LevelComparison.rescale Y T 1)
    (LevelComparison.domain P.ε)
  size : ∀ i j : ℕ, i+j ≤ m → ∀ z ∈ interior (LevelComparison.domain P.ε),
    |Partials.mixed i j (LevelComparison.rescale Z T 1 - LevelComparison.rescale Y T 1) z| ≤
      StripTimes.q l ^ r.Dg * LevelComparison.errorWeight r.perturbation r.C₆ l

variable {a : Parameters} {γ c τ c₀ CV Cw f : ℝ} {n : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw} {d : Fields I}
  {P : Weighted.Front} {m : ℕ} {r : Rates (a.c/2) C lo hi}
  {u : ComparisonClock.Clock s c₀ lo hi f}
  {Z Y : a.enlarge.space → LevelGraph.Point → ℝ}

def Slow (P : Weighted.Front) (m : ℕ) (I : Inputs s γ GevreyBump.ρ CV Cw)
    (u : ComparisonClock.Clock s c₀ lo hi f) (x : a.enlarge.space)
    (Y : LevelGraph.Point → ℝ) :=
  EarlyGraph.Slow m P (L (a.L 0) n) (m+2).factorial (Icc 0 (time (a.L 0))) Y
    (freq f (time (a.L 0)) (s.frame x).g) (weight (s.frame x) a.α n)
    (longitudinal (s.frame x)) (transverse (s.frame x))
    (kernel a.α GevreyBump.ρ (a.L 0) Cw n)
    (ComparisonGeneral.restrict (u.joining x) (V₀ I.E x))

structure Traces (P : Weighted.Front) (r : Rates (a.c/2) C lo hi) (m : ℕ)
    (d : Fields I) (u : ComparisonClock.Clock s c₀ lo hi f)
    (Z Y : a.enlarge.space → LevelGraph.Point → ℝ) : Prop where
  slow : ∀ x, Slow P m I u x (Y x)
  late : ∀ x, Late P (time (a.L 0)) (u.joining x) a.α (cutoffLength a.α (a.L 0) Cw n)
    (freq f (time (a.L 0)) (s.frame x).g) (weight (s.frame x) a.α n)
    (transverse (s.frame x)) (potential d.u I.E x) (Z x)
  windows : ∀ x, Windows P (L (a.L 0) n) f
    (FirstScale.duration c₀ f (L (a.L 0) (n+1))) (u.joining x) (time (a.L 0))
    (weight (s.frame x) a.α n) (Z x)
  terminal : ∀ x, Terminal P r m (L (a.L 0) n) (u.joining x) (Z x) (Y x)

namespace Traces

variable (h : Traces P r m d u Z Y)
include h

theorem graph (x : a.enlarge.space) :
    ComparisonGeneral.Graph P (s.frame x) (u.joining x) a.α (cutoffLength a.α (a.L 0) Cw n)
      f (weight (s.frame x) a.α n) (Z x) (V₀ I.E x + V₁ d.u x) := by
  have g := h.late x
  refine ⟨g.smooth,g.odd,g.spectrum,potential d.u I.E x,?_,g.equation⟩
  intro t ht
  exact velocity_eq d.u I.E x ha hu d.gap d.ready t ⟨(u.join x).start.le.trans ht.1,ht.2⟩

set_option maxHeartbeats 600000 in
theorem data (x : a.enlarge.space) :
    ComparisonGeneral.Data P (r.k a.α Cw m) m I.E x (u.joining x)
      (FirstScale.duration c₀ f (L (a.L 0) (n+1))) f
      (ComparisonClock.reference s x) (Z x) (Y x) (V₀ I.E x) (V₁ d.u x) := by
  have ht := (u.join x).stop.le
  exact ⟨u.join x,u.frequency.1,approximation d.u I.E x ha hu d.gap d.ready,
    analytic I.E x d.constant d.ready ht m,rough d.u x ha hu d.gap ht m,
    ComparisonStability.restrict_slow (h.slow x) (u.join x).start,
    h.graph x,(h.windows x).bound,(h.terminal x).smooth,(h.terminal x).size⟩

def profiles : Profiles I P (r.k a.α Cw m) m c₀ lo hi where
  f := f
  clock := u
  Z := Z
  Y := Y
  V₀ := V₀ I.E
  V₁ := V₁ d.u
  data := h.data

end Traces

end Gsqg.ComparisonProfiles
