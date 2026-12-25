module

public import Gsqg.ComparisonLateOn
public import Gsqg.LateSpectralLimit

@[expose] public section

/-!
# The three known spectra before choosing the late correction

Neither an outer response nor a solution of the late graph equation is an
input. All three pieces are extended constantly before their own initial
times and use the same mixed measure as the contraction.
-/

noncomputable section
namespace Gsqg.ComparisonForcingParts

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

theorem nonpos (b : ComparisonClock.Clock s c₀ lo hi f) (x : a.enlarge.space) :
    start b x ≤ 0 :=
  (b.join x).late.rescale.start_mem.2

def leading (w : Waves P he b U D V N) :
    a.enlarge.space → Fourier (Q (a.L 0) (n+1)) P.ε :=
  EarlyModes.wave _ (nonpos b) (z := w.z) (fun x => (w.mode x).continuous)

def tail (w : Waves P he b U D V N) :
    a.enlarge.space → Fourier (Q (a.L 0) (n+1)) P.ε :=
  EarlyWave.wave _ w.frozen.tail.major (nonpos b)

theorem leading_output (w : Waves P he b U D V N) :
    Output (start b) (leading w) := by
  have hz (x : a.enlarge.space) : ContinuousOn (w.z x) (Icc (start b x) 0) :=
    (w.mode x).continuous
  refine ⟨fun x => EarlyModes.integrable (EarlyModes.path _ (nonpos b) hz x),
    EarlyModes.extension _ (nonpos b) hz,?_⟩
  intro u x hx
  exact EarlyModes.primed _ (nonpos b) hz
    (EarlyModes.stable w.mode w.large w.frozen.normal_pos w.regular
      (EarlyModes.converges b w.large w.coeff_pos w.lower hx))

theorem tail_output (w : Waves P he b U D V N) :
    Output (start b) (tail w) :=
  ⟨EarlyWave.integrable _ w.frozen.tail.major w.large w.positive (nonpos b),
    EarlyWave.extension _ w.frozen.tail.major (nonpos b),
    fun _ _ hx => EarlyWave.primed _ w.frozen.tail.major w.large w.positive
      (nonpos b) b.coefficients.change.initial hx⟩

theorem leading_value (w : Waves P he b U D V N) (x : a.enlarge.space)
    (t : Scale (Q (a.L 0) (n+1))) (hs : start b x ≤ t.val)
    (z y : ℝ) (hy : y ∈ LevelGraph.bands P.ε) :
    ordinate (leading w x) t z y = (WaveVarying.ell (w.z x) t z y).re := by
  have hz (x : a.enlarge.space) : ContinuousOn (w.z x) (Icc (start b x) 0) :=
    (w.mode x).continuous
  have h := EarlyModes.synthesis _ (nonpos b) hz x t z y hy
  rw [max_eq_right hs] at h
  exact h

theorem tail_value (w : Waves P he b U D V N) (x : a.enlarge.space)
    (t : Scale (Q (a.L 0) (n+1))) (hs : start b x ≤ t.val)
    (z y : ℝ) (hy : y ∈ LevelGraph.bands P.ε) :
    ordinate (tail w x) t z y =
      (StripWaveTail.zeta w.tower (L (a.L 0) (n+1)) t z y).re := by
  rw [tail,EarlyWave.synthesis _ w.frozen.tail.major w.large w.positive _ _ _ z y hy,
    max_eq_left hs]
  rfl

def slow (b : ComparisonClock.Clock s c₀ lo hi f)
    (V : a.enlarge.space → SlowRetime.Slow (time (a.L 0)) P.ε) :
    a.enlarge.space → Fourier (Q (a.L 0) (n+1)) P.ε :=
  fun x => SlowRetime.pull (V x) (SlowRetime.path b.coefficients.change
    (fun y => (b.join y).start.le) x)

structure Slow (b : ComparisonClock.Clock s c₀ lo hi f)
    (Y : a.enlarge.space → LevelGraph.Point → ℝ)
    (W : a.enlarge.space → Fourier (Q (a.L 0) (n+1)) P.ε) : Prop
    extends Output (start b) W where
  atoms : ∀ x, ∀ z : ℤ, W x z = 0
  original : ∀ x, ∀ r ∈ Icc (b.joining x) (time (a.L 0)),
    ∀ t : Scale (Q (a.L 0) (n+1)), t.val = clock (time (a.L 0)) (rate s x) r →
    ∀ z, ∀ y ∈ LevelGraph.bands P.ε, Y x ((r,z),y) = ordinate (W x) t z y

theorem slow_raw (b : ComparisonClock.Clock s c₀ lo hi f)
    (F : a.enlarge.space → {r : SlowStrip.Scales // r.T = time (a.L 0)})
    (u : ∀ x, (retime (F x)).Fourier (domain P.ε) 1)
    {W : a.enlarge.space → SlowRetime.Slow (time (a.L 0)) P.ε}
    (heq : ∀ x, ∀ᵐ ξ : ℝ, ∀ t : (retime (F x)).I,
      W x ξ t = SlowStrip.Scales.Symbol.raw (u x) ξ t)
    (hc : Continuous W) :
    Slow (P := P) b (fun x => SlowProfile.output (u x)) (slow (P := P) b W) := by
  obtain ⟨hr,hat,hl,hm,_⟩ := SlowRetime.step_two F u heq hc b.coefficients.change
    (fun x => (b.join x).start.le)
    (fun x => (b.join x).late.rescale)
    (fun x => (abs_le.mp (b.join x).late.coefficients.length).1)
  refine ⟨⟨hr.member,hl,fun u x => hm x u⟩,hat,?_⟩
  intro x r ht t hs
  refine hr.graph x r ht t ?_
  rw [hs]
  have h := (b.join x).late.rescale
  exact max_eq_left (h.strict.monotoneOn (left_mem_Icc.mpr h.start) ht ht.1)

theorem slow_weighted (b : ComparisonClock.Clock s c₀ lo hi f) {j : ℕ} (hj : 1 ≤ j)
    (F : a.enlarge.space → {r : SlowStrip.Scales // r.T = time (a.L 0)})
    {d : ℝ} (hconstant : ∀ x, (F x).val.c = d)
    (hbar : ∀ x, ∀ t ∈ Icc 0 (time (a.L 0)),
      (F x).val.bar t = SlowStrip.running (freq f (time (a.L 0)) (s.frame x).g) t)
    {u : a.enlarge.space → SlowFixedContinuous.Space (time (a.L 0)) (Jet (domain P.ε) j)}
    (h : Continuous u) :
    Slow (P := P) b (fun x => SlowProfile.output (p := retime (F x)) (u x))
      (slow (P := P) b (SlowSpectral.density F hj u)) := by
  let : TopologicalSpace.MetrizableSpace a.enlarge.space := a.enlarge.metrizable
  have hm : Continuous (fun z : a.enlarge.space × SlowFixedContinuous.Time (time (a.L 0)) =>
      (retime (F z.1)).bar z.2) :=
    (SlowSpectral.running_joint b.coefficients.physical.frequency).congr
      (fun z => (hbar z.1 _ z.2.property).symm)
  have he : (fun x => SlowProfile.output (p := retime (F x)) (project hj (u x))) =
      (fun x => SlowProfile.output (p := retime (F x)) (u x)) := by
    funext x
    exact output_project (p := retime (F x)) hj (u x)
  rw [← he]
  exact
    slow_raw (P := P) b F (fun x => project hj (u x))
      (fun x => forget_eq (p := retime (F x)) (project (p := retime (F x)) hj (u x)))
      (SlowSpectral.density_joint F hj hm hconstant h)

open ComparisonSpectral (WeightedSpace Clock Witness)

def weighted (Z : a.enlarge.space → Clock (time (a.L 0)))
    (u : a.enlarge.space → WeightedSpace P m (time (a.L 0)))
    (b : ComparisonClock.Clock s c₀ lo hi f) :
    a.enlarge.space → Fourier (Q (a.L 0) (n+1)) P.ε :=
  slow (P := P) b (SlowSpectral.density Z (show 1 ≤ m+2 by omega) u)

def Selected (P : Front) (m : ℕ) (K : ℝ) (I : Inputs s γ GevreyBump.ρ CV Cw)
    (_b : ComparisonClock.Clock s c₀ lo hi f) (Y : a.enlarge.space → LevelGraph.Point → ℝ)
    (Z : a.enlarge.space → Clock (time (a.L 0)))
    (u : a.enlarge.space → WeightedSpace P m (time (a.L 0))) : Prop :=
  ∀ x, Witness (M := ComparisonScales.depth (a.L 0) Cw n)
    P m (L (a.L 0) n) Cw K (freq f (time (a.L 0)) (s.frame x).g)
    (ComparisonResidual.weight (s.frame x) a.α n)
    (TimeChange.longitudinal (s.frame x)) (TimeChange.transverse (s.frame x))
    (fun t => I.E.V (x,t)) (Y x) (Z x) (u x)

theorem realize (b : ComparisonClock.Clock s c₀ lo hi f)
    (hb : 2 ≤ a.L 0) (hlog : 8 ≤ Real.log (a.L 0)) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (h : ComparisonSpectral.Local P m a.α C CV Cw lo hi (L (a.L 0) n))
    {Y : a.enlarge.space → LevelGraph.Point → ℝ}
    (hs : ∀ x, ComparisonSlow.Selection P m K I b x (Y x)) :
    ∃ Z u, Selected P m K I b Y Z u ∧ Slow (P := P) b Y (weighted Z u b) := by
  let : TopologicalSpace.MetrizableSpace a.enlarge.space := a.enlarge.metrizable
  choose Z u hz using fun x => ComparisonSpectral.witness (hs x)
  have hr : Widths.Rb a.α (a.L n) = Widths.Rb a.α (L (a.L 0) n) :=
    congrArg _ (congrFun I.G.scales n)
  have hc : Continuous u :=
    h f b.frequency s.frame (ComparisonClock.reference s)
      (fun x t => I.E.V (x,t)) hr (s.p.joint v n ha hu hd) I.E.V.continuous
      (fun x t ht => EarlyStretch.box_of_norm ((s.valid x).size t ht))
      (ComparisonClock.data s hb hlog hτ hτ') Y Z u hz
  refine ⟨Z,u,hz,?_⟩
  rw [funext (fun x => (hz x).graph)]
  exact slow_weighted (P := P) b (show 1 ≤ m+2 by omega) Z
    (fun x => (hz x).fixed) (fun x t ht => ((hz x).scale t ht).2) hc

end Gsqg.ComparisonForcingParts
