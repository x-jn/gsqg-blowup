module

public import Gsqg.ComparisonForcingParts
public import Gsqg.LateRadiusParts

@[expose] public section

/-!
# A common positive radius for the assigned Fourier paths

The analytic estimates in the physical source limit are needed at a
fixed strip index. Compactness in the outer variable permits a smaller
radius, with no assertion of uniformity in the scale or in α.
-/

noncomputable section
namespace Gsqg.ComparisonForcingRadius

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
open scoped Topology Gsqg.GraphFront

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

/-- The positive Fourier mode of Z₁ is −e₊, as prescribed by `WaveCoefficients.seed`. -/
def firstPath (w : Waves P he b U D V N) (t : ℝ) :=
  amplitude (L (a.L 0) (n+1)) f t • (-WaveAssembly.seed w.g 1)

theorem firstPath_continuous (w : Waves P he b U D V N) : Continuous (firstPath w) := by
  unfold firstPath StripWave.amplitude
  exact (continuous_const.mul (continuous_const.mul continuous_id').rexp).smul continuous_const

def first (w : Waves P he b U D V N) :
    a.enlarge.space → Fourier (Q (a.L 0) (n+1)) P.ε :=
  EarlyModes.wave _ (nonpos b) (z := fun _ => firstPath w)
    (fun _ => (firstPath_continuous w).continuousOn)

theorem first_output (w : Waves P he b U D V N) :
    Output (start b) (first w) := by
  have hz (x : a.enlarge.space) : ContinuousOn (firstPath w) (Icc (start b x) 0) :=
    (firstPath_continuous w).continuousOn
  let T := EarlyModes.path (Q (a.L 0) (n+1)) (nonpos b) (z := fun _ => firstPath w) hz
  have hc : Continuous T := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (firstPath_continuous w).comp
      ((b.coefficients.change.initial.comp continuous_fst).max continuous_snd.subtypeVal)
  refine ⟨fun x => EarlyModes.integrable (T x),
    EarlyModes.extension _ (nonpos b) (z := fun _ => firstPath w) hz,?_⟩
  intro u x hx
  apply EarlyModes.primed
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp ((hc.tendsto x).comp hx))

variable {Y : a.enlarge.space → LevelGraph.Point → ℝ}
  {Z : a.enlarge.space → Clock (time (a.L 0))}
  {u : a.enlarge.space → WeightedSpace P m (time (a.L 0))}

theorem slow_radius (h : Selected P m K I b Y Z u) :
    ∃ ρ > (0:ℝ), ∀ x, ρ ≤ (retime (Z x)).radius (retime (Z x)).T := by
  let : CompactSpace a.enlarge.space := isCompact_iff_compactSpace.mp a.enlarge.compact_space
  let : TopologicalSpace.MetrizableSpace a.enlarge.space := a.enlarge.metrizable
  have hm : Continuous (fun z : a.enlarge.space × SlowFixedContinuous.Time (time (a.L 0)) =>
      (retime (Z z.1)).bar z.2) :=
    (SlowSpectral.running_joint b.coefficients.physical.frequency).congr
      (fun z => ((h z.1).scale _ z.2.property).2.symm)
  cases isEmpty_or_nonempty a.enlarge.space with
  | inl hv => exact ⟨1,zero_lt_one,fun x => isEmptyElim x⟩
  | inr hv =>
    obtain ⟨x⟩ := hv
    have ht : 0 < time (a.L 0) := (b.join x).start.trans (b.join x).stop
    let T : SlowFixedContinuous.Time (time (a.L 0)) := ⟨_,right_mem_Icc.mpr ht.le⟩
    have hb : Continuous (fun y => (retime (Z y)).bar T) :=
      hm.comp (continuous_id.prodMk (continuous_const (y := T)))
    have hc : Continuous (fun y => (retime (Z y)).c) :=
      continuous_const.congr fun y => (h y).fixed.symm
    let : Nonempty a.enlarge.space := ⟨x⟩
    obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hc.mul hb).continuousOn
    exact ⟨_,(retime (Z y)).radius_pos T,fun z => hy (mem_univ z)⟩

def Uniform {Q e : ℝ} {X : Type*} (ρ : ℝ) (W : X → Fourier Q e) : Prop :=
  ∃ B : ℝ, ∀ x, ∀ h : Integrable (W x) mixed, Analytic ρ B (h.toL1 (W x))

theorem pair_uniform {Q : ℝ} {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [CompactSpace X] {a : X → ℝ}
    (p : X → C(Scale Q,GraphContinuity.Space P 1))
    (h : Output a (fun x => EarlyModes.pair (p x))) (ρ : ℝ) :
    Uniform ρ (fun x => EarlyModes.pair (p x)) := by
  let W := fun x => EarlyModes.pair (p x)
  have hc : Continuous (fun x => (h.integrable x).toL1 (W x)) := by
    apply continuous_iff_seqContinuous.mpr
    intro s x hs
    exact (EarlySpectral.primed_iff h.integrable).mp (h.limit s x hs)
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨Real.exp ρ * B,fun x _ =>
    LateRadiusParts.relax (LateRadiusParts.leading (p x) ρ) le_rfl ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hb := hB x (mem_univ x)
  rw [L1.norm_of_fun_eq_integral_norm] at hb
  exact le_trans (LateRadiusParts.pair_integral (p x)).symm.le hb

theorem leading_uniform (w : Waves P he b U D V N) (ρ : ℝ) :
    Uniform ρ (leading w) := by
  let : CompactSpace a.enlarge.space := isCompact_iff_compactSpace.mp a.enlarge.compact_space
  let : TopologicalSpace.MetrizableSpace a.enlarge.space := a.enlarge.metrizable
  have hz (x : a.enlarge.space) : ContinuousOn (w.z x) (Icc (start b x) 0) :=
    (w.mode x).continuous
  exact pair_uniform (EarlyModes.path (Q (a.L 0) (n+1)) (nonpos b) hz) (leading_output w) ρ

theorem first_uniform (w : Waves P he b U D V N) (ρ : ℝ) :
    Uniform ρ (first w) := by
  let : CompactSpace a.enlarge.space := isCompact_iff_compactSpace.mp a.enlarge.compact_space
  let : TopologicalSpace.MetrizableSpace a.enlarge.space := a.enlarge.metrizable
  exact pair_uniform (EarlyModes.path (Q (a.L 0) (n+1)) (nonpos b) (z := fun _ => firstPath w)
    (fun _ => (firstPath_continuous w).continuousOn)) (first_output w) ρ

theorem tail_uniform (w : Waves P he b U D V N) {ρ : ℝ} (hρ : ρ ≤ f/16) :
    Uniform ρ (tail w) :=
  ⟨_,fun x _ => LateRadiusParts.tail (Q (a.L 0) (n+1)) w.frozen.tail.major w.large
    w.positive hρ (nonpos b) x⟩

theorem slow_uniform (h : Selected P m K I b Y Z u) {ρ : ℝ}
    (hρ : ∀ x, ρ ≤ (retime (Z x)).radius (retime (Z x)).T) :
    Uniform ρ (weighted Z u b) := by
  refine ⟨StripTimes.epsilon (L (a.L 0) n)^3,?_⟩
  intro x _
  have hm : 1 ≤ m+2 := by omega
  let g := project (p := retime (Z x)) hm (u x)
  have hg : ‖g‖ ≤ StripTimes.epsilon (L (a.L 0) n)^3 :=
    (SlowProjection.project_bound (p := retime (Z x)) hm (u x)).trans
      (h x).result.solution.2.1
  exact LateRadiusParts.relax
    (LateRadiusParts.slow (SlowRetime.path b.coefficients.change
      (fun y => (b.join y).start.le) x)
      (forget_eq (p := retime (Z x)) g) (hρ x)) le_rfl hg

theorem common (w : Waves P he b U D V N) (h : Selected P m K I b Y Z u) :
    ∃ ρ > (0:ℝ), ρ ≤ f/16/2 ∧ Uniform ρ (weighted Z u b) ∧
      Uniform ρ (leading w) ∧ Uniform ρ (tail w) ∧ Uniform ρ (first w) := by
  obtain ⟨r,hr,hb⟩ := slow_radius h
  have hf := w.positive
  refine ⟨min r (f/16/2),lt_min hr (by positivity),min_le_right _ _,
    slow_uniform h (fun x => (min_le_left _ _).trans (hb x)),
    leading_uniform w _,tail_uniform w ((min_le_right _ _).trans ?_),first_uniform w _⟩
  linarith

end Gsqg.ComparisonForcingRadius
