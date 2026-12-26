module

public import Gsqg.ComparisonGeneral
public import Gsqg.Plane.RealStrip.Graph
public import Gsqg.Plane.RealStrip.ComparisonResidual

@[expose] public section

noncomputable section
namespace Gsqg.Plane.RealStrip.ComparisonGeneral

open Set Filter MeasureTheory Real
open MovingFrame TimeChange
open LevelVelocity (slice Gd Kd transport)
open LevelGraph (W bands shape cylinder)
open Gsqg.ComparisonGeneral (scalar)
open Gsqg.Plane.RealStrip.ComparisonResidual (Profile)
open scoped Topology ContDiff

set_option maxRecDepth 8192

section Graph
open VerticalJet AnalyticGraph StarProduct GraphIncrement

variable {P : Weighted.Front} {T τ α d f l : ℝ} {M : ℝ → Mat} {F : Frame T M}
  {ν : ℝ → ℝ} {Z : LevelGraph.Point → ℝ} {V : Velocity}

/-- Input from the late-graph construction. The spectral mass includes
the first derivative. The velocity-potential identity is local, so no
regularity is required of the rough velocity near its sources. -/
structure Graph (P : Weighted.Front) (F : Frame T M) (τ α d f : ℝ)
    (ν : ℝ → ℝ) (Z : LevelGraph.Point → ℝ) (V : Velocity) : Prop where
  smooth : ContDiffOn ℝ 1 Z (shape (Icc τ T) (bands P.ε))
  spectrum : ∃ (μ : Measure ℝ) (u : ℝ → ℝ → Jet (domain P.ε) 1),
    (∀ t ∈ Icc τ T, AEStronglyMeasurable (u t) μ) ∧
    (∀ t ∈ Icc τ T, mass μ 1 0 (freq f T F.g t) (u t) ≤ ENNReal.ofReal (1/32)) ∧
    ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands P.ε, Z ((t,x),y) = (profile (synth μ (u t) x) y).re
  equation : ∃ Ψ : Path,
    (∀ t ∈ Icc τ T, ∀ X Y : ℝ, 3 / 4 < |Y| → |Y| < 5 / 4 →
      DifferentiableAt ℝ (Ψ t) (X,Y) ∧ V t (X,Y) = MatrixContinuity.rotatedGradient (Ψ t) (X,Y)) ∧
    ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands P.ε,
      HasDerivWithinAt (fun s => Z ((s,x),y))
        (freq f T F.g t * deriv (LevelGraph.bracket (Gd GevreyBump.ρ α d)
          (Weighted.p P) (freq f T F.g) Z (ν t) (transverse F t) (Ψ t) t y) x) (Icc τ T) t

structure Scalar (P : Weighted.Front) (F : Frame T M) (τ α d f L : ℝ)
    (ν : ℝ → ℝ) (Z : LevelGraph.Point → ℝ) (V : Velocity) : Prop where
  admissible : LevelGraph.Admissible P.ε (Icc τ T) (Weighted.p P) Z
  smooth : ContDiffOn ℝ 1 (scalar P F f Z) (cylinder (Icc τ T))
  profile : Profile (Icc τ T) L (slice (scalar P F f Z))
  equation : ∀ t ∈ Icc τ T, ∀ z : Point,
    transport (Icc τ T) (scalar P F f Z) (longitudinal F t) (transverse F t)
      (ν t • Kd GevreyBump.ρ α d (slice (scalar P F f Z) t) z + V t z) t z.1 z.2 = 0

theorem graph (P : Weighted.Front) (he : P.ε ≤ 1/10) :
    ∀ᶠ l : ℝ in atTop,
    ∀ {T τ α d f : ℝ} {M : ℝ → Mat} {F : Frame T M} {ν : ℝ → ℝ}
      {Z : LevelGraph.Point → ℝ} {V : Velocity},
    0 < α → α < 1 → 0 < d → 0 < f → 0 < τ → τ < T → ContinuousOn M (Icc 0 T) →
    Graph P F τ α d f ν Z V → Scalar P F τ α d f (StripTimes.q l) ν Z V := by
  obtain ⟨K,hK⟩ := LevelVelocity.front_gradient P he
  filter_upwards [StripTimes.tendsto_q.eventually_ge_atTop (2*K)] with l hl
  intro T τ α d f M F ν Z V hα h1 hd hf hτ hT hM h
  obtain ⟨μ,u,hu,hb,hZ⟩ := h.spectrum
  obtain ⟨Ψ,hΨ,hlev⟩ := h.equation
  obtain ⟨hlam,hdlam,hpos⟩ := LevelVelocity.frequency F hM (hτ.trans hT) hf
    (show Icc τ T ⊆ Icc 0 T from Icc_subset_Icc hτ.le le_rfl)
  have hi := uniqueDiffOn_Icc hT
  have hg := LevelVelocity.of_mass P.small.1 he (LevelVelocity.smooth_p P).continuous
    (Weighted.p_odd P) (LevelVelocity.support_p P) h.smooth hu hb hZ
  obtain ⟨hw,hp,ht,_⟩ := Gsqg.Plane.RealStrip.front_level P (ν := ν) (β := transverse F)
    (χ := longitudinal F) (Ψ := Ψ) hα h1 hd he hi isClosed_Icc hlam hdlam
    (fun _ ht => (hpos _ ht).ne') h.smooth hu hb hZ
    (fun t ht X Y hy hy' => (hΨ t ht X Y hy hy').1) hlev
  have hgrad := hK (StripTimes.q l/2) (by linarith) hi hlam
    (fun _ ht => (hpos _ ht).le) h.smooth hu hb hZ
  refine ⟨hg,hw,Profile.of_late hp hgrad,?_⟩
  exact fun t ht' z => ht t ht' z.1 z.2 (V t z) (fun hy hy' => (hΨ t ht' _ _ hy hy').2)

end Graph

end Gsqg.Plane.RealStrip.ComparisonGeneral
