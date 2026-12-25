module

public import Gsqg.LateSourceReality
public import Gsqg.LateExteriorIdentity
public import Gsqg.ComparisonForcingFamily
public import Gsqg.ComparisonScaleSelection
public import Gsqg.LateSourceBridge
public import Gsqg.LateInputsOdd

@[expose] public section

/-!
# Symmetry of the actual physical assignment in Proposition 5.9

The smooth exterior term is the projected stream and the rough term
uses the assigned L¹ class. Both late paths come from this one model.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront Topology
namespace Gsqg.ComparisonActualSymmetry

open StripSpace (Parameters)
open StripSource (Family)
open MovingFrame (Frame Mat)
open ComparisonAssembly (Exterior cutoffLength)
open ComparisonScales (depth)
open ComparisonExterior (Assignment Ready)
open ExteriorPotential (constant)
open ExteriorSmooth (bandwidth)
open LateExteriorSpectrum (Model)
open LateSourceReality (Balanced Laws)
open Scales (D)

set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

section Physical
variable {a : Parameters} {b γ C CV Cw : ℝ} {j : ℕ}
    {N : a.space → ℝ → Mat} {fr : ∀ x, Frame (b^40) (N x)}
    {G : AssignedExterior.Geometry fr j C γ} {v : Family a (b^40)}
    (u : Assignment v G) (E : Exterior G v GevreyBump.ρ CV Cw)
    (hα : 0 < a.α) (h₁ : a.α < 1) (hγ : γ ≤ 1/16) (hC : 1 ≤ CV)
    (ready : Ready a.α b CV Cw j (Widths.Rb a.α (a.L j)))
    (cut : 2*bandwidth (constant CV) (depth b Cw j) (D a.α b j) ≤ 1)

theorem model :
    Balanced (LateExteriorIdentity.model u E hα h₁ hγ hC ready cut) := by
  refine ⟨fun w x y => ?_,u.symmetry⟩
  exact ExteriorPotential.real_and_even (E.V w) ready.radius hC ready.scale ready.order x y

end Physical

open LateSourceAssembly (Symmetric)
open ComparisonForcingParts (Selected weighted Slow)
open ComparisonForcingFamily (assigned)
open ComparisonSpectral (Clock WeightedSpace)
open LateSourceLimit (SmallAt)
open LateSpectralLimit (Disc)
open Weighted (Front)
open ComparisonWaves (Waves)
open StripSpace StripSource Outer FirstStretch Scales
open ComparisonExterior (Fields)
open ComparisonLateOn (strip params)
open LateSourceBridge (fields)

local instance firstCountable (a : Parameters) : FirstCountableTopology a.space := by
  let : TopologicalSpace.MetrizableSpace a.space := a.metrizable
  infer_instance

variable {a : Parameters} {c C τ c₀ lo f U D V N γ CV Cw K : ℝ} {n m n₆ n₇ : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {P : Front} {he : P.ε ≤ 1/10} {hf : CriticalBand.Thin a.α P}
  {b : ComparisonClock.Clock s c₀ lo U f}
  {w : Waves P he b U D V N}

variable {R Z₀ C' B M : ℝ}
  {Y : a.enlarge.space → LevelGraph.Point → ℝ}
  {Z : a.enlarge.space → Clock (time (a.L 0))}
  {u : a.enlarge.space → WeightedSpace P m (time (a.L 0))}

variable {A : ComparisonScaleSelection.Data ha hu hf he (L (a.L 0) n) f c₀ c C τ U D V N
      R Z₀ C' lo B M n₆ n₇ m}
  {hd' : 8 ≤ cutoffLength a.α (a.L 0) Cw n}
  {hs : Slow (P := P) b Y (weighted Z u b)}
  {J : Model a.enlarge.space (Icc 0 (time (a.L 0))) a.α}


local instance window_nonempty (q : ℝ) : Nonempty (ClockCoefficients.Window q) :=
  ⟨⟨0,neg_nonpos.mpr (sq_nonneg q),le_rfl⟩⟩

theorem exterior (w : Waves P he b U D V N)
    (hJ : Balanced J) (x : a.enlarge.space) :
    LateSourceReality.EvenPath (ComparisonForcingFamily.path w J x) := by
  exact hJ.path _ (ClockCoefficients.continuous_inverseTime b.coefficients
    (fun v => (b.join v).start.le)) (ClockCoefficients.lateScale b.coefficients
      w.positive (fun v => (b.join v).boundary) (fun v => (b.join v).late)) x

theorem laws (w : Waves P he b U D V N)
    (hy : Selected P m K I b Y Z u)
    (hs : Slow (P := P) b Y (weighted Z u b))
    (hJ : Balanced J) (x : a.enlarge.space) :
    Laws (assigned w hs J x) := by
  exact ⟨LateInputsOdd.slow hy hs x,LateInputsOdd.varying w x,
    LateInputsOdd.tower w x,LateInputsOdd.frozen w x,
    exterior w hJ.background x,exterior w hJ x⟩

set_option maxHeartbeats 3500000 in
/-- The symmetry input to the continuous late solver for any
correction in the closed contraction ball at these parameters. -/
theorem symmetric (hy : Selected P m K I b Y Z u) (hJ : Balanced J)
    (x : a.enlarge.space)
    (hsmall : ∀ z : Disc P (params A.prepared w x),
      SmallAt (strip w x) (assigned w hs J x) (LateSourceLimit.input z.val)) :
    ∀ z : Disc P (params A.prepared w x), Symmetric (params A.prepared w x)
      ((fields A.prepared (strip w x) hd' (assigned w hs J x)).total z.val) := by
  obtain ⟨ρ,hρ,hr,C₁,h₁⟩ := ComparisonForcingFamily.analytic w hy hs
    (ComparisonForcingFamily.path w J.smooth) (ComparisonForcingFamily.path w J)
  have hR : LateSynthesis.radiusOK (params A.prepared w x) ρ :=
    ⟨hρ,fun t => hr.trans ((A.prepared.radius_lower (strip w x)).2 t)⟩
  intro z
  exact LateSourceReality.symmetric (F := P) (p := params A.prepared w x)
    (h := assigned w hs J x) (C := C₁) (ρ := ρ) he ha hu hd' (strip w x)
    (laws w hy hs hJ x) z hR (h₁ x) (hsmall z)

end Gsqg.ComparisonActualSymmetry
