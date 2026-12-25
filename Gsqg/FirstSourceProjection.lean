module

public import Gsqg.FirstSourceRealization
public import Gsqg.FirstCutParity
public import Gsqg.FirstGraphSolve

@[expose] public section

/-! # Projection onto nonzero modes and the first-strip closed-ball estimate -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Gsqg.GraphFront ContDiff
namespace Gsqg.FirstNonlinear
open GraphLinear (Data)
open Weighted (Front both)
open FirstSourceControl (Times R)
open FirstMass (Family Admissible nm factor)
open FirstNonlinearCut (IntegerModes)
open GevreyBump (ρ)
open FirstScale (waveCount)
set_option maxRecDepth 4500
set_option maxHeartbeats 850000

variable {N : ℕ} {F : Front} {L l B D p C Z M : ℝ}
    {P : Data (both F)} {hN : 0 < N} {m : ℝ≥0∞}


namespace System
open Mixed (firstGrid)
open FirstParity (Input Output)
open FirstNonlinearImage (Image)
open ExteriorRescaling (CellSource)
open FirstNonlinearExterior (Operator Scaled)

variable {K : ℝ} {x : Family F} {hp : 64 ≤ p} {e : ℝ → ℝ}
    {s : System hN P L l D B} {w : Weights p} {q : Times L → CellSource}
    {τ : ExteriorComposition.Scale P.α l N} {A : ℝ≥0∞}
    {G H : Field F hN L l}


variable (a : Internal s w)

/-- All non-exterior terms are common when the forcing data vary. -/
def Internal.common (hp : 64 ≤ p) (x : Family F) :=
  FirstParity.projected hN (s.linear hp x + (a.Q x-a.W) + a.Y x)

def Internal.vector (hp : 64 ≤ p) (G : Field F hN L l) (x : Family F) :=
  FirstParity.projected hN (s.raw hp a.Q a.W a.Y G x)

theorem Internal.nonzero (hp : 64 ≤ p) (G : Field F hN L l) (x : Family F)
    (j : ℤ) (hj : j ≠ 0) (t : Times L) :
    a.vector hp G x j t = a.common hp x j t + s.exterior G x t (FirstLinear.freq N j) := by
  unfold vector common
  rw [FirstParity.projected_apply hj, FirstParity.projected_apply hj]
  rfl

def scalarPart (s : System hN P L l D B) (p : ℝ) (e : ℝ → ℝ) (x : Family F) :=
  FirstCutParity.projected hN (s.scalar p e x)

theorem Internal.source_output (hp : 64 ≤ p) (hs : Compatible s w K)
    (hd : FieldData τ q A G H) (hx : Admissible L l N x) :
    Output hN (s.raw hp a.Q a.W a.Y G x) := by
  have hX := FirstExteriorSystem.ball_input s hx hs.input
  have hI := FirstParityContinuous.system hN P s hs.cutoff hs.input hs.continuous hx
    (a.graph x hx) a.wave
  have hi := FirstImageParity.output hs.mirror hX (s.valid x) (a.image x hx)
  have he := FirstExteriorSystem.output s τ hs.small hd.continuous hd.symmetric hd.operator
    hs.input hs.continuous hx
  have hL := FirstCutParity.regular P.small P.upper hp l hX
  exact add_output (add_output (add_output hL hI.1) hi) he

theorem Internal.continuous_source (hp : 64 ≤ p) (e : ℝ → ℝ)
    (hs : Compatible s w K) (hd : FieldData τ q A G H)
    (x : Family F) (hx : Admissible L l N x) (j : ℤ) :
    ContinuousOn (fun t => a.vector hp G x j t +
      GraphDuhamel.constant F (s.scalarPart p e x j t)) (Times L) := by
  have hu := FirstExteriorSystem.ball_continuous s hx hs.continuous
  have hv := FirstParityContinuous.projected hN
    (U := s.raw hp a.Q a.W a.Y G x) (a.continuous hp hs hd hx) j
  have hz := FirstCutParity.continuousOn (P := p) P.α l e hu j
  exact hv.add ((GraphDuhamel.constant F).continuous.comp_continuousOn hz)

theorem Internal.source (pr : Prices s hp e m C Z M)
    (he : FirstCutParity.TraceEven p e)
    (hs : Compatible s w K) (hd : FieldData τ q A G H) :
    FirstMass.Source L l N C Z M (a.vector hp G) (s.scalarPart p e) := by
  refine s.st_source pr a.graph a.wave hs.image a.image τ hd.scaled ?_ ?_
  · intro x hx
    exact FirstCutParity.matching (a.source_output hp hs hd hx)
      (FirstCutParity.scalar P.α l (FirstExteriorSystem.ball_input s hx hs.input) he)
  intro x hx
  exact FirstCutParity.symmetric (a.source_output hp hs hd hx)
    (FirstCutParity.scalar P.α l (FirstExteriorSystem.ball_input s hx hs.input) he)

section Scale
variable {b : FirstRemainder.Scale} {w : Weights p} {D B : ℝ}
    {s : System b.grid P b.L b.l D B} (a : Internal s w)
    {τ : ExteriorComposition.Scale P.α b.l b.m} {V : Family F}
    {θ : C(b.I,CellSource)} {G H : Field F b.grid b.L b.l}

theorem Internal.exterior (hp : 64 ≤ p) (hd : FieldData τ θ A G H)
    (hv : ∀ j t, values s.w t (FirstLinear.freq b.m j) = V j t) :
    FirstGraphTime.Exterior b τ θ V (a.common hp) (a.vector hp G) :=
  FirstExteriorSystem.exterior s τ hd.operator hv
    (fun x _ j hj t => a.nonzero hp G x j hj t)

theorem Internal.cSource (hp : 64 ≤ p) (e : ℝ → ℝ)
    (hs : Compatible s w K) (hd : FieldData τ θ A G H)
    (x : Family F) (hx : Admissible b.L b.l b.m x) :
    FirstGraphSolve.CSource b (a.vector hp G x) (s.scalarPart p e x) :=
  fun j _ => a.continuous_source hp e hs hd x hx j

/-- The same internal coefficients work for all exterior data.
At the central trace the scalar part has exactly the required
reflection law, with no extra frequency restriction. -/
theorem Internal.realize
    (pr : Prices s hp (fun x => FirstKernel.E ρ P.α p x 0) m C Z M)
    (hs : Compatible s w K) (hd : FieldData τ θ A G H)
    (hv : ∀ j t, values s.w t (FirstLinear.freq b.m j) = V j t) :
    let e := fun x => FirstKernel.E ρ P.α p x 0
    FirstMass.Source b.L b.l b.m C Z M (a.vector hp G) (s.scalarPart p e) ∧
    (∀ x, Admissible b.L b.l b.m x →
      FirstGraphSolve.CSource b (a.vector hp G x) (s.scalarPart p e x)) ∧
    FirstGraphTime.Exterior b τ θ V (a.common hp) (a.vector hp G) :=
  ⟨a.source pr (FirstCutParity.actual_even P.small P.upper hp) hs hd,
    a.cSource hp _ hs hd,a.exterior hp hd hv⟩

end Scale

end System
end Gsqg.FirstNonlinear
