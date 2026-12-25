module

public import Gsqg.GeneralEarly
public import Gsqg.ComparisonExterior

@[expose] public section

/-!
# Specialization of the independent early solve to the outer ladder

The H4 component is an L¹ class. Its chosen representative need only
agree almost everywhere with the transported source at each time. The
convolution is nevertheless unchanged at every evaluation point.
The result uses exactly the selected early solution, not a second
application of an existence statement.
-/

noncomputable section
namespace Gsqg.GeneralEarly

open Set MeasureTheory
open StripSpace StripSource Scales
open ComparisonAssembly (Exterior)
open ComparisonExterior (Assignment)
open ComparisonGeneral (Constants scalar)
open ComparisonResidual (joined)
open MovingFrame (Frame Mat)
open EarlyKernel (Domain)

set_option maxRecDepth 12000
set_option maxHeartbeats 650000

variable {a : Parameters} {b C CV γ Cw : ℝ} {j : ℕ}
  {N : a.space → ℝ → Mat} {F : ∀ x, Frame (b^40) (N x)}
  {G : AssignedExterior.Geometry F j C γ} {v : Family a (b^40)}
  {E : Exterior G v GevreyBump.ρ CV Cw} {x : a.space}
  {P : Weighted.Front} {he : P.ε ≤ 1/10} {k : Constants} {m : ℕ}
  {τ S f : ℝ} {b₀ : ℝ → ℝ} {Z Y : LevelGraph.Point → ℝ} {V₀ V₁ : Velocity}
  {w : Domain τ → ℝ} {W : Path} {q₀ : Field} {B : ℕ → ℝ}

def coarseInput (E : Exterior G v GevreyBump.ρ CV Cw) (x : a.space)
    (t : Icc 0 (b^40)) := StripProjection.coord (E.V (x,t)) []

def roughInput (u : Assignment v G) (x : a.space)
    (t : Icc 0 (b^40)) := u.src (x,t)

theorem assigned_eq (u : Assignment v G) (E : Exterior G v GevreyBump.ρ CV Cw)
    (x : a.space) (W : Path) (t : Icc 0 (b^40)) (z : Point) :
    assigned (F x) a.α (Cw+6) (L b j) (H b j) (coarseInput E x)
      (roughInput u x) W t z = ComparisonAssembly.assigned E x W t z := by
  rw [assigned,roughInput,u.rough_eq]
  rfl

/-- The scale identities are definitional, including the product
Q Hₚ, the original length d and the depth exponent Cw + 6. -/
theorem data_iff (u : Assignment v G) :
    Data P k m (F x) a.α C (Cw+6) (L b j) (H b j) τ S f b₀
        (coarseInput E x) (roughInput u x) Z Y V₀ V₁ ↔
      ComparisonGeneral.Data P k m E x τ S f b₀ Z Y V₀ V₁ := by
  constructor
  · intro h
    refine ⟨h.join,h.frequency,⟨h.approximation.analytic,?_⟩,
      h.analytic,h.rough,h.slow,h.graph,h.windows,h.terminal⟩
    intro t z hz hy
    exact (h.approximation.rough t z hz hy).trans (u.rough_eq (x,t) z)
  intro h
  refine ⟨ComparisonGeneral.matrix_cont G x,h.join,h.frequency,⟨h.approximation.analytic,?_⟩,
    h.analytic,h.rough,h.slow,h.graph,h.windows,h.terminal⟩
  intro t z hz hy
  exact (h.approximation.rough t z hz hy).trans (u.rough_eq (x,t) z).symm

variable {u : Assignment v G}

/-- The residual, vertical supremum and all-order jet estimates are
those of the original scalar and initial datum. -/
theorem Result.specialize
    (h : Result (F x) a.α (Cw+6) (L b j) (H b j) γ (Widths.w (L b j))
      (coarseInput E x) (roughInput u x) V₀ V₁ W q₀ m B) :
    ComparisonResidual.Result E x W q₀ m B := by
  refine ⟨h.smooth,h.profile,?_,h.integral,h.initial⟩
  intro t z hz
  rw [← assigned_eq u]
  exact h.residual t z hz

theorem Output.specialize
    (h : Output P he k m (F x) a.α (Cw+6) (L b j) (H b j) γ (Widths.w (L b j))
      τ f (coarseInput E x) (roughInput u x) Z Y V₀ V₁ w) :
    ComparisonGeneral.Output P he k m E x τ f Z Y V₀ V₁ w :=
  ⟨h.early,h.bound,h.comparison.specialize⟩

/-- The projection onto the physical comparison uses only (S1)–(S3),
even when the full graph witness is retained elsewhere. -/
def Result.strip
    (h : Result (F x) a.α (Cw+6) (L b j) (H b j) γ (Widths.w (L b j))
      (coarseInput E x) (roughInput u x) V₀ V₁ W q₀ m B)
    (hα : 0 < a.α) (h₁ : a.α < 1) (hQ : 2 ≤ Q b (j+1)) (hC : 2 ≤ Cw) :
    ComparisonAssembly.Strip E x q₀ W :=
  h.specialize.strip hα h₁ GevreyBump.cutoff hQ hC

end Gsqg.GeneralEarly
