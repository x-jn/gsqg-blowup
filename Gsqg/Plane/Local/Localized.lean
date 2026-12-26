module

public import Gsqg.Plane.Local.Concentration

/-!
# Physical localization at a finite lifespan

The bounds concern the same solution throughout. The moving center is a
material particle. The assertion does not single it out as a singular point.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ContDiff

namespace Gsqg.Plane.Local

/-- All spatial derivatives converge uniformly on a common open
neighborhood, at a rate at least linear in the time remaining. -/
def SmoothLimit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → E → V) (T : ℝ) (A : Set E) : Prop :=
  ∃ (W : Set E) (g : E → V), IsOpen W ∧ A ⊆ W ∧ ContDiffOn ℝ ∞ g W ∧
    TendstoUniformlyOn f g (𝓝[<] T) W ∧ ∀ n : ℕ,
      TendstoUniformlyOn (fun t => iteratedFDeriv ℝ n (f t))
        (iteratedFDeriv ℝ n g) (𝓝[<] T) W ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T, ∀ x ∈ W,
        ‖iteratedFDeriv ℝ n (f t) x - iteratedFDeriv ℝ n g x‖ ≤ C * (T-t)

-- Give the scalar action in the trajectory derivative the same stable
-- name in the two independently elaborated statement environments.
local instance trajectoryContinuousSMul : ContinuousSMul ℝ E := inferInstance

/-- A closed disk around the terminal position of the particle started
at `x₀` contains every gradient singular point and lies in `Ω`. -/
def Confined (T : ℝ) (x₀ : E) (Ω : Set E) (θ : ScalarPath) (u : VectorPath) : Prop :=
  (singularSet T θ).Nonempty ∧ IsCompact (singularSet T θ) ∧
    ∃ (X : ℝ → E) (x : E) (r : ℝ), 0 < r ∧ X 0 = x₀ ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt X (u t (X t)) (Ico 0 T) t) ∧
      Tendsto X (𝓝[<] T) (𝓝 x) ∧ singularSet T θ ⊆ closedBall x r ∧
      closedBall x r ⊆ Ω

/-- The lifespan and the physical solution are shared by all clauses. -/
def Localized (α : ℝ) (x₀ : E) (Ω : Set E) (g : Data) : Prop :=
  ∃ (T : ℝ) (θ : ScalarPath) (u : VectorPath), 0 < T ∧
    lifetime α g = ENNReal.ofReal T ∧ Maximal α g θ u ∧
    (∃ B : ℝ, 0 ≤ B ∧ Concentrated α T B θ Ω) ∧
    SmoothLimit (fun t => (θ t : E → ℝ)) T Ωᶜ ∧
    SmoothLimit u T Ωᶜ ∧ Confined T x₀ Ω θ u

end Gsqg.Plane.Local
