module

public import Gsqg.LateSourceScale
public import Gsqg.Plane.RealStrip.LateSourceParts

@[expose] public section

/-! # The source on the closed slab for real perturbations -/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateSourceScale

open Weighted (Front both)
open LateSpace (Params J)
open Correction (Space raw)

open Gsqg.LateSourceAggregate
open LateContraction (energy)

export Gsqg.LateSourceScale (Origin seven Field Realizes Initial Change)

variable {F : Front} {p : Params} {f : Source F} {lam : ℝ → ℝ} {A : ℝ}

def direction (u : Space F p) := energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw u)

/-- The six terms with one joint estimate for T₄ and T₅. -/
theorem six {t₁ t₂ t₃ t₄₅ t₆ : Source F} {u v : Space F p} (hA : 0 ≤ A)
    (hl : ∀ s ∈ Icc p.a (-p.T), 0 ≤ lam s)
    (he : Agrees p f (t₁+t₂+t₃+t₄₅+t₆))
    (h₁ : Leading p lam t₁ A ‖u-v‖ (direction (u-v)))
    (h₂ : Remainder p lam t₂ ‖u-v‖) (h₃ : Remainder p lam t₃ ‖u-v‖)
    (h₄ : Remainder p lam t₄₅ ‖u-v‖) (h₆ : Remainder p lam t₆ ‖u-v‖) :
    ∃ N z w w₀ w₁ j, Split p lam f N z w w₀ w₁ j ∧
      LateContraction.Difference p.L (A+2) ‖u-v‖ (direction (u-v)) w w₀ w₁ j := by
  refine difference (by norm_num : (4:ℕ) ≤ 5) (Correction.energy_nonneg (u-v))
    hA (norm_nonneg _) ![t₂,t₃,t₄₅,t₆] ?_ hl h₁ ?_
  · simpa [Fin.sum_univ_succ,add_assoc] using he
  intro i
  fin_cases i <;> assumption

def First (p : Params) (lam : ℝ → ℝ) (U : Gsqg.LateSourceScale.Field F p) (A : ℝ) (u : Space F p) : Prop :=
  ∃ f, Realizes p f U ∧ Leading p lam f A ‖u‖ (direction u)

end Gsqg.Plane.RealStrip.LateSourceScale
