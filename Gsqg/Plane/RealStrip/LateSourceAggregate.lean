module

public import Gsqg.LateSourceAggregate
public import Gsqg.Plane.RealStrip.LateOfRaw
public import Gsqg.Plane.RealStrip.SelectionBasic

@[expose] public section

/-! # Source estimates on the real correction space -/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateSourceAggregate

open Weighted (Front both)
open LateSpace (Params J)
open Correction (Space raw)

open LateContraction (ball energy)
export Gsqg.LateSourceAggregate
  (Source Scalar Cost Agrees Bounds Split mass_add mass_zero raise Price price price_regular
    price_common sum uniform_sum baseJ early baseI Residual subJ subI Remainder Leading
    base_strong base difference)
export Correction (Estimates)

variable {F : Front} {p : Params} {lam : ℝ → ℝ} {A : ℝ}

/-- A decomposition of the physical source at the origin and between
arbitrary points of the ball. The number of difference terms permits a
single estimate of the two shear terms. -/
theorem aggregate {f : Space F p → Source F} (hA : 0 ≤ A)
    (hl : ∀ s ∈ Icc p.a (-p.T), 0 ≤ lam s)
    (h₀ : ∃ r : Fin 7 → Source F, Agrees p (f 0) (∑ i, r i) ∧ ∀ i, Residual p lam (r i))
    (hD : ∀ u y, ‖u‖ ≤ ball p.Q → ‖y‖ ≤ ball p.Q →
      ∃ (g : Source F) (m : ℕ) (t : Fin m → Source F), m ≤ 5 ∧
      Agrees p (f u-f y) (g + ∑ i, t i) ∧
      Leading p lam g A ‖u-y‖ (energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw (u-y))) ∧
      ∀ i, Remainder p lam (t i) ‖u-y‖) :
    Estimates p lam (A+2) f := by
  constructor
  · obtain ⟨r,he,h⟩ := h₀
    exact base r he hl h
  intro u y hu hy
  obtain ⟨g,m,t,hm,he,hg,ht⟩ := hD u y hu hy
  exact difference hm (Correction.energy_nonneg (u-y)) hA (norm_nonneg _) t he hl hg ht

end Gsqg.Plane.RealStrip.LateSourceAggregate
