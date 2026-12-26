module

public import Gsqg.GeneralWindowsNorm
public import Gsqg.Plane.RealStrip.GeneralScale

@[expose] public section

/-!
# One selected frequency across all derivative orders

The common branch is the one selected before any strip path. The
perturbation parameter is the prescribed growth at the next scale.
At the same frequency one has the bound for the sum of the two
suprema, the contraction, and the terminal derivative estimates.
-/

noncomputable section
open Set Filter
namespace Gsqg.Plane.RealStrip.GeneralWindowsFrequency

open Weighted (Front)
open CriticalBand (Thin)
open StripTimes (nextScale)
open StripWave (mu)
open ComparisonLateOn (Λ)
open Gsqg.Plane.RealStrip.SourceCouplingPaid (actual_atTop)
open Gsqg.SourceCouplingPaid (A_nonneg)
open Gsqg.Plane.RealStrip.GeneralScale (Data exterior)
open Gsqg.GeneralWindowsNorm (Reserve reserve)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {α k r b a C₂ ψ t U : ℝ} {ha : 0 < α} {hu : α < 1}

/-- The price exponents are fixed before the derivative order. Only
the lower threshold on the scale can change with this order. -/
theorem uniform (S : UniformSelection.Selection ha hu k r b a C₂ ψ t U) :
    ∃ η > 0, ∃ hη : η ≤ ψ, ∀ F : Front, ∀ hF : F.ε ≤ η, ∀ hf : Thin α F,
    ∃ he : F.ε ≤ 1/10, ∀ {c C τ c₀ c₁ CV CM : ℝ},
    0 < c → 1 ≤ C → 0 < τ → 0 < c₀ → c₀ ≤ 1 → 0 < c₁ → c₀ ≤ c₁/16 →
    1 ≤ CV → 1 ≤ CM → ∃ R Z C' D V N : ℝ, ∃ n₆ n₇ : ℕ, 0 < V ∧ 0 ≤ N ∧ ∀ m : ℕ, 1 ≤ m →
    ∀ᶠ l : ℝ in atTop,
      let f := (S.data F (hF.trans hη) hf).frequency (mu (nextScale l))
      Reserve α c₀ U D N n₆ n₇ l ∧
      Data ha hu hf he l f c₀ c C τ U D V N R Z C' (3/4*t) c₁ CV CM n₆ n₇ m := by
  obtain ⟨d,hd,hd',Z,_,hp⟩ := RealStrip.ComparisonSourceScale.uniform S
  refine ⟨d,hd,hd',?_⟩
  intro F hF hf
  obtain ⟨C',_,R,_,h,V,N,hV,hN,hfamily⟩ := hp F hF hf
  refine ⟨h,?_⟩
  intro c C τ c₀ c₁ CV CM hc hC ht h₀ h₀' h₁ hle hv hm
  obtain ⟨D,_,hD⟩ := hfamily c₀ ⟨h₀,h₀'⟩ c hc C hC τ ht
  obtain ⟨n₆,n₇,hp⟩ := Gsqg.ComparisonScaleSelection.prices α D
  have hlo : 0 < 3/4*t := mul_pos (by norm_num) S.lower
  have hA := A_nonneg ha hu F h (3/4*t) U V N
  refine ⟨R,Z,C',D,V,N,n₆,n₇,hV,hN,?_⟩
  intro m hm'
  filter_upwards [reserve h₀ S.upper.le hN α D n₆ n₇,
    hD n₆ n₇ hp _ (add_nonneg hA zero_le_two) CM m hm',
    actual_atTop ha hu F h hlo h₀ U V N (Λ α) n₆ n₇,
    exterior ha hu F hv hm h₁ hlo h₀ hle U hV hN n₆ n₇,
    Gsqg.LateQuadraticMass.prices h₀ (3/4*t) U V N (Λ α) n₆ n₇] with l hR hscale hb hx hmass
  exact ⟨hR,hscale,hb,hx,hmass⟩

end Gsqg.Plane.RealStrip.GeneralWindowsFrequency

namespace Gsqg.Plane.RealStrip.GeneralWindowsNorm

open Weighted (Front)
open Gsqg.GeneralWindowsNorm (Reserve)

variable {α k r p a₀ C₂ ψ t U : ℝ} {ha : 0 < α} {hu : α < 1}

/-- One threshold for both the contraction and the full norm
comparison. The extra reserve has no effect on the exponents. -/
theorem uniform (S : UniformSelection.Selection ha hu k r p a₀ C₂ ψ t U) :
    ∃ η > 0, ∀ F : Front, F.ε ≤ η → ∀ hf : CriticalBand.Thin α F,
    ∃ he : F.ε ≤ 1/10, ∀ {c C τ c₀ c₁ CV CM : ℝ},
    0 < c → 1 ≤ C → 0 < τ → 0 < c₀ → c₀ ≤ 1 → 0 < c₁ → c₀ ≤ c₁/16 →
    1 ≤ CV → 1 ≤ CM → ∃ R Z C' D V N : ℝ, ∃ n₆ n₇ : ℕ, ∀ m : ℕ, 1 ≤ m →
    ∀ᶠ l : ℝ in atTop, Reserve α c₀ U D N n₆ n₇ l ∧ ∃ f : ℝ,
      GeneralScale.Data ha hu hf he l f c₀ c C τ U D V N R Z C' (3/4*t) c₁ CV CM n₆ n₇ m := by
  obtain ⟨η,hη,_,h⟩ := GeneralWindowsFrequency.uniform S
  refine ⟨η,hη,?_⟩
  intro F hF hf
  obtain ⟨he,h⟩ := h F hF hf
  refine ⟨he,?_⟩
  intro c C τ c₀ c₁ CV CM hc hC ht h₀ h₀' h₁ hle hv hm
  obtain ⟨R,Z,C',D,V,N,n₆,n₇,_,_,h⟩ := h hc hC ht h₀ h₀' h₁ hle hv hm
  refine ⟨R,Z,C',D,V,N,n₆,n₇,?_⟩
  intro m hm'
  filter_upwards [h m hm'] with _ h
  exact ⟨h.1,_,h.2⟩

end Gsqg.Plane.RealStrip.GeneralWindowsNorm
