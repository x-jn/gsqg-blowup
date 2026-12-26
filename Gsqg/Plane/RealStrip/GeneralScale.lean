module

public import Gsqg.Plane.RealStrip.ComparisonSourceScale
public import Gsqg.Plane.RealStrip.SourceCouplingPaid
public import Gsqg.Plane.RealStrip.LateSourceExterior
public import Gsqg.LateQuadraticMass

@[expose] public section

/-!
# Source estimates at one frequency for all real data

The moving graph and the exterior composition are evaluated on
the same real correction ball. The exterior exponent and the cutoff
exponent remain independent, with the original bound c₀ ≤ c₁/16.
-/

noncomputable section
open Set Filter
namespace Gsqg.Plane.RealStrip.GeneralScale

open Weighted (Front)
open CriticalBand (Thin)
open StripTimes (nextScale)
open StripWave (mu)
open Gsqg.ComparisonLateOn (Λ)
open Gsqg.SourceCouplingPaid (A A_nonneg)
open Gsqg.Plane.RealStrip.SourceCouplingPaid (Actual actual_atTop)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {α k r b a C₂ ψ t U c C τ c₀ c₁ lo f l R Z C' D V N CV CM : ℝ}
  {F : Front} {ha : 0 < α} {hu : α < 1}
  {he : F.ε ≤ 1/10} {n₆ n₇ m : ℕ}

open LateSpace (Params)
open Gsqg.Plane.RealStrip.LateSourcePhysical (Potential)
open Gsqg.Plane.RealStrip.LateSourceExterior (physical)
open StripSourceSix (LateData)
open StripSourceAverage (Majorant)
open StripSourceResidual (start dilation)
open Gsqg.StripSourceTransfer (Coeff)
open Gsqg.SourceCutoffPrice (Matching)
open Gsqg.SourceQuadraticWindows (Physical)
open Gsqg.SourceCouplingSlow (loss)

/-- Exterior estimates on the same strip. Keeping the bandwidth proof
supplies both the kernel calculation and the physical realization. -/
def Exterior (ha : 0 < α) (hu : α < 1) (F : Front)
    (CV CM c₁ lo c₀ U V N : ℝ) (n₆ n₇ : ℕ) (l : ℝ) : Prop :=
    let C := Gsqg.ExteriorPotential.constant CV
    let m := CM
    ∃ hC : 0 < C, ∃ hm : 0 ≤ m, ∃ hlo : 0 < lo,
    ∃ hΞ : 2 * ExteriorSmooth.bandwidth C (StripSourceSix.count m l)
        (StripSourceSix.width α l) ≤ 1,
    ∀ (D : LateData α C c₁ lo m l) {p : Params} (hs : p.a = start D)
      {shear : ℝ → ℝ} {B : Icc (start D) 0 → Coeff F}
      {x : ℝ → ℤ → SourceTail.J F 1} {G : Majorant} {g : ℤ → ℝ},
    D.f ≤ U → Matching p l D.f →
    Physical p c₀ D.f (Λ α) n₆ n₇ (dilation D) shear →
    StripSourceResidual.Data D F c₀ (loss lo) (8 * Real.exp (U/16) * (1+V) + N)
      n₆ n₇ p.ρ B x G g →
    let d := D.input ha hu hC hm hlo hΞ
    ∀ R : Potential F p, R.exterior = physical D hs d B x →
      Potential.Exterior p (dilation D) R

theorem exterior (ha : 0 < α) (hu : α < 1) (F : Front)
    (hv : 1 ≤ CV) (hw : 1 ≤ CM) (hc₁ : 0 < c₁) (hlo : 0 < lo) (h₀ : 0 < c₀)
    (hsmall : c₀ ≤ c₁/16)
    (U : ℝ) (hV : 0 < V) (hN : 0 ≤ N) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop, Exterior ha hu F CV CM c₁ lo c₀ U V N n₆ n₇ l := by
  have hC := zero_lt_one.trans_le (Gsqg.ExteriorPotential.const_ge hv)
  have hm : 0 ≤ CM := zero_le_one.trans hw
  have hA : 0 ≤ 8 * Real.exp (U/16) * (1+V) + N := by positivity
  have hB : 0 ≤ loss lo := by unfold loss; positivity
  filter_upwards [RealStrip.LateSourceExterior.actual ha hu hC hm hlo hc₁ h₀ hsmall hA hB
    F U (Λ α) n₆ n₇] with l h
  exact ⟨hC,hm,hlo,h⟩

/-- All the late estimates hold for this same frequency and slab. -/
structure Data (ha : 0 < α) (hu : α < 1) (hf : Thin α F) (he : F.ε ≤ 1/10)
    (l f c₀ c C τ U D V N R Z C' lo c₁ CV CM : ℝ) (n₆ n₇ m : ℕ) : Prop where
  scale : RealStrip.ComparisonSourceScale.Data ha hu hf he l f c₀ c C τ U D V N R Z C' lo
    (A ha hu F he lo U V N + 2) CM n₆ n₇ m
  actual : Actual ha hu F he lo c₀ U V N (Λ α) n₆ n₇ l
  exterior : Exterior ha hu F CV CM c₁ lo c₀ U V N n₆ n₇ l
  prices : Gsqg.LateQuadraticMass.Prices lo U V N (Λ α) c₀ n₆ n₇ l

/-- The price exponents are fixed before the derivative order. Only
the lower threshold on the scale can change with this order. -/
theorem uniform (S : UniformSelection.Selection ha hu k r b a C₂ ψ t U) :
    ∃ η > 0, ∀ F : Front, F.ε ≤ η → ∀ hf : Thin α F,
    ∃ he : F.ε ≤ 1/10, ∀ {c C τ c₀ c₁ CV CM : ℝ},
    0 < c → 1 ≤ C → 0 < τ → 0 < c₀ → c₀ ≤ 1 → 0 < c₁ → c₀ ≤ c₁/16 →
    1 ≤ CV → 1 ≤ CM → ∃ R Z C' D V N : ℝ, ∃ n₆ n₇ : ℕ, ∀ m : ℕ, 1 ≤ m →
    ∀ᶠ l : ℝ in atTop, ∃ f : ℝ,
      Data ha hu hf he l f c₀ c C τ U D V N R Z C' (3/4*t) c₁ CV CM n₆ n₇ m := by
  obtain ⟨d,hd,_,Z,_,hp⟩ := RealStrip.ComparisonSourceScale.uniform S
  refine ⟨d,hd,?_⟩
  intro F hF hf
  obtain ⟨C',_,R,_,h,V,N,hV,hN,hfamily⟩ := hp F hF hf
  refine ⟨h,?_⟩
  intro c C τ c₀ c₁ CV CM hc hC ht h₀ h₀' h₁ hle hv hm
  obtain ⟨D,_,hD⟩ := hfamily c₀ ⟨h₀,h₀'⟩ c hc C hC τ ht
  obtain ⟨n₆,n₇,hp⟩ := ComparisonScaleSelection.prices α D
  have hlo : 0 < 3/4*t := mul_pos (by norm_num) S.lower
  have hA := A_nonneg ha hu F h (3/4*t) U V N
  refine ⟨R,Z,C',D,V,N,n₆,n₇,?_⟩
  intro m hm'
  filter_upwards [hD n₆ n₇ hp _ (add_nonneg hA zero_le_two) CM m hm',
    actual_atTop ha hu F h hlo h₀ U V N (Λ α) n₆ n₇,
    exterior ha hu F hv hm h₁ hlo h₀ hle U hV hN n₆ n₇,
    Gsqg.LateQuadraticMass.prices h₀ (3/4*t) U V N (Λ α) n₆ n₇] with l hscale hb hx hmass
  exact ⟨_,hscale,hb,hx,hmass⟩

end Gsqg.Plane.RealStrip.GeneralScale
