module

public import Gsqg.ComparisonSourceScale
public import Gsqg.SourceCouplingPaid
public import Gsqg.LateSourceExterior

@[expose] public section

/-!
# Scale selection after computing the nonlinear coupling constant

The coupling bound is determined by the signed front and by the
previously chosen upper bounds on the wave and the tail. It does
not involve the clock, the slow solution or the derivative order.
The strip cutoff uses precisely the exponent Cw + 6.
-/

noncomputable section
open Set Filter
namespace Gsqg.ComparisonSolvableData

open Weighted (Front)
open CriticalBand (Thin)
open StripTimes (nextScale)
open StripWave (mu)
open ComparisonLateOn (Λ)
open ComparisonScaleSelection (Prices)
open SourceCouplingPaid (A Actual actual_atTop A_nonneg)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {α k r b a C₂ ψ t U c C τ c₀ lo f l R Z C' D V N CV Cw : ℝ}
  {F : Front} {ha : 0 < α} {hu : α < 1}
  {he : F.ε ≤ 1/10} {n₆ n₇ m : ℕ}

structure Data (ha : 0 < α) (hu : α < 1) (hf : Thin α F) (he : F.ε ≤ 1/10)
    (l f c₀ c C τ U D V N R Z C' lo Cw : ℝ) (n₆ n₇ m : ℕ) : Prop where
  scale : ComparisonSourceScale.Data ha hu hf he l f c₀ c C τ U D V N R Z C' lo
    (A ha hu F he lo U V N + 2) (Cw+6) n₆ n₇ m
  actual : Actual ha hu F he lo c₀ U V N (Λ α) n₆ n₇ l

theorem uniform (S : UniformSelection.Selection ha hu k r b a C₂ ψ t U) :
    ∃ η > 0, ∃ hη : η ≤ ψ, ∃ Z > 0, ∀ F : Front, ∀ hF : F.ε ≤ η, ∀ hf : Thin α F,
    ∃ C' ≥ 1, ∃ R > 0, ∃ he : F.ε ≤ 1/10, ∃ V N : ℝ, 0 < V ∧ 0 ≤ N ∧
      ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ c > (0:ℝ), ∀ C ≥ (1:ℝ), ∀ τ > (0:ℝ), ∃ D ≥ (0:ℝ),
      ∀ n₆ n₇ : ℕ, Prices α D n₆ n₇ → ∀ Cw : ℝ, ∀ m : ℕ, 1 ≤ m →
        ∀ᶠ l : ℝ in atTop,
          let f := (S.data F (hF.trans hη) hf).frequency (mu (nextScale l))
          Data ha hu hf he l f c₀ c C τ U D V N R Z C' (3/4*t) Cw n₆ n₇ m := by
  obtain ⟨d,hd,hd',Z,hZ,hp⟩ := ComparisonSourceScale.uniform S
  refine ⟨d,hd,hd',Z,hZ,?_⟩
  intro F hF hf
  obtain ⟨C',hC',R,hR,h,V,N,hV,hN,hfamily⟩ := hp F hF hf
  refine ⟨C',hC',R,hR,h,V,N,hV,hN,?_⟩
  intro c₀ hc₀ c hc C hC τ hτ
  obtain ⟨D,hD,hbody⟩ := hfamily c₀ hc₀ c hc C hC τ hτ
  refine ⟨D,hD,?_⟩
  intro n₆ n₇ hn Cw m hm
  have hlo : 0 < 3/4*t := mul_pos (by norm_num) S.lower
  have hA := A_nonneg ha hu F h (3/4*t) U V N
  filter_upwards [hbody n₆ n₇ hn _ (add_nonneg hA zero_le_two) (Cw+6) m hm,
    actual_atTop ha hu F h hlo hc₀.1 U V N (Λ α) n₆ n₇] with l hp hb
  exact ⟨hp,hb⟩

open LateSpace (Params)
open LateSourcePhysical (Potential)
open LateSourceExterior (physical)
open StripSourceSix (LateData)
open StripSourceAverage (Majorant)
open StripSourceResidual (start dilation)
open StripSourceTransfer (Coeff)
open SourceCutoffPrice (Matching)
open SourceQuadraticWindows (Physical)
open SourceCouplingSlow (loss)

/-- Exterior estimates on the same strip. Keeping the bandwidth proof
supplies both the kernel calculation and the physical realization. -/
def Exterior (ha : 0 < α) (hu : α < 1) (F : Front)
    (CV Cw c lo c₀ U V N : ℝ) (n₆ n₇ : ℕ) (l : ℝ) : Prop :=
    let C := ExteriorPotential.constant CV
    let m := Cw + 6
    ∃ hC : 0 < C, ∃ hm : 0 ≤ m, ∃ hlo : 0 < lo,
    ∃ hΞ : 2 * ExteriorSmooth.bandwidth C (StripSourceSix.count m l)
        (StripSourceSix.width α l) ≤ 1,
    ∀ (D : LateData α C ((α*c/2)/2) lo m l) {p : Params} (hs : p.a = start D)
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
    (hv : 1 ≤ CV) (hw : 2 ≤ Cw) (hc : 0 < c) (hlo : 0 < lo) (h₀ : 0 < c₀)
    (hsmall : c₀ ≤ ((α*c/2)/2)/16)
    (U : ℝ) (hV : 0 < V) (hN : 0 ≤ N) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop, Exterior ha hu F CV Cw c lo c₀ U V N n₆ n₇ l := by
  have hC := zero_lt_one.trans_le (ExteriorPotential.const_ge hv)
  have hm : 0 ≤ Cw+6 := by linarith
  have hc₁ : 0 < (α*c/2)/2 := by positivity
  have hA : 0 ≤ 8 * Real.exp (U/16) * (1+V) + N := by positivity
  have hB : 0 ≤ loss lo := by unfold loss; positivity
  filter_upwards [LateSourceExterior.actual ha hu hC hm hlo hc₁ h₀ hsmall hA hB
    F U (Λ α) n₆ n₇] with l h
  exact ⟨hC,hm,hlo,h⟩

end Gsqg.ComparisonSolvableData
