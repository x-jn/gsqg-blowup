module

public import Gsqg.Plane.RealStrip.LateSourceExterior.Comparison
public import Gsqg.GeneralScale

@[expose] public section

/-! # Uniform exterior cost for comparison at a common correction -/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralAssignedExterior
open Set Filter
open Weighted (Front)
open Gsqg.ComparisonLateOn (Λ)
open StripTimes (epsilon)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {α lo c₀ c₁ CV CM V N : ℝ}

def cost (lo U V N : ℝ) :=
  32 * (8 * Real.exp (U/16) * (1+V) + N + 3) * (1+lo⁻¹)

theorem cost_nonneg (hlo : 0 < lo) (U : ℝ) (hV : 0 ≤ V) (hN : 0 ≤ N) :
    0 ≤ cost lo U V N := by
  unfold cost
  positivity

open LateSpace (Params)
open Gsqg.Plane.RealStrip.LateSourceExterior (physical)
open StripSourceSix (LateData)
open StripSourceAverage (Majorant)
open StripSourceResidual (start dilation)
open Gsqg.StripSourceTransfer (Coeff)
open Gsqg.SourceCutoffPrice (Matching)
open Gsqg.SourceQuadraticWindows (Physical)
open Gsqg.SourceCouplingSlow (loss)

def Comparison (ha : 0 < α) (hu : α < 1) (F : Front)
    (CV CM c₁ lo c₀ U V N : ℝ) (n₆ n₇ : ℕ) (l : ℝ) : Prop :=
    let C := Gsqg.ExteriorPotential.constant CV
    let m := CM
    ∃ hC : 0 < C, ∃ hm : 0 ≤ m, ∃ hlo : 0 < lo,
    ∀ hΞ : 2 * ExteriorSmooth.bandwidth C (StripSourceSix.count m l)
        (StripSourceSix.width α l) ≤ 1,
    ∀ (D : LateData α C c₁ lo m l) {p : Params} (hs : p.a = start D)
      {shear : ℝ → ℝ} {B : Icc (start D) 0 → Coeff F}
      {x : ℝ → ℤ → SourceTail.J F 1} {G : Majorant} {g : ℤ → ℝ},
    D.f ≤ U → Matching p l D.f →
    Physical p c₀ D.f (Λ α) n₆ n₇ (dilation D) shear →
    StripSourceResidual.Data D F c₀ (loss lo) (8 * Real.exp (U/16) * (1+V) + N)
      n₆ n₇ p.ρ B x G g →
    let d := D.input ha hu hC hm hlo hΞ
    ∀ z : Correction.Space F p, ‖z‖ ≤ LateContraction.ball p.Q →
      LateSourceExterior.WindowPrice p (dilation D) (physical D hs d B x z)
        (cost lo U V N * epsilon l ^ 2 * p.Q ^ SourceCutoff.power n₇)

theorem comparison (ha : 0 < α) (hu : α < 1) (F : Front)
    (hv : 1 ≤ CV) (hw : 1 ≤ CM) (hc₁ : 0 < c₁) (hlo : 0 < lo) (h₀ : 0 < c₀)
    (hsmall : c₀ ≤ c₁/16)
    (U : ℝ) (hV : 0 < V) (hN : 0 ≤ N) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop, Comparison ha hu F CV CM c₁ lo c₀ U V N n₆ n₇ l := by
  have hC := zero_lt_one.trans_le (Gsqg.ExteriorPotential.const_ge hv)
  have hm : 0 ≤ CM := zero_le_one.trans hw
  have hA : 0 ≤ 8 * Real.exp (U/16) * (1+V) + N := by positivity
  have hB : 0 ≤ loss lo := by unfold loss; positivity
  filter_upwards [RealStrip.LateSourceExterior.comparison ha hu hC hm hlo hc₁ h₀ hsmall hA hB
    F U (Λ α) n₆ n₇] with l h
  exact ⟨hC,hm,hlo,h⟩

end Gsqg.Plane.RealStrip.GeneralAssignedExterior
