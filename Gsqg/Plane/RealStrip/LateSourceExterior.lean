module

public import Gsqg.Plane.RealStrip.LateSourceExterior.Base
public import Gsqg.Plane.RealStrip.LateSourcePhysical

@[expose] public section

/-!
# Full exterior potential in the physical source, Lemma 5.8

Both residual estimates and the difference estimate use one potential,
evaluated with the same inverse clock before removing the output atom.
-/
noncomputable section

open Set Filter
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateSourceExterior

open Weighted (Front)
open LateSpace (Params)
open Gsqg.Plane.RealStrip.LateSourcePhysical (Potential)
open Gsqg.LateSourcePhysical (exterior_difference)
open StripSourceSix (LateData)
open StripSourceAverage (Majorant)
open StripSourceResidual (start dilation)
open Gsqg.StripSourceTransfer (Coeff)
open Gsqg.SourceCutoffPrice (Matching)
open Gsqg.SourceQuadraticWindows (Physical)

set_option maxHeartbeats 850000
set_option maxRecDepth 6000

variable {α C c₀ c₁ Cb A m lo : ℝ}

/-- The same physical exterior supplies the initial source splitting
and the Lipschitz bound at every pair of points of the contraction ball.
The threshold is independent of the choice of late data. -/
theorem actual (hα : 0 < α) (ha : α < 1) (hC : 0 < C) (hm : 0 ≤ m)
    (hlo : 0 < lo) (hc₁ : 0 < c₁) (hc : 0 < c₀) (h₀ : c₀ ≤ c₁/16)
    (hA : 0 ≤ A) (hB : 0 ≤ Cb) (F : Front) (hi Λ : ℝ) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop,
    ∃ hΞ : 2 * ExteriorSmooth.bandwidth C (StripSourceSix.count m l)
        (StripSourceSix.width α l) ≤ 1,
    ∀ (D : LateData α C c₁ lo m l) {p : Params} (hs : p.a = start D)
      {shear : ℝ → ℝ} {B : Icc (start D) 0 → Coeff F}
      {x : ℝ → ℤ → SourceTail.J F 1} {G : Majorant} {g : ℤ → ℝ},
    D.f ≤ hi → Matching p l D.f →
    Physical p c₀ D.f Λ n₆ n₇ (dilation D) shear →
    StripSourceResidual.Data D F c₀ Cb A n₆ n₇ p.ρ B x G g →
    let d := D.input hα ha hC hm hlo hΞ
    ∀ R : Potential F p, R.exterior = physical D hs d B x →
      Potential.Exterior p (dilation D) R := by
  filter_upwards [SourceCutoffPrice.reserve,
    StripSourceResidual.exterior_residuals hα ha hC hm hlo hc₁ h₀ hA hB,
    StripSourceTransfer.actual hα ha hC hm hlo hc₁ hc hB F hi Λ A n₆ n₇]
    with l hr h₁ h₂
  obtain ⟨hΞ,hr₀⟩ := h₁
  obtain ⟨_,hd⟩ := h₂
  refine ⟨hΞ,?_⟩
  intro D p hs shear B x G g hf hp w H d R hR
  have r := hr p hp.Q hp.L
  constructor
  · obtain ⟨hμ,ht,hh,hb,hω⟩ := clock hp w
    obtain ⟨h₆,h₇,_,g₆,g₇⟩ := hr₀ H
    refine ⟨_,_,?_,adapted hp r hs hμ ht hh hb hω w.seven h₆ g₆,
      adapted hp r hs hμ ht hh hb hω w.seven h₇ g₇⟩
    rw [hR]
    exact physical_zero D hs d H
  · intro u v hu hv
    obtain ⟨hM,U,hU,_⟩ := hd D hs hf hp w H u v hu hv
    rw [hR,physical_sub]
    exact exterior_difference r hp.Q hp.L (norm_nonneg _) hM ⟨U,hU⟩

end Gsqg.Plane.RealStrip.LateSourceExterior
