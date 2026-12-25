module

public import Gsqg.ComparisonSolvableFamily
public import Gsqg.ComparisonActualStage

@[expose] public section

/-!
# Solvability at all levels of the comparison ladder

All four late profiles, both endpoint windows, and the spatial
regularity at the joining trace use the same selected correction.
The scale threshold may depend on the terminal derivative order.
-/

noncomputable section
namespace Gsqg.ComparisonSolvable

open Weighted (Front)
open CriticalBand (Thin)
open Outer (GeneralReady)
variable {α k r q a₀ A ψ t U : ℝ} {ha : 0 < α} {hu : α < 1}

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

theorem stages : ComparisonSolvableFamily.LocalSolvers := by
  intro a ha hu hd v n m n₆ n₇ γ c C τ c₀ lo f U D V N R Z C' CV Cw s I P he hf b
    A hx hm d w hc hc' hC ht ht' h₀ h₀' hsm hv hw hg hg' heq hb hlog horder hs
  exact ComparisonSolved.stage A hx hm d w hc hc' hC ht ht' h₀ h₀' hsm hv hw hg hg'
    heq hb hlog horder hs

theorem general (S : UniformSelection.Selection ha hu k r q a₀ A ψ t U) :
    ∃ η > 0, ∀ F : Front, F.ε ≤ η → Thin α F →
    ∀ hlo : 0 < 3/4*t, ∀ hlh : 3/4*t ≤ U, GeneralReady F α (3/4*t) U hlo hlh :=
  ComparisonSolvableFamily.general S stages

end Gsqg.ComparisonSolvable
