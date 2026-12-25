module

public import Gsqg.OuterCompletion
public import Gsqg.FirstStageRestriction

@[expose] public section

/-! The first assigned family and the later families use the very same front. -/

noncomputable section
namespace Gsqg.Outer
open Set Filter
open UniformSelection (Selection)
open CriticalBand (Thin)
open scoped Topology

set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

variable {α k r b c C ε t U : ℝ} {ha : 0 < α} {hu : α < 1}

theorem first_ready (S : Selection ha hu k r b c C ε t U) :
    ∃ δ > 0, ∀ P : Weighted.Front, Thin α P → P.ε ≤ ε → P.ε ≤ δ →
    ∃ he : P.ε ≤ 1/10, ∃ p q : ℝ, 0 < p ∧ p ≤ q ∧ FirstReady P he α (3/4*t) U p q :=
  FirstStageRestriction.first_ready S

/-- It suffices to construct the general strip assignments on all
sufficiently thin fronts in the common family of physical bands. -/
theorem witnesses_of_general (S : Selection ha hu k r b c C ε t U)
    (hg : ∃ δ > 0, ∀ P : Weighted.Front, Thin α P → P.ε ≤ ε → P.ε ≤ δ →
      ∀ hlo : 0 < 3/4*t, ∀ hlh : 3/4*t ≤ U, GeneralReady P α (3/4*t) U hlo hlh) :
    ∀ᶠ b : ℝ in atTop, Witness α b := by
  obtain ⟨δ₁,h₁,hf⟩ := first_ready S
  obtain ⟨δ₂,h₂,hg'⟩ := hg
  obtain ⟨δ₃,h₃,hc⟩ := completion ha hu
  obtain ⟨P,hP,hε,ht⟩ := S.compatible_front (lt_min h₁ (lt_min h₂ h₃))
  obtain ⟨hP₁,hP'⟩ := le_min_iff.mp hP
  obtain ⟨hP₂,hP₃⟩ := le_min_iff.mp hP'
  obtain ⟨he,p,q,hp,hq,hfirst⟩ := hf P ht hε hP₁
  have hlo : 0 < 3/4*t := mul_pos (by norm_num) S.lower
  have hlh : 3/4*t ≤ U := by
    have hb := (S.span P ht).1.trans (S.span P ht).2
    linarith [S.lower]
  exact hc P he hP₃ _ _ hlo hlh hp hq hfirst (hg' P ht hε hP₂ hlo hlh)

end Gsqg.Outer
