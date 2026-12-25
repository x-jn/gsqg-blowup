module

public import Gsqg.MainStrip
public import Gsqg.OuterReduction
public import Gsqg.ComparisonSolvable

@[expose] public section

/-! # The common choice for the two strip hypotheses and the outer theorem -/

namespace Gsqg
open Filter CriticalBand
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

/-- On one front and one inverse branch we have the unrestricted strip
statements and the assignments needed for the product-space argument.
The final clause keeps the series witness at every large base scale. -/
theorem co_hyp {α : ℝ} (ha : 0 < α) (hu : α < 1) :
    ∃ k r q c C ε t U : ℝ, ∃ S : UniformSelection.Selection ha hu k r q c C ε t U,
    ∃ P : Weighted.Front, ∃ hP : P.ε ≤ ε, ∃ hf : Thin α P,
    GeneralStrip.Statement S P hP hf ∧
    FirstStageAllowed.Statement α (3/4*t) U (S.data P hP hf).frequency ∧
    (∃ he : P.ε ≤ 1/10, ∃ p q : ℝ, 0 < p ∧ p ≤ q ∧
        Outer.FirstReady P he α (3/4*t) U p q) ∧
    (∀ hlo : 0 < 3/4*t, ∀ hlh : 3/4*t ≤ U,
        Outer.GeneralReady P α (3/4*t) U hlo hlh) ∧
    ∀ᶠ b : ℝ in atTop, Outer.Witness α b := by
  obtain ⟨k,r,q,c,C,ε,t,U,S⟩ := UniformSelection.selection ha hu
  obtain ⟨d₁,e₁,fg⟩ := GeneralStrip.selected S
  obtain ⟨d₂,e₂,ff⟩ := FirstStageAllowed.selected S
  obtain ⟨d₃,e₃,fr⟩ := Outer.first_ready S
  obtain ⟨d₄,e₄,gr⟩ := ComparisonSolvable.general S
  obtain ⟨d₅,e₅,hc⟩ := Outer.completion ha hu
  obtain ⟨P,h,hP,hf⟩ := S.compatible_front
    (lt_min e₁ (lt_min e₂ (lt_min e₃ (lt_min e₄ e₅))))
  simp only [le_min_iff] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  have hfr := fr P hf hP h₃
  have hgr := gr P h₄ hf
  refine ⟨k,r,q,c,C,ε,t,U,S,P,hP,hf,fg P h₁ hP hf,ff P hf hP h₂,hfr,hgr,?_⟩
  obtain ⟨he,p,v,hp,hv,hr⟩ := hfr
  have hl : 0 < 3/4*t := mul_pos (by norm_num) S.lower
  have hb : 3/4*t ≤ U := le_trans (by linarith [S.lower] : 3/4*t ≤ t)
    ((S.span P hf).1.trans (S.span P hf).2)
  exact hc P he h₅ _ _ hl hb hp hv hr (hgr hl hb)

end Gsqg
