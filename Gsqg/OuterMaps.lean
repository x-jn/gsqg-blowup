module

public import Gsqg.OuterInputs

@[expose] public section

/-! Both analytic strip maps are evaluated on the assigned data. -/
noncomputable section
namespace Gsqg.Outer
open Set Filter StripSpace StripSpace.Parameters StripSource StripMap FirstStretch

variable {α γ cA CA β lo hi Cρ : ℝ} {ρ : ℝ → ℝ}

/-- Only one strip at a time is supplied to the induction. -/
structure Maps (a : Parameters) (ha : 0 < a.α) (hu : a.α < 1)
    (hd : StripData.Conclusions a.enlarge) (γ c C cA CA c₀ β lo hi τ : ℝ)
    (ρ : ℝ → ℝ) (CV Cw : ℝ) where
  f : ℝ
  range : f ∈ Icc lo hi
  first : ∀ v : Family a.enlarge (time (a.L 0)),
    FirstDatum (a := a) v γ → FirstStage a v γ cA CA f τ
  later : ∀ {v : Family a.enlarge (time (a.L 0))} {n : ℕ}
    {s : Stage (a := a) v ha hu hd c C τ n} (I : Inputs s γ ρ CV Cw),
    Response I c₀ β cA CA lo hi

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000 in
theorem outer_of_maps (ha : 0 < α) (hu : α < 1)
    (hcut : HeatCutoff.Cutoff ρ Cρ) (heven : ∀ t, ρ (-t) = ρ t)
    (hγ : 0 < γ) (hγ' : γ ≤ 1/16)
    (hcA : 0 < cA) (hCA : 0 < CA)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hβ : 0 ≤ β) :
    ∃ c C K : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 1 ≤ K ∧
    ∀ {τ c₀ CV Cw d u : ℝ}, 0 < τ → τ ≤ Stretch.window hi →
      0 < c₀ → c₀ ≤ 1 → K ≤ CV → 0 ≤ Cw → 0 < d → ∀ CN : ℝ,
    ∀ᶠ b : ℝ in atTop, ∀ lam ∈ Icc d u, ∀ N : ℕ, b ≤ N → (N : ℝ) ≤ b^CN →
      ∀ threshold : ℕ → ℝ, threshold 0 = 0 → ∀ R B,
      let a := selected α c C b lam N threshold R B
      ∃ (D : StripData.Conclusions a.enlarge), Regime a γ c C cA CA c₀ β lo hi τ ∧
        Ready a c C ∧
        (Maps a ha hu D γ c C cA CA c₀ β lo hi τ ρ CV Cw →
          ∃ x : a.enlarge.space, ∃ t : ℝ, t ≤ time b ∧
            BlowupAt α t (fun z => a.enlarge.series univ x z - mean (a.enlarge.series univ x))) := by
  obtain ⟨c,C,K,hc,hc',hC,hK,hsel⟩ :=
    choose_outer ha hu hcut heven hγ hγ' hcA hCA hlo hlh hβ
  refine ⟨c,C,K,hc,hc',hC,hK,?_⟩
  intro τ c₀ CV Cw d u ht ht' h₀ h₀' hv hw hd CN
  have hζ : 0 < α*c/2 := by positivity
  filter_upwards [hsel (u := u) ht ht' h₀ h₀' hv hw hd CN,
    supply_inputs (γ := γ) (c := c) (τ := τ) ha hu hcut hw hC (hK.trans hv),
    small_scales ha hζ C] with b h f g
  intro lam hl N hn hn' threshold hthr R B a
  obtain ⟨D,r,rr,hout⟩ := h lam hl N hn hn' threshold hthr R B
  have hs : Small a.enlarge C := g (2*α*C) lam N threshold R B
  have hfields := f (a := a) rfl rfl (ha := ha) (hu := hu) (hd := D) r.scales hs
  refine ⟨D,r,rr,fun m => hout ?_⟩
  exact ⟨m.f,m.range,fun v => m.first v (hfields v).1,
    fun v n s => (m.later ((hfields v).2 n s).some).realize⟩

end Gsqg.Outer
