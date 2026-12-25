module

public import Gsqg.RealizedComparison

@[expose] public section

/-! Choose the outer constants before the large initial scale. -/
noncomputable section
namespace Gsqg.Outer
open Set Filter StripSpace StripSpace.Parameters StripSource StripMap FirstStretch

variable {α γ cA CA β lo hi Cρ : ℝ} {ρ : ℝ → ℝ}

/-- Only one strip at a time is supplied to the induction. -/
structure Supply (a : Parameters) (ha : 0 < a.α) (hu : a.α < 1)
    (hd : StripData.Conclusions a.enlarge) (γ c C cA CA c₀ β lo hi τ : ℝ)
    (ρ : ℝ → ℝ) (CV Cw : ℝ) where
  f : ℝ
  range : f ∈ Icc lo hi
  first : ∀ v : Family a.enlarge (time (a.L 0)), FirstStage a v γ cA CA f τ
  later : ∀ (v : Family a.enlarge (time (a.L 0))) (n : ℕ)
    (s : Stage (a := a) v ha hu hd c C τ n), Realized s γ c₀ β cA CA lo hi ρ CV Cw

def selected (α c C b lam : ℝ) (N : ℕ) (threshold : ℕ → ℝ)
    (R : ℕ → ℕ → ℝ) (B : ℕ → ℝ) :=
  StripData.baseParameters α (α*c/2) (2*α*C) b lam N threshold R B

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000 in
theorem choose_outer (ha : 0 < α) (hu : α < 1)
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
        (Supply a ha hu D γ c C cA CA c₀ β lo hi τ ρ CV Cw →
          ∃ x : a.enlarge.space, ∃ t : ℝ, t ≤ time b ∧
            BlowupAt α t (fun z => a.enlarge.series univ x z - mean (a.enlarge.series univ x))) := by
  obtain ⟨c,C,hc,hc',hC,hst⟩ := LaterStretch.stretching hcA hCA hlo hlh hβ
  obtain ⟨K,hK,hcomparison⟩ := realized_comparisons ha hu hcut heven hγ hγ'
  refine ⟨c,C,K,hc,hc',hC,hK,?_⟩
  intro τ c₀ CV Cw d u ht ht' h₀ h₀' hv hw hd CN
  have hhalf : τ ≤ 1/2 := ht'.trans (min_le_left _ _)
  have hζ : 0 < α*c/2 := by positivity
  have hcC : α*c/2 ≤ 2*α*C := by nlinarith
  filter_upwards [hst α τ c₀ ha hu ht ht' h₀ h₀',
    hcomparison (c := c) (cA := cA) (lo := lo) (hi := hi) (β := β) (c₀ := c₀)
      hv hd hC hζ hw CN hCA ht hhalf,
    FirstPlateau.eventually_small α CN hζ hd hγ hγ',
    StripData.outer_data ha hu hζ hcC hd u CN, scales_ready ha hu hc hC,
    eventually_gt_atTop 1, eventually_ge_atTop u, eventually_ge_atTop (2*CA)]
    with b hs htest hsmall hdata hready hb hbu hcap
  intro lam hl N hn hn' threshold hthr R B a
  have hp : 0 < (N : ℝ) := (zero_lt_one.trans hb).trans_le hn
  have hd' : d/b^CN ≤ lam/N := div_le_div₀ (hd.trans_le hl.1).le hl.1 hp hn'
  have hδ : lam/N ≤ 1 := (div_le_one hp).mpr ((hl.2.trans hbu).trans hn)
  have D : StripData.Conclusions a.enlarge := hdata lam hl.1 hl.2 N hn hn' threshold R B
  have rr : Ready a c C := hready lam N threshold hthr R B
  have r : Regime a γ c C cA CA c₀ β lo hi τ :=
    ⟨hb,hs.2.1,rfl,ht,hhalf,hγ,hγ',hδ,hsmall a.enlarge rfl rfl rfl hd',hCA,hcap,
      hs.2.2.1,hs.2.2.2⟩
  refine ⟨D,r,rr,?_⟩
  intro H
  exact Construction.witness (a := a) ha hu D rr hζ hb r.scale hc
    (fun v => assemble r (H.first v) H.range (H.later v))
    fun v => htest (a := a) rfl rfl rfl hp hn' hl.1 rfl r rr (H.first v) H.range (H.later v)

end Gsqg.Outer
