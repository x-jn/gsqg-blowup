module

public import Gsqg.OuterChoices
public import Gsqg.FirstScale
public import Gsqg.ComparisonTerminalAssembly

@[expose] public section

/-! Combining both strip assignments with the outer contradiction for a single front. -/
noncomputable section
namespace Gsqg.Outer
open Set Filter StripSpace StripSource StripMap FirstStretch Scales
open StripVelocityCore (beta)
open ComparisonTerminalAssembly (rates)
open scoped Topology

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {α γ c C τ c₀ lo hi CV Cw cA CA f b lam : ℝ} {P : Weighted.Front}
  {he : P.ε ≤ 1/10}

def FirstReady (P : Weighted.Front) (he : P.ε ≤ 1/10) (α lo hi cA CA : ℝ) : Prop :=
  ∀ {c γ : ℝ}, 0 < c → 0 < γ → γ ≤ 1/16 → ∀ᶠ b : ℝ in atTop,
    ∃ f ∈ Icc lo hi, ∃ N : ℕ, b ≤ N ∧ (N : ℝ) ≤ b ^ FirstScale.countExponent α ∧
    ∃ first : ℕ → ℝ, ∀ (sch : OuterProfile.Schedule) (C Cw τ : ℝ) {p q : ℝ},
      p ≤ cA → CA ≤ q →
      Initial (Param sch α c C b f N Cw first P he) γ p q f τ

def GeneralReady (P : Weighted.Front) (α lo hi : ℝ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) : Prop :=
  ∀ {c C τ c₀ CV Cw γ : ℝ}, 0 < c → c ≤ 1 → ∀ hC : 1 ≤ C, 0 < τ → τ ≤ 1 →
    ∀ h₀ : 0 < c₀, c₀ ≤ 1 → c₀ ≤ ((α*c/2)/2)/16 → 1 ≤ CV → 2 ≤ Cw → 0 < γ → γ ≤ 1/16 →
    ∃ A : ℕ → ℝ → Prop, (∀ m : ℕ, 2 ≤ m → ∀ᶠ l : ℝ in atTop, A m l) ∧
    ∀ {a : Parameters}, a.α = α → a.c = a.α*c/2 → 2 ≤ a.L 0 → 8 ≤ Real.log (a.L 0) →
    ∀ {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
      (hc₁ : 0 < a.c/2),
      Solvable P a ha hu hd γ c C c₀ lo hi τ CV Cw (rates hc₁ h₀ hC hlo hlh) A

/-- The same parameter supplies both the raw series and the centered datum. -/
def Witness (α b : ℝ) : Prop :=
  ∃ a : Parameters, a.α = α ∧ a.L 0 = b ∧ StripData.Conclusions a.enlarge ∧
  ∃ x : a.enlarge.space, ∃ T : ℝ, T ≤ time b ∧
    BlowupAt α T (fun z => a.enlarge.series univ x z - mean (a.enlarge.series univ x))

theorem Witness.drop {b : ℝ} (h : Witness α b) :
    ∃ (f : Field) (T : ℝ), BlowupAt α T f := by
  obtain ⟨_,_,_,_,_,T,_,hT⟩ := h
  exact ⟨_,T,hT⟩

theorem completion (hα : 0 < α) (h₁ : α < 1) :
    ∃ εmax : ℝ, 0 < εmax ∧ ∀ P : Weighted.Front, ∀ he : P.ε ≤ 1/10, P.ε ≤ εmax →
    ∀ lo hi : ℝ, ∀ hlo : 0 < lo, ∀ hlh : lo ≤ hi,
    ∀ {cA CA : ℝ}, 0 < cA → cA ≤ CA → FirstReady P he α lo hi cA CA →
    GeneralReady P α lo hi hlo hlh →
    ∀ᶠ b : ℝ in atTop, Witness α b := by
  obtain ⟨ε,hε,h⟩ := later_choices hα h₁
  refine ⟨ε,hε,?_⟩
  intro P he hp lo hi hlo hlh cA CA hA hB hfirst hgen
  obtain ⟨p,q,hp',hq,hβ,hM⟩ := h P he hp lo hi hlo hlh
  let γ : ℝ := 1/16
  have hg : 0 < γ := by unfold γ; norm_num
  have hg' : γ ≤ 1/16 := le_rfl
  have hmin : 0 < min cA p := lt_min hA hp'
  have hmax : 0 < max CA q := (hA.trans_le hB).trans_le (le_max_left ..)
  obtain ⟨c,C,K,hc,hc',hC,hK,ho⟩ := outer_of_maps hα h₁
    GevreyBump.cutoff GevreyBump.even hg hg' hmin hmax hlo hlh hβ.le
  let τ := Stretch.window hi
  have ht : 0 < τ := by
    have hh := hlo.trans_le hlh
    unfold τ Stretch.window
    exact lt_min (by norm_num) (by positivity)
  have ht' : τ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hc₁ : 0 < (α*c/2)/2 := by positivity
  let c₀ := ((α*c/2)/2)/16
  have h₀ : 0 < c₀ := div_pos hc₁ (by norm_num)
  have h₀' : c₀ ≤ 1 := by
    have : α*c ≤ 1 := (mul_le_mul_of_nonneg_right h₁.le hc.le).trans (by simpa using hc')
    unfold c₀
    linarith
  have hw : 2 ≤ (2 : ℝ) := le_rfl
  let r := rates hc₁ h₀ hC hlo hlh
  obtain ⟨A,hA',hs⟩ := hgen hc hc' hC ht ht' h₀ h₀' le_rfl hK hw hg hg'
  obtain ⟨sch,hL⟩ := ladder P he hα h₁ hg hK hw r hA'
  have hin := ho (u := hi) ht le_rfl h₀ h₀' (le_refl K) (show (0:ℝ) ≤ 2 by norm_num)
    hlo (FirstScale.countExponent α)
  have hm := hM hc hC hK hw hg' ht ht' h₀ r.decay
  filter_upwards [hin,hm,hL,hfirst hc hg hg',eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 8] with b hh hm' hl hf hb hlog
  obtain ⟨f,hf,N,hn,hn',first,hfirst'⟩ := hf
  let a := Param sch α c C b f N 2 first P he
  obtain ⟨hd,_,_,hout⟩ := hh f hf N hn hn' sch.threshold sch.zero
    (OuterProfile.fixed b 2 first) (OuterProfile.common (EarlyFinal.referenceBound P he))
  have hsol : Solvable P a hα h₁ hd γ c C c₀ lo hi τ K 2 r A :=
    hs rfl rfl hb hlog hc₁
  have hlate : Later P he a hα h₁ hd γ c C (min cA p) (max CA q) c₀ lo hi τ K 2 r A :=
    hm' rfl rfl rfl rfl (min_le_right ..) (le_max_right ..) hsol
  obtain ⟨maps⟩ := hl.maps hw hb hlog ht.le ht' hf
    (hfirst' sch C 2 τ (min_le_left ..) (le_max_left ..)) hlate
  exact ⟨a,rfl,rfl,hd,hout maps⟩

end Gsqg.Outer
