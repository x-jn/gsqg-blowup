module

public import Gsqg.OuterOffer

@[expose] public section

/-! Uniform choice of fields, clocks and bounds for all later assigned strips. -/
noncomputable section

namespace Gsqg.Outer
open Set Filter StripSpace StripSource StripMap FirstStretch Scales
open ComparisonProfiles (Traces Rates)
open ComparisonExterior (Fields)
open StripVelocityCore (beta)
open StripMatrixAssigned (Oriented Matrices)
open ComparisonStability (Extra)
open scoped Topology

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {α γ c C τ c₀ lo hi CV Cw cA CA f b lam : ℝ} {P : Weighted.Front}
  {a : Parameters} {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {n m N : ℕ} {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {r : Rates (a.c/2) C lo hi} {d : Fields I}
  {u : ComparisonClock.Clock s c₀ lo hi f}
  {Z Y : a.enlarge.space → LevelGraph.Point → ℝ}
  {he : P.ε ≤ 1/10} {sch : OuterProfile.Schedule} {first : ℕ → ℝ}



variable {A : ℕ → ℝ → Prop}
  {R : Rates ((α*c/2)/2) C lo hi}


def Solvable (P : Weighted.Front) (a : Parameters)
    (ha : 0 < a.α) (hu : a.α < 1) (hd : StripData.Conclusions a.enlarge)
    (γ c C c₀ lo hi τ CV Cw : ℝ) (r : Rates (a.c/2) C lo hi)
    (A : ℕ → ℝ → Prop) : Prop :=
  ∀ {v : Family a.enlarge (time (a.L 0))} {n : ℕ} {s : Stage (a := a) v ha hu hd c C τ n}
    (I : Inputs s γ GevreyBump.ρ CV Cw) (m : ℕ), 2 ≤ m → A m (L (a.L 0) n) →
    ComparisonSpectral.Local P m a.α C CV Cw lo hi (L (a.L 0) n) →
    ∀ d : Fields I, (∀ f ∈ Icc lo hi, Nonempty (ComparisonClock.Clock s c₀ lo hi f)) →
    ∃ f, ∃ u : ComparisonClock.Clock s c₀ lo hi f, LateOn P r m d u

variable {p q : ℝ}

/-- The lower and upper constants can be fixed before choosing the growth
parameters or the terminal decay rate. -/
theorem later_choices (hα : 0 < α) (h₁ : α < 1) :
    ∃ εmax : ℝ, 0 < εmax ∧ ∀ P : Weighted.Front, ∀ he : P.ε ≤ 1/10, P.ε ≤ εmax →
    ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
    ∃ cA CA : ℝ, 0 < cA ∧ cA ≤ CA ∧ 0 < beta α P.ε (Weighted.p P) ∧
    ∀ {c C CV Cw γ τ c₀ η : ℝ}, 0 < c → 1 ≤ C → 1 ≤ CV → 2 ≤ Cw →
      γ ≤ 1/16 → 0 < τ → τ ≤ 1 → 0 < c₀ → 0 < η →
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters}, a.α = α → a.L 0 = b → a.c = a.α*c/2 →
    ∀ {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
      {r : Rates (a.c/2) C lo hi} {A : ℕ → ℝ → Prop} {p q : ℝ},
      r.perturbation = η → p ≤ cA → CA ≤ q →
      Solvable P a ha hu hd γ c C c₀ lo hi τ CV Cw r A →
      Later P he a ha hu hd γ c C p q c₀ lo hi τ CV Cw r A := by
  obtain ⟨ε,hε,h⟩ := StripMatrixAssigned.uniform hα h₁
  refine ⟨ε,hε,?_⟩
  intro P he he' lo hi hlo hlh
  obtain ⟨cA,CA,hA,hB,hβ,hM⟩ := h P he he' lo hi hlo hlh
  refine ⟨cA,CA,hA,hB,hβ,?_⟩
  intro c C CV Cw γ τ c₀ η hc hC hv hw hg ht ht' hc₀ hη
  filter_upwards [ComparisonClock.uniform hα h₁ hc hC hlo hlh ht ht' hc₀,
    ComparisonExterior.uniform hα h₁ hv hw hg, hM C Cw c c₀ τ η hC hc hc₀ ht ht' hη]
    with b hk hd' hm
  intro a haα hab hac ha hu hd r A p q hr hp hq hs v n s I m h₂ hA' hloc
  obtain ⟨d⟩ := hd' haα hab I
  obtain ⟨f,u,hl⟩ := hs I m h₂ hA' hloc d (hk haα hab s)
  refine ⟨f,d,u,?_,hl⟩
  intro Z Y htr ho w hw'
  exact (hm haα hab hac htr hr ho w hw').weaken hp hq

end Gsqg.Outer
