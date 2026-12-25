module

public import Gsqg.OuterLadder
public import Gsqg.OuterRelax

@[expose] public section

/-! The assigned family for the first and all later responses. -/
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

def Later (P : Weighted.Front) (he : P.ε ≤ 1/10) (a : Parameters)
    (ha : 0 < a.α) (hu : a.α < 1) (hd : StripData.Conclusions a.enlarge)
    (γ c C cA CA c₀ lo hi τ CV Cw : ℝ) (r : Rates (a.c/2) C lo hi)
    (A : ℕ → ℝ → Prop) : Prop :=
  ∀ {v : Family a.enlarge (time (a.L 0))} {n : ℕ} {s : Stage (a := a) v ha hu hd c C τ n}
    (I : Inputs s γ GevreyBump.ρ CV Cw) (m : ℕ), 2 ≤ m → A m (L (a.L 0) n) →
    ComparisonSpectral.Local P m a.α C CV Cw lo hi (L (a.L 0) n) →
    ∃ f : ℝ, ∃ d : Fields I, ∃ u : ComparisonClock.Clock s c₀ lo hi f,
      Derivatives P he r m cA CA d u ∧ LateOn P r m d u

def Initial (a : Parameters) (γ cA CA f τ : ℝ) : Prop :=
  ∀ v : Family a.enlarge (time (a.L 0)), FirstDatum (a := a) v γ →
    Nonempty (FirstStage a v γ cA CA f τ)


theorem Ladder.maps (h : Ladder P he α c C CV Cw lo hi γ b R A sch)
    (hw : 2 ≤ Cw) (hb : 2 ≤ b) (hlog : 8 ≤ Real.log b) (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    {ha : 0 < α} {hu : α < 1} {hd : StripData.Conclusions (Param sch α c C b lam N Cw first P he).enlarge}
    (hf : lam ∈ Icc lo hi) (h₀ : Initial (Param sch α c C b lam N Cw first P he) γ cA CA lam τ)
    (h₁ : Later P he (Param sch α c C b lam N Cw first P he) ha hu hd γ c C cA CA c₀ lo hi τ CV Cw R A) :
    Nonempty (Maps (Param sch α c C b lam N Cw first P he) ha hu hd γ c C cA CA c₀ (beta α P.ε (Weighted.p P))
      lo hi τ GevreyBump.ρ CV Cw) := by
  refine ⟨lam,hf,fun v hv => (h₀ v hv).some,?_⟩
  intro v n s I
  apply Classical.choice
  obtain ⟨hx,_,hs⟩ := h.2 n
  obtain ⟨f,d,u,hdv,hl⟩ := h₁ I _ (sch.order_ge_two _) hx hs
  exact h.stage hw hb hlog ht ht' I d u hdv (fun _ _ => hl)

end Gsqg.Outer
