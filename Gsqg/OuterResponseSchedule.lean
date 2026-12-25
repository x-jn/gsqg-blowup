module

public import Gsqg.OuterResponse
public import Gsqg.ComparisonStability

@[expose] public section

/-! One schedule for both initial bound sequences and the derivative
used in the prediction, chosen before any exterior data. -/
noncomputable section

namespace Gsqg.Outer
open Set Filter StripSpace StripSpace.Parameters StripSource StripMap FirstStretch Scales

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

variable {α c C b lam c₀ β τ cA CA γ lo hi CV Cw : ℝ}
  {N : ℕ} {P : Weighted.Front} {he : P.ε ≤ 1/10} {first : ℕ → ℝ}
  {k : ℕ → ComparisonGeneral.Constants} {sch : OuterProfile.Schedule}

def Enabled (P : Weighted.Front) (he : P.ε ≤ 1/10)
    (k : ℕ → ComparisonGeneral.Constants) (α γ Cw b : ℝ) (sch : OuterProfile.Schedule) : Prop :=
  ∀ j : ℕ, let m := sch.order (L b (j+1))
           ComparisonStability.Extra P (k m) α m (L b j) ∧
           OuterProfile.Local P he (k m) α γ Cw m (L b j) ∧ 2 ≤ Q b (j+1)

theorem enable (P : Weighted.Front) (he : P.ε ≤ 1/10)
    (k : ℕ → ComparisonGeneral.Constants)
    (hα : 0 < α) (h1 : α < 1) (hγ : 0 < γ) (hw : 2 ≤ Cw) :
    ∃ sch : OuterProfile.Schedule, ∀ᶠ b : ℝ in atTop, Enabled P he k α γ Cw b sch := by
  exact OuterProfile.choose_with P he k hα h1 hγ hw
    (Extra := fun m l => ComparisonStability.Extra P (k m) α m l)
    (fun r => ComparisonStability.extra P he (k (r+2)) hα h1 (by omega))

variable {a : Parameters} {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {n : ℕ} {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}

theorem Enabled.realize (h : Enabled P he k α γ Cw b sch)
    (pa : a = OuterProfile.parameters sch α c C b lam N Cw first
      (EarlyFinal.referenceBound P he))
    (hw : 2 ≤ Cw)
    (build : let m := sch.order (L b (n+1))
             ComparisonStability.Extra P (k m) α m (L b n) →
             ∃ p : Profiles I P (k m) m c₀ lo hi, ∀ w, p.resolved he w → p.Control w cA CA β) :
    Nonempty (Realized s γ c₀ β cA CA lo hi GevreyBump.ρ CV Cw) := by
  subst a
  obtain ⟨hx,hl⟩ := h n
  obtain ⟨p,hp⟩ := build hx
  obtain ⟨r⟩ := p.produce he hw hl (fun x w h => OuterProfile.of_result sch rfl h.comparison) hp
  exact ⟨r.realize⟩

end Gsqg.Outer
