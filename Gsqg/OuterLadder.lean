module

public import Gsqg.OuterGraph
public import Gsqg.ComparisonSpectralLimit

@[expose] public section

/-! A uniform order for the slow solution, early transport
and the remaining late-time estimates. -/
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


def Ladder (P : Weighted.Front) (he : P.ε ≤ 1/10)
    (α c C CV Cw lo hi γ b : ℝ) (r : Rates ((α*c/2)/2) C lo hi)
    (A : ℕ → ℝ → Prop) (sch : OuterProfile.Schedule) : Prop :=
  Enabled P he (r.k α Cw) α γ Cw b sch ∧ ∀ n : ℕ,
    let m := sch.order (L b (n+1))
    A m (L b n) ∧ ComparisonSlow.Local P m α C CV Cw lo hi (L b n) ∧
      ComparisonSpectral.Local P m α C CV Cw lo hi (L b n)

variable {A : ℕ → ℝ → Prop}

theorem ladder (P : Weighted.Front) (he : P.ε ≤ 1/10)
    (hα : 0 < α) (h1 : α < 1) (hγ : 0 < γ) (hV : 1 ≤ CV) (hw : 2 ≤ Cw)
    (r : Rates ((α*c/2)/2) C lo hi)
    (h : ∀ m : ℕ, 2 ≤ m → ∀ᶠ l : ℝ in atTop, A m l) :
    ∃ sch, ∀ᶠ b : ℝ in atTop, Ladder P he α c C CV Cw lo hi γ b r A sch := by
  obtain ⟨sch,hs⟩ := OuterProfile.choose_with P he (r.k α Cw) hα h1 hγ hw
    (Extra := fun m l => Extra P (r.k α Cw m) α m l ∧ A m l ∧
      ComparisonSlow.Local P m α C CV Cw lo hi l ∧ ComparisonSpectral.Local P m α C CV Cw lo hi l)
    (fun j => (ComparisonStability.extra P he _ hα h1 (by omega : 2 ≤ j+2)).and
      ((h (j+2) (by omega)).and (ComparisonSpectralLimit.local_bounds P he _ hα h1
        r.constant hV hw r.positive r.range)))
  refine ⟨sch,?_⟩
  filter_upwards [hs] with b hb
  exact ⟨fun j => ⟨(hb j).1.1,(hb j).2⟩,fun j => (hb j).1.2⟩

variable {R : Rates ((α*c/2)/2) C lo hi}

abbrev Param (sch : OuterProfile.Schedule) (α c C b lam : ℝ) (N : ℕ) (Cw : ℝ)
    (first : ℕ → ℝ) (P : Weighted.Front) (he : P.ε ≤ 1/10) :=
  OuterProfile.parameters sch α c C b lam N Cw first (EarlyFinal.referenceBound P he)

theorem Enabled.response {k : ℕ → ComparisonGeneral.Constants} {β : ℝ} (h : Enabled P he k α γ Cw b sch)
    (pa : a = OuterProfile.parameters sch α c C b lam N Cw first
      (EarlyFinal.referenceBound P he))
    (hw : 2 ≤ Cw)
    (build : let m := sch.order (L b (n+1))
             ComparisonStability.Extra P (k m) α m (L b n) →
             ∃ p : Profiles I P (k m) m c₀ lo hi, ∀ w, p.resolved he w → p.Control w cA CA β) :
    Nonempty (Response I c₀ β cA CA lo hi) := by
  subst a
  obtain ⟨hx,hl⟩ := h n
  obtain ⟨p,hp⟩ := build hx
  exact p.produce he hw hl (fun x w h => OuterProfile.of_result sch rfl h.comparison) hp

theorem Ladder.stage (h : Ladder P he α c C CV Cw lo hi γ b R A sch)
    (hw : 2 ≤ Cw) (hb : 2 ≤ b) (hlog : 8 ≤ Real.log b) (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    {ha : 0 < α} {hu : α < 1}
    {hd : StripData.Conclusions (Param sch α c C b lam N Cw first P he).enlarge}
    {v : Family (Param sch α c C b lam N Cw first P he).enlarge (time b)}
    {n : ℕ} {s : Stage (a := Param sch α c C b lam N Cw first P he) v ha hu hd c C τ n}
    (I : Inputs s γ GevreyBump.ρ CV Cw)
    (d : Fields I) (u : ComparisonClock.Clock s c₀ lo hi f)
    (hdv : Derivatives P he R (sch.order (L b (n+1))) cA CA d u)
    (hl : let m := sch.order (L b (n+1))
          A m (L b n) → ComparisonSpectral.Local P m α C CV Cw lo hi (L b n) →
          LateOn P R m d u) :
    Nonempty (Response I c₀ (beta α P.ε (Weighted.p P)) cA CA lo hi) := by
  obtain ⟨hx,hs,hc⟩ := h.2 n
  apply Enabled.response (I := I) (lam := lam) (N := N) (first := first) h.1 rfl hw
  exact fun h₀ => late_control h₀ hs hdv (hl hx hc) hb hlog ht ht'

end Gsqg.Outer
