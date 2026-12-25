module

public import Gsqg.GeneralMatrix

@[expose] public section

/-!
# From the full strip matrix to the outer stretch estimates

The passage to the outer time interval is performed only here.
The thresholds for the 500th early estimate and for inclusion of
the outer time interval are uniform over all admissible frequencies.
-/

noncomputable section
namespace Gsqg.GeneralMatrix

open Set Filter
open StripTimes (q nextScale)
open StripMatrixLate (path)
open FirstScale (duration)
open scoped Topology

set_option maxRecDepth 12000
set_option maxHeartbeats 900000

variable {P : Weighted.Front} {α d l T S c₀ lo hi cA CA f τ : ℝ}
  {ν : ℝ → ℝ} {W : Path} {C : ℕ → ℝ}

/-- Only the shorter window is used in the outer recursion. -/
theorem Result.outer (h : Result P α d l T S f cA CA C ν W)
    (hCA : 0 ≤ CA) (hc : C 500 ≤ q l) (hS : 2*τ*nextScale l^40 ≤ S) :
    AssignedStretch.Entries T (q l) (nextScale l) S (shear P α) cA CA f τ ν (path α d W) := by
  obtain ⟨J,hJ⟩ := h.smooth
  exact AssignedStretch.Entries.of_S4 hc hCA (fun t ht hs => h.early t ht hs 500)
    h.late (hJ.regular.restrict (Icc_subset_Icc (neg_le_neg hS) le_rfl))

theorem outer_threshold (hc₀ : 0 < c₀) (ht : 0 < τ) (hi : ℝ) (C : ℕ → ℝ) :
    ∀ᶠ l in atTop, C 500 ≤ q l ∧
      ∀ f : ℝ, 0 < f → f ≤ hi → 2*τ*nextScale l^40 ≤ duration c₀ f (nextScale l) := by
  filter_upwards [StripTimes.tendsto_q.eventually_ge_atTop (C 500),
    StripMatrixLate.duration_eventually hc₀ ht hi] with l hq hS
  exact ⟨hq,fun f hf h => (hS f hf h).2⟩

section Assigned

open StripSpace StripSource Outer Scales
open FirstStretch (time)
open ComparisonGeneral (Constants)
open ComparisonAssembly (cutoffLength)
open StripMatrixAssigned (Matrices)

variable {a : Parameters} {γ c M CV Cw : ℝ} {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge} {n : ℕ}
  {s : Stage (a := a) v ha hu hd c M τ n} {I : Inputs s γ GevreyBump.ρ CV Cw}
  {k : Constants} {m : ℕ}

/-- Pointwise specialization at the assigned scales. The hypothesis
requires the S4 response of exactly the chosen scalar. -/
theorem matrices (p : Profiles I P k m c₀ lo hi) (w : p.Section)
    (h : ∀ x, Result P a.α (cutoffLength a.α (a.L 0) Cw n)
      (L (a.L 0) n) (time (a.L 0)) (duration c₀ p.f (L (a.L 0) (n+1))) p.f
      cA CA C (Profiles.ν (s := s) x) (p.path w x))
    (hCA : 0 ≤ CA) (hc : C 500 ≤ Q (a.L 0) (n+1))
    (hS : 2*τ*L (a.L 0) (n+1)^40 ≤ duration c₀ p.f (L (a.L 0) (n+1))) :
    Matrices p w cA CA :=
  ⟨fun x => continuousOn_iff_continuous_domRestrict.mp (h x).continuous,
    fun x => (h x).trace,fun x => (h x).outer hCA hc hS⟩

end Assigned
end Gsqg.GeneralMatrix
