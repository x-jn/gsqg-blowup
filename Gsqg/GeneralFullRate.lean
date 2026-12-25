module

public import Gsqg.GeneralWindowsNorm
public import Gsqg.GeneralOutputsAssembly
public import Gsqg.GeneralSolved

@[expose] public section

/-!
# Lemma 5.10 at the original decay rate

The terminal comparison used for the matrix estimates can absorb the
whole polynomial cost into a smaller exponential. For the estimate on
the early scalar retain that cost and the actual C₆. Uniqueness for the
cutoff equation identifies the two constructions with the same prescribed
late trace, even if their derivative orders differ.
-/

noncomputable section
namespace Gsqg.GeneralFullRate

open Filter
open Weighted (Front)
open GeneralInputs (Params)
open GeneralClock (Clock)
open GeneralWaves (Waves graph)
open GeneralExterior (Fields V₀ V₁)
open GeneralProfiles (Traces constants)
open GeneralWindowsNorm (full exponent)
open GeneralOutputsAssembly (field)
open EarlyKernel (Domain)
open EarlyTrace (onTime)
open ComparisonGeneral (scalar)
open Partials (mixed)

set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

variable {s : Params} {lo f U D V N R Z C' B K : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {n₆ n₇ m : ℕ} {hf : CriticalBand.Thin s.α F} {b : Clock s lo U f}
  {w : Waves F he b U D V N} {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}

/-- The threshold depends on the fixed order and the cost of the
terminal trace. It precedes the choice of a height, clock or input. -/
theorem uniform (F : Front) (he : F.ε ≤ 1/10) (n₆ n : ℕ)
    {α C CM γ c₀ c₁ : ℝ} (hα : 0 < α) (h1 : α < 1)
    (hC : 1 ≤ C) (hCM : 1 ≤ CM) (hγ : 0 < γ) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ c₁/16) (hlo : 0 < lo) (hU : lo ≤ U) :
    ∀ᶠ l : ℝ in atTop, ∀ {s : Params}, s.α = α → s.C = C → s.CM = CM →
      s.γ = γ → s.c₀ = c₀ → s.c₁ = c₁ → s.l = l →
      ∀ {f : ℝ} (b : Clock s lo U f),
      GeneralEarly.Local F he (constants s (full b n₆ (n+2)) (n+2))
        s.α s.γ s.CM (n+2) s.l := by
  let k := GeneralExterior.constants α CM C lo U c₀ c₁ 2 ((n+2)+2).factorial
    n₆ (exponent α n₆ (n+2)) hC hlo hU hc₀ hc₁ (by norm_num) (by positivity) (n+2)
  filter_upwards [GeneralEarly.uniform F he k n hα h1 hγ hCM] with l hl
  intro s ea eC eM eg ec ed el f b
  subst α C CM γ c₀ c₁ l
  exact hl

variable (A : ComparisonSourceScale.Data b.valid.alpha b.valid.upper hf he
    s.l f s.c₀ s.c s.C s.τ U D V N R Z C' lo B s.CM n₆ n₇ m)
  (y : GeneralSlowPath.Family F m K b Y)
  (d : Fields s)
  (E : GeneralSolved.Forcing A.prepared w)
  (h : E.Evolves Y)

include y h in
/-- Use the actual source of the selected correction at the join. -/
theorem traces :
    Traces F (full b n₆ m) m d b (graph w Y E.solution) Y :=
  ⟨GeneralWindowsTraces.slow y,h,
    GeneralWindowsFamily.windows A (GeneralWindowsTraces.spectral y) E.solution E.bound,
    GeneralWindowsNorm.terminal A E.solution E.selected⟩

variable (hl : GeneralEarly.Local F he (constants s (full b n₆ m) m) s.α s.γ s.CM m s.l)
  (x : GeneralInputs.Datum s)

include y d h hl

theorem select :
    ∃ u : Domain (b.joining x) → ℝ, GeneralEarly.Output F he (constants s (full b n₆ m) m)
      m x.frame s.α s.CM s.l s.Hp s.γ s.w (b.joining x) f (field x) x.θ
      (graph w Y E.solution x) (Y x) (V₀ x) (V₁ x) u :=
  hl b.valid.hw ((traces A y d E h).data x)

variable {j : ℕ} {k : ComparisonGeneral.Constants} {u : Domain (b.joining x) → ℝ}
    (hj : 1 ≤ j)
    (hu : GeneralEarly.Output F he k j x.frame s.α s.CM s.l s.Hp s.γ s.w
      (b.joining x) f (field x) x.θ (graph w Y E.solution x) (Y x) (V₀ x) (V₁ x) u)

include hj hu

/-- The same scalar enjoys the higher-order regularity and estimates
for every available comparison order, regardless of the rate used for
the first construction. -/
theorem consistent :
    GeneralEarly.Output F he (constants s (full b n₆ m) m) m x.frame
      s.α s.CM s.l s.Hp s.γ s.w (b.joining x) f (field x) x.θ
      (graph w Y E.solution x) (Y x) (V₀ x) (V₁ x) u := by
  obtain ⟨v,hv⟩ := select A y d E h hl x
  rw [hv.early.consistent hj hu.early]
  exact hv

/-- Exactly the exponential in Lemma 5.10, including order zero. -/
theorem st_early :
    ∀ (t : Set.Icc (0:ℝ) (b.joining x)) (i j : ℕ), i+j ≤ m → ∀ z,
      |mixed i j (fun p => u (t,p) - onTime (scalar F x.frame f (Y x)) (t,p)) z|
        ≤ Real.exp (-(s.c₀ * s.L)/2) :=
  (consistent A y d E h hl x hj hu).early.estimate

end Gsqg.GeneralFullRate
