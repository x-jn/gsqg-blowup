module

public import Gsqg.ComparisonAssignedWindows
public import Gsqg.ComparisonLateOn
public import Gsqg.LateSpectralLimit

@[expose] public section

/-!
# Solving the late strip from its physical source

The solution of the mixed-frequency contraction is used without changing
representatives when passing from the equation to its terminal trace,
its rescaled spectral limit and both velocity windows.
-/

noncomputable section
namespace Gsqg.ComparisonSolved

open Set Filter MeasureTheory
open Weighted (Front)
open EarlySpectral (Primed)
open Mixed (mixed)
open StripTimes (q nextScale)
open ComparisonProfiles (Late)
open ComparisonWaves (Waves)
open StripSpace StripSource Outer FirstStretch Scales
open ComparisonExterior (Fields)
open TimeChange (freq)
open EarlyUniform (rate)
open ComparisonLateOn (Λ strip params Correction graph spectrum Verified Solver)
open scoped Topology

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {a : Parameters} {c C τ c₀ lo hi f U D V N γ CV Cw K : ℝ} {n m n₆ n₇ : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw} {d : Fields I}
  {P : Front} {he : P.ε ≤ 1/10} {hf : CriticalBand.Thin a.α P}
  {b : ComparisonClock.Clock s c₀ lo hi f}
  {w : Waves P he b U D V N}

variable {R Z₀ C' A lo' B : ℝ}
  {r : LateParameters.Prepared ha hu hf R (L (a.L 0) n) f Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇}

abbrev Forcing (r : LateParameters.Prepared ha hu hf R (L (a.L 0) n) f
    Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇) (w : Waves P he b U D V N) :=
  ∀ x : a.enlarge.space, LateSpectralLimit.Data r (strip w x)

theorem strip_limit (w : Waves P he b U D V N) (x : a.enlarge.space)
    (u : ℕ → a.enlarge.space) (hx : Tendsto u atTop (𝓝 x)) :
    WaveTrace.Converges (fun i => strip w (u i)) (strip w x) := by
  have h := EarlyModes.converges b w.large w.coeff_pos w.lower hx
  exact ⟨h.time,h.stretch,h.shear⟩

namespace Forcing
variable (E : Forcing r w)

def solution : Correction r w := fun x => (E x).solution

theorem bound (x : a.enlarge.space) :
    ‖E.solution x‖ ≤ LateContraction.ball (Q (a.L 0) (n+1)) :=
  (E x).equation.1

theorem selected (x : a.enlarge.space) :
    ‖E.solution x‖ ≤ LateContraction.ball (Q (a.L 0) (n+1)) ∧
    ∃ source, LateSelection.Regular (params r w x) source ∧
      LateSpace.rep (E.solution x) =ᵐ[mixed] (r.problem (strip w x)).result source :=
  ⟨E.bound x,(E x).f (E.solution x),(E x).strip.regular (E x).strip.solution,
    (E x).equation.2.1⟩

theorem data (x : a.enlarge.space) :
    LateTime.Data ha hu hf (strip w x).data (StripLinearLow.tiny (nextScale (L (a.L 0) n)))
      (E.solution x) ((E x).f (E.solution x)) :=
  (E x).equation.2.2

def Converges : Prop :=
  ∀ (x : a.enlarge.space) (u : ℕ → a.enlarge.space), Tendsto u atTop (𝓝 x) →
    LateSpectralLimit.Sources (p := params r w x)
      (a := LateSpectralLimit.starts (P := r) (strip w) x) (LateSpectralLimit.datum E x) x u

theorem limit (h : E.Converges) :
    ∀ (u : ℕ → a.enlarge.space) x, Tendsto u atTop (𝓝 x) →
      Primed (spectrum w E.solution) x u :=
  (LateSpectralLimit.prepared_output E (strip_limit w) h).limit

def Evolves (d : Fields I) (Y : a.enlarge.space → LevelGraph.Point → ℝ) : Prop :=
  ∀ x, Late P (time (a.L 0)) (b.joining x) a.α
    (ComparisonAssembly.cutoffLength a.α (a.L 0) Cw n)
    (freq f (time (a.L 0)) (s.frame x).g) (rate s x)
    (TimeChange.transverse (s.frame x)) (ComparisonExterior.potential d.u I.E x)
    (graph w Y E.solution x)

end Forcing

open ComparisonWindows (Budget)

theorem Forcing.verified (E : Forcing r w) {Y : a.enlarge.space → LevelGraph.Point → ℝ}
    (h : Budget (L (a.L 0) n) c₀ (1+hi) D N n₆ n₇)
    (hY : ∀ x, ComparisonSlow.Selection P m K I b x (Y x))
    (hc : E.Converges) (heq : E.Evolves d Y) :
    Verified d w Y E.solution :=
  ⟨E.selected,E.limit hc,heq,ComparisonAssignedWindows.left h hY E.solution E.bound,
    ComparisonAssignedWindows.right h hY E.solution E.bound⟩

/-- Only construction of the forcing, its dependence on the input and
its physical identification are needed on the selected slow family. -/
def Ready (d : Fields I) (w : Waves P he b U D V N)
    (r : LateParameters.Prepared ha hu hf R (L (a.L 0) n) f
      Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇) (m : ℕ) : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∀ Y : a.enlarge.space → LevelGraph.Point → ℝ,
    (∀ x, ComparisonSlow.Selection P m K I b x (Y x)) →
    ∃ E : Forcing r w, E.Converges ∧ E.Evolves d Y

theorem solver (h : Budget (L (a.L 0) n) c₀ (1+hi) D N n₆ n₇)
    (hp : Ready d w r m) : Solver d w r m := by
  intro K hK Y hY
  obtain ⟨E,hc,heq⟩ := hp K hK Y hY
  exact ⟨E.solution,E.verified h hY hc heq⟩

end Gsqg.ComparisonSolved
