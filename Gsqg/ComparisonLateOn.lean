module

public import Gsqg.ComparisonTerminalAssembly
public import Gsqg.OuterGraph
public import Gsqg.ComparisonSpectral
public import Gsqg.LateParameters

@[expose] public section

/-!
# The oriented late graph for the outer ladder

Use the same fixed-point correction for the terminal estimate, the
Fourier convergence in the rescaled time interval, the evolution, and
the estimate for the oriented velocity.
-/

noncomputable section
namespace Gsqg.ComparisonLateOn

open Set Filter MeasureTheory
open Weighted (Front)
open EarlySpectral (Fourier Primed ordinate)
open Mixed (mixed)
open StripTimes (q nextScale epsilon)
open ComparisonProfiles (Rates Traces Late Windows)
open ComparisonWaves (Waves)
open ComparisonTerminalAssembly (start decomposition rates Local)
open StripSpace StripSource Outer FirstStretch Scales
open ComparisonExterior (Fields)
open TimeChange (freq clock)
open EarlyUniform (rate)
open scoped Topology

set_option maxRecDepth 16000
set_option maxHeartbeats 750000

variable {a : Parameters} {c C τ c₀ lo hi f U D V N γ CV Cw K : ℝ} {n m n₆ n₇ : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw} {d : Fields I}
  {P : Front} {he : P.ε ≤ 1/10} {hf : CriticalBand.Thin a.α P}
  {b : ComparisonClock.Clock s c₀ lo hi f}
  {w : Waves P he b U D V N}

def Λ (α : ℝ) := 2 * StripTimes.exponent α + 3

theorem time_eq (l f c₀ : ℝ) :
    LateParameters.T l f c₀ = FirstScale.duration c₀ f (nextScale l) := by
  simp only [LateParameters.T,LateParameters.h,StripWave.mu,FirstScale.duration,
    FirstScale.growth,div_eq_mul_inv]

def strip (w : Waves P he b U D V N) (x : a.enlarge.space) :
    WaveTrace.Strip (LateParameters.T (L (a.L 0) n) f c₀)
      (q (L (a.L 0) n)) (Λ a.α) f :=
  let j := EarlyModes.strip b w.large w.coeff_pos w.lower x
  ⟨j.start,j.κ,j.B,by rw [time_eq]; exact j.data,j.positive⟩

variable {R Z₀ C' A lo' B : ℝ}
  {r : LateParameters.Prepared ha hu hf R (L (a.L 0) n) f Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇}

abbrev params (r : LateParameters.Prepared ha hu hf R (L (a.L 0) n) f
    Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇) (w : Waves P he b U D V N) (x : a.enlarge.space) :=
  r.params (strip w x)

abbrev Correction (r : LateParameters.Prepared ha hu hf R (L (a.L 0) n) f
    Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇) (w : Waves P he b U D V N) :=
  ∀ x : a.enlarge.space, LateSpace.Space P (params r w x)

def graph (w : Waves P he b U D V N) (Y : a.enlarge.space → LevelGraph.Point → ℝ)
    (z : Correction r w) (x : a.enlarge.space) (p : LevelGraph.Point) :=
  decomposition w x (Y x) (z x) p.1.1 p.1.2 p.2

def spectrum (w : Waves P he b U D V N) (z : Correction r w) :
    a.enlarge.space → Fourier (Q (a.L 0) (n+1)) P.ε :=
  fun x => LateSynthesis.U (z x)

/-- Residual checks for the four-term graph. The time windows are
evaluated with the prescribed clock and the original oriented seed.
The source here has already been evaluated at the correction. -/
structure Verified (d : Fields I) (w : Waves P he b U D V N)
    (Y : a.enlarge.space → LevelGraph.Point → ℝ) (z : Correction r w) : Prop where
  selected : ∀ x, ‖z x‖ ≤ LateContraction.ball (Q (a.L 0) (n+1)) ∧
    ∃ source, LateSelection.Regular (params r w x) source ∧
      LateSpace.rep (z x) =ᵐ[mixed] (r.problem (strip w x)).result source
  limit : ∀ (u : ℕ → a.enlarge.space) x, Tendsto u atTop (𝓝 x) → Primed (spectrum w z) x u
  evolution : ∀ x, Late P (time (a.L 0)) (b.joining x) a.α
    (ComparisonAssembly.cutoffLength a.α (a.L 0) Cw n)
    (freq f (time (a.L 0)) (s.frame x).g) (rate s x)
    (TimeChange.transverse (s.frame x)) (ComparisonExterior.potential d.u I.E x)
    (graph w Y z x)
  left : ∀ x t, t ∈ Icc (b.joining x) (time (a.L 0)) →
    clock (time (a.L 0)) (rate s x) t ∈
      Icc (start b x) (-FirstScale.duration c₀ f (L (a.L 0) (n+1))) →
    ∀ X, ∀ y ∈ LevelGraph.bands P.ε, |graph w Y z x ((t,X),y)| ≤ epsilon (L (a.L 0) n)^2
  right : ∀ x, StripMatrixLate.Right P (WaveAssembly.seed w.g 0) (L (a.L 0) n) f
    (FirstScale.duration c₀ f (L (a.L 0) (n+1))) (b.joining x)
    (time (a.L 0)) (rate s x) (freq f (time (a.L 0)) (s.frame x).g) (graph w Y z x)

namespace Verified

variable {Y : a.enlarge.space → LevelGraph.Point → ℝ} {z : Correction r w}
  (h : Verified d w Y z)
include h

set_option maxHeartbeats 700000 in
theorem windows (x : a.enlarge.space) :
    Windows P (L (a.L 0) n) f (FirstScale.duration c₀ f (L (a.L 0) (n+1)))
      (b.joining x) (time (a.L 0)) (rate s x) (graph w Y z x) := by
  refine ⟨h.left x,WaveAssembly.seed w.g 0,w.frozen.normalized,?_⟩
  intro t ht hs X y hy
  simp only [StripWave.amplitude_eq,← inv_pow]
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans (h.right x t ht hs X y hy)

set_option maxHeartbeats 800000 in
theorem traces (hc₁ : 0 < a.c/2) (hC : 1 ≤ C) (hlh : lo ≤ hi)
    (hl : Local ha hu P m n₆ c₀ (Λ a.α) (L (a.L 0) n) f)
    (hs : ∀ x, ComparisonSlow.Selection P m K I b x (Y x)) :
    Traces P (rates hc₁ w.coeff_pos hC w.lower hlh) m d b (graph w Y z) Y := by
  refine ⟨fun x => (hs x).slow,h.evolution,h.windows,?_⟩
  intro x
  obtain ⟨hz,N',hr,hz'⟩ := h.selected x
  exact ComparisonTerminalAssembly.terminal w x (r.scale (strip w x))
    rfl rfl rfl hl hr hz hz' (fun _ _ _ => rfl) hc₁ hC hlh

variable {ρ : Rates (a.c/2) C lo hi}
  (ht : Traces P ρ m d b (graph w Y z) Y)

theorem oriented : StripMatrixAssigned.Oriented ht.profiles :=
  fun x => ⟨_,_,_,_,w.g,h.right x⟩

theorem part : EarlyUniform.Part ht.profiles (spectrum w z) :=
  ⟨fun x => LateSynthesis.integrable (z x),fun x => LateSynthesis.extension (z x),h.limit⟩

set_option maxHeartbeats 800000 in
theorem spectral (hb : 2 ≤ a.L 0) (hlog : 8 ≤ Real.log (a.L 0))
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (hl : ComparisonSpectral.Local P m a.α C CV Cw lo hi (L (a.L 0) n))
    (hs : ∀ x, ComparisonSlow.Selection P m K I b x (Y x)) :
    ∃ U, EarlyUniform.Spectral ht.profiles U := by
  obtain ⟨fb,hfb⟩ := ComparisonSpectral.realize ht.profiles hb hlog hτ hτ' hl hs
  refine ⟨_,ComparisonWaves.Waves.spectral (p := ht.profiles) w hfb (h.part ht) ?_⟩
  intro x t _ u hu X y _
  have he : LateSynthesis.row (z x) (clock (time (a.L 0)) (rate s x) t) =
      (fun k => spectrum w z x k u) := by
    rw [← hu]
    exact funext (LateSynthesis.row_eq (z x) u)
  change graph w Y z x ((t,X),y) = _
  rw [graph,decomposition]
  dsimp only
  rw [he]
  simp only [hu]
  rfl

end Verified

/-- Select corrections for the actual late equation using each selected
slow solution. The physical time scale, exterior data, and the two wave
components are already fixed. -/
def Solver (d : Fields I) (w : Waves P he b U D V N)
    (r : LateParameters.Prepared ha hu hf R (L (a.L 0) n) f
      Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇) (m : ℕ) : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∀ Y : a.enlarge.space → LevelGraph.Point → ℝ,
    (∀ x, ComparisonSlow.Selection P m K I b x (Y x)) →
    ∃ z : Correction r w, Verified d w Y z

theorem lateOn (h : Solver d w r m)
    (hc₁ : 0 < a.c/2) (hC : 1 ≤ C) (hlh : lo ≤ hi)
    (hb : 2 ≤ a.L 0) (hlog : 8 ≤ Real.log (a.L 0)) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (hs : ComparisonSpectral.Local P m a.α C CV Cw lo hi (L (a.L 0) n))
    (ht : Local ha hu P m n₆ c₀ (Λ a.α) (L (a.L 0) n) f) :
    Outer.LateOn P (rates hc₁ w.coeff_pos hC w.lower hlh) m d b := by
  intro K hK Y hY
  obtain ⟨z,hz⟩ := h K hK Y hY
  have ht' := hz.traces hc₁ hC hlh ht hY
  exact ⟨graph w Y z,ht',hz.oriented ht',hz.spectral ht' hb hlog hτ hτ' hs hY⟩

end Gsqg.ComparisonLateOn
