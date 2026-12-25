module

public import Gsqg.ComparisonWindows
public import Gsqg.ComparisonLateOn

@[expose] public section

/-!
# The assigned late correction has both pointwise estimates

The time, growth and terminal scale are read from the selector itself.
As a result the two window proofs use the same wave family as the
higher-order terminal comparison.
-/

noncomputable section
open Set

namespace Gsqg.ComparisonAssignedWindows

open StripSpace StripSource Outer FirstStretch Scales
open ComparisonWaves (Waves)
open ComparisonWindows (Data Budget)
open ComparisonLateOn (Λ Correction params graph strip)
open TimeChange (freq clock)
open EarlyUniform (rate)
open StripTimes (q nextScale)
open Weighted (Front)

set_option maxRecDepth 16000
set_option maxHeartbeats 750000

variable {a : Parameters} {c C τ c₀ lo hi f U D V N γ CV Cw K : ℝ} {n m n₆ n₇ : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {P : Front} {he : P.ε ≤ 1/10} {hf : CriticalBand.Thin a.α P}
  {b : ComparisonClock.Clock s c₀ lo hi f}
  {w : Waves P he b U D V N}
  {R Z₀ C' A lo' B : ℝ}
  {r : LateParameters.Prepared ha hu hf R (L (a.L 0) n) f Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇}
  {Y : a.enlarge.space → LevelGraph.Point → ℝ}

theorem data (x : a.enlarge.space) :
    Data (L (a.L 0) n) c₀ f n₆ n₇ (params r w x) :=
  ⟨rfl,rfl,ComparisonLateOn.time_eq _ _ _,by
    change LateParameters.h (L (a.L 0) n) f = FirstScale.growth f (nextScale (L (a.L 0) n))
    rw [LateParameters.h,StripWave.mu,FirstScale.growth,div_eq_mul_inv],rfl,rfl,rfl⟩

theorem radius (x : a.enlarge.space) :
    LateSynthesis.radiusOK (params r w x) (f/16/2) :=
  r.radius_lower (strip w x)

theorem sum (z : Correction r w) (x : a.enlarge.space) :
    ComparisonWindows.Sum w x (z x) (Y x) (graph w Y z x) :=
  fun _ _ _ _ _ => rfl


variable (h : Budget (L (a.L 0) n) c₀ (1+hi) D N n₆ n₇)
  (hY : ∀ x, ComparisonSlow.Selection P m K I b x (Y x)) (z : Correction r w)
  (hz : ∀ x, ‖z x‖ ≤ LateContraction.ball (Q (a.L 0) (n+1)))

include h hY hz

theorem left (x : a.enlarge.space) :
    ∀ t ∈ Icc (b.joining x) (time (a.L 0)),
      clock (time (a.L 0)) (rate s x) t ∈ Icc (ComparisonTerminalAssembly.start b x)
        (-FirstScale.duration c₀ f (L (a.L 0) (n+1))) →
      ∀ X, ∀ y ∈ LevelGraph.bands P.ε,
        |graph w Y z x ((t,X),y)| ≤ StripTimes.epsilon (L (a.L 0) n)^2 :=
  (ComparisonWindows.windows w h (hY x) (data (r := r) (w := w) x)
    rfl (radius (r := r) (w := w) x) (hz x) (sum (Y := Y) z x)).first

theorem right (x : a.enlarge.space) :
    StripMatrixLate.Right P (WaveAssembly.seed w.g 0) (L (a.L 0) n) f
      (FirstScale.duration c₀ f (L (a.L 0) (n+1))) (b.joining x)
      (time (a.L 0)) (rate s x) (freq f (time (a.L 0)) (s.frame x).g) (graph w Y z x) :=
  ComparisonWindows.right w h (hY x) (data (r := r) (w := w) x)
    rfl (radius (r := r) (w := w) x) (hz x) (sum (Y := Y) z x)

end Gsqg.ComparisonAssignedWindows
