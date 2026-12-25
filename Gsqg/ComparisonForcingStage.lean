module

public import Gsqg.ComparisonForcingParts
public import Gsqg.ComparisonSourceScale
public import Gsqg.SourceCouplingSlow

@[expose] public section

/-!
# The comparison family's packet before estimating its mass

Identify the inverse clock in the selected slow solution with that used
to build both the varying wave and the frozen tail on the enlarged slab.
-/

noncomputable section
namespace Gsqg.ComparisonForcingStage
open ComparisonForcingParts (Selected)
open ComparisonSpectral (Clock WeightedSpace)
open Set Filter MeasureTheory
open Weighted (Front)
open ComparisonWaves (Waves)
open StripSpace StripSource Outer FirstStretch Scales
open TimeChange (freq clock physical)
open EarlyUniform (rate)
open ComparisonLateOn (Λ strip params time_eq)
open SlowFixedContinuous (retime)
open StripWaveTail (coeff)
open WaveAssembly (seed)
open SourceShearWindows (inverseClock)
open SourceCouplingSlow (path loss)

set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

variable {a : Parameters} {c C τ c₀ lo hi f U D V N γ CV Cw K : ℝ} {n m n₆ n₇ : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {P : Front} {he : P.ε ≤ 1/10} {hf : CriticalBand.Thin a.α P}
  {b : ComparisonClock.Clock s c₀ lo hi f}
  {w : Waves P he b U D V N}
variable {Y : a.enlarge.space → LevelGraph.Point → ℝ}
  {Z : a.enlarge.space → Clock (time (a.L 0))}
  {u : a.enlarge.space → WeightedSpace P m (time (a.L 0))}
  {R Z₀ C' B M : ℝ} {k : ℕ}

theorem stage (A : ComparisonSourceScale.Data ha hu hf he (L (a.L 0) n)
    f c₀ c C τ U D V N R Z₀ C' lo B M n₆ n₇ k)
    (w : Waves P he b U D V N) (hy : Selected P m K I b Y Z u) (x : a.enlarge.space) :
    SourceCouplingInputs.Stage (params A.prepared w x) (strip w x).κ
      (path P (show 1 ≤ m+2 by omega) (u x)
        (inverseClock (retime (Z x)) (b.joining x) (rate s x)))
      (w.z x) (coeff w.tower) (seed w.g 1)
      f (loss lo) U V D N (Λ a.α) (L (a.L 0) n) := by
  let p := retime (Z x)
  let j := strip w x
  have hc := (b.join x).late
  have hd' : 0 ≤ b.joining x := (b.join x).start.le
  have heq (t : p.I) : p.scale t = freq f p.T (s.frame x).g t :=
    ((hy x).scale t t.property).1
  have hT : 0 ≤ FirstScale.duration c₀ f (L (a.L 0) (n+1)) := by
    exact A.prepared.pos.le.trans_eq (time_eq _ _ _)
  obtain ⟨ht,hs⟩ := SourceShearWindows.physical_frequency (p₀ := p) hc hd' hT heq
  have hfinal : p.scale p.T = f := by
    have h₀ := hc.coefficients.final
    rw [Function.comp_apply,hc.rescale.final] at h₀
    exact (heq ⟨_,p.time_pos.le,le_rfl⟩).trans h₀
  have hk (r : ℝ) (hr : r ∈ Icc j.start 0) :
      j.κ r = p.scale (inverseClock p (b.joining x) (rate s x) r) := by
    have hy' := hc.rescale.back hr
    rw [heq,inverseClock,SlowStrip.Scales.clamp,projIcc_of_mem _ (show
      physical (b.joining x) p.T (rate s x) r ∈ p.I from ⟨hd'.trans hy'.1,hy'.2⟩)]
    rfl
  refine SourceCouplingSlow.stage (by omega) (hy x).result w.lower A.frequency.1 hfinal
    ht hk (fun r hr => (hs r hr).trans_eq (hk r hr).symm) le_rfl
    (w.mode x).continuous w.frozen.tail.major ?_ A.prices.mode ?_ rfl
  · let J := EarlyModes.strip b w.large w.coeff_pos w.lower x
    change StripWaveAssembly.SourceReady J.start (LateParameters.T (L (a.L 0) n) f c₀)
      (Q (a.L 0) (n+1)) (L (a.L 0) (n+1)) f (Λ a.α) U D V N
      (StripTimes.epsilon (L (a.L 0) n)) J.κ (w.z x) (seed w.g 1) (coeff w.tower)
    rw [time_eq]
    exact w.ready x
  · change LateParameters.h (L (a.L 0) n) f = FirstScale.growth f (L (a.L 0) (n+1))
    rw [FirstScale.growth,div_eq_mul_inv]
    rfl
end Gsqg.ComparisonForcingStage
