module

public import Gsqg.ComparisonForcingFamily
public import Gsqg.LateQuadraticFrozen
public import Gsqg.LateFrozenPotential

@[expose] public section

/-!
# The frozen spectrum in the assigned comparison family

The first harmonic and the tail both use constant extension to the
left of the moving start time. Their sum recovers the complete frozen
input simultaneously at every time, including the join. The coefficient
at zero is still present when evaluating the nonlinear potential.
-/
noncomputable section
namespace Gsqg.LateQuadraticFrozen
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
open Weighted (Front both)
open LateQuadraticLimit (Input potential frozen)
open EarlySpectral (Scale)
open SlowProjection (front)
open StripWave (mu)
open WaveAssembly (seed)
open Mixed (mixed assemble)
open SourceTailPotential (Absolute)
open LateSpace (Params)

set_option maxHeartbeats 750000
set_option maxRecDepth 7000

variable {F : Front} {α L f K G N T Λ : ℝ}
  {ha : 0 < α} {hu : α < 1} {he : F.ε ≤ 1/10} {hl : 0 ≤ f}
  {g : WaveCone.Frozen F ha hu f (mu L) K G (WaveAssembly.pair F ha hu f)}
  {p : WaveHigh.Series F he ha hu f (mu L) hl (seed g 0)}
  {P : Params}

/-- The opposite orientation already gives a different input at k=1.
This test uses the normalized seed of the selected tower. -/
theorem wrong_sign (h : StripWaveAssembly.Frozen p N) (hL : 0 < L) (s : ℝ) :
    WaveVarying.modes (fun t => StripWave.amplitude L f t • seed g 1) s 1 +
        StripWaveAssembly.mode L f (StripWaveTail.coeff p) s 1 ≠
      assemble 0 (StripWaveEquation.input p s) 1 := by
  have hn : seed g 1 ≠ 0 := by
    intro heq
    have h₀ := h.normalized
    rw [← WaveAssembly.seed_lower g 1,heq,map_zero,norm_zero] at h₀
    exact zero_ne_one h₀
  have hp := StripWave.amplitude_pos hL f s
  intro heq
  have hs := sub_eq_zero.mpr heq
  rw [h.compare_modes] at hs
  simp only [WaveVarying.modes,ite_true,WaveVarying.error,← add_smul] at hs
  exact smul_ne_zero (add_pos hp hp).ne' hn hs

/-- Recover the term at the physical, unclamped parameter and its
proper prefactor. The full Fourier potential includes the zero atom. -/
theorem frozen_eq {H : Input (Scale P.Q) F.ε} {t : Icc P.a 0}
    (h : StripWaveAssembly.Frozen p N) (habs : Absolute p t)
    (w : WaveTrace.Strip T P.Q Λ f) (hw : P.a = w.start)
    (hv : ∀ᵐ k ∂mixed, H k (P.clamp t) =
      front F 1 (assemble 0 (StripWaveEquation.input p t) k))
    (x : ℝ) (y : both F) :
    (LateSymbolLimit.ratio w (P.clamp t) : ℂ) *
      potential F α (fun _ => 1) (frozen P.Q f) H x (P.clamp t) y =
      SourceCouplingPaid.frozen P w.κ p t x y := by
  have he : SourceTailInitial.output (assemble 0 (StripWaveEquation.nonlinear p t)) x y =
      potential F α (fun _ => 1) (frozen P.Q f) H x (P.clamp t) y :=
    LateFrozenPotential.nonlinear h habs (V := fun k => H k (P.clamp t)) hv x y
  rw [ratio_eq w hw,SourceCouplingPaid.frozen,he,Complex.real_smul]

end Gsqg.LateQuadraticFrozen

namespace Gsqg.ComparisonFrozenGraph

open Set MeasureTheory Filter
open scoped Gsqg.GraphFront
open Weighted (Front both)
open StripSpace StripSource Outer FirstStretch Scales
open ComparisonWaves (Waves)
open ComparisonSpectral (Clock WeightedSpace)
open ComparisonLateOn (Λ strip params)
open ComparisonTerminalAssembly (start)
open ComparisonForcingParts (Slow weighted tail tail_output)
open ComparisonForcingRadius (first first_output)
open ComparisonForcingFamily (family Paths)
open LateSourceLimit (frozenGraph)
open LateQuadraticLimit (potential frozen)
open LateSymbolLimit (ratio)
open EarlySpectral (Scale)
open Mixed (mixed assemble)
open SlowProjection (front)
open StripWaveTail (coeff)
open SourceTailPotential (Absolute)

set_option maxRecDepth 16000
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000

variable {a : Parameters} {c C τ c₀ lo hi f U D V N R Z₀ C' A lo' B : ℝ}
  {n m n₆ n₇ : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {P : Front} {he : P.ε ≤ 1/10} {hf : CriticalBand.Thin a.α P}
  {b : ComparisonClock.Clock s c₀ lo hi f}
  {Y : a.enlarge.space → LevelGraph.Point → ℝ}
  {Z : a.enlarge.space → Clock (time (a.L 0))}
  {u : a.enlarge.space → WeightedSpace P m (time (a.L 0))}

variable (w : Waves P he b U D V N)
    (hs : Slow (P := P) b Y (weighted Z u b))
    (V₀ V₁ : Paths a n) (x : a.enlarge.space)

abbrev Times (a : Parameters) (n : ℕ) := Scale (Q (a.L 0) (n+1))

theorem first_at :
    ∀ᵐ k ∂mixed, ∀ t : Times a n, (family w hs V₀ V₁ x).first k t =
      front P 1 (WaveVarying.modes (LateQuadraticFrozen.first w.g)
        (max (start b x) (t:ℝ)) k) := by
  have heq : (family w hs V₀ V₁ x).first =ᵐ[mixed] first w x :=
    ((first_output w).integrable x).coeFn_toL1
  filter_upwards [heq] with k hk
  intro t
  rw [hk]
  rfl

theorem tail_at :
    ∀ᵐ k ∂mixed, ∀ t : Times a n, (family w hs V₀ V₁ x).tail k t =
      front P 1 (StripWaveAssembly.mode (L (a.L 0) (n+1)) f (coeff w.tower)
        (max (start b x) (t:ℝ)) k) := by
  have heq : (family w hs V₀ V₁ x).tail =ᵐ[mixed] tail w x :=
    ((tail_output w).integrable x).coeFn_toL1
  filter_upwards [heq] with k hk
  intro t
  rw [hk,max_comm]
  rfl

theorem extended :
    ∀ᵐ k ∂mixed, ∀ t : Times a n, frozenGraph (family w hs V₀ V₁ x) k t =
      front P 1 (assemble 0 (StripWaveEquation.input w.tower (max (start b x) (t:ℝ))) k) :=
  LateQuadraticFrozen.on_path w.frozen (fun t : Times a n => max (start b x) t.val)
    (first_at w hs V₀ V₁ x) (tail_at w hs V₀ V₁ x)

theorem actual
    (r : LateParameters.Prepared ha hu hf R (L (a.L 0) n) f Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇)
    (w : Waves P he b U D V N) (hs : Slow (P := P) b Y (weighted Z u b))
    (V₀ V₁ : Paths a n) (x : a.enlarge.space) :
    ∀ᵐ k ∂mixed, ∀ t : Icc (params r w x).a 0,
      frozenGraph (family w hs V₀ V₁ x) k ((params r w x).clamp t) =
      front P 1 (assemble 0 (StripWaveEquation.input w.tower t) k) := by
  filter_upwards [extended w hs V₀ V₁ x] with k hk
  intro t
  have h : start b x ≤ (t:ℝ) := t.property.1
  have ht : (((params r w x).clamp t) : ℝ) = t := LateQuadraticFrozen.clamped t
  refine (hk ((params r w x).clamp t)).trans ?_
  exact congrArg (fun u : ℝ => front P 1 (assemble 0 (StripWaveEquation.input w.tower u) k))
    ((congrArg (max (start b x)) ht).trans (max_eq_right h))

theorem frozen_eq
    (r : LateParameters.Prepared ha hu hf R (L (a.L 0) n) f Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇)
    (w : Waves P he b U D V N) (hs : Slow (P := P) b Y (weighted Z u b))
    (V₀ V₁ : Paths a n) (x : a.enlarge.space)
    (t : Icc (params r w x).a 0) (habs : Absolute w.tower t) (a₀ : ℝ) (y : both P) :
    (ratio (strip w x) ((params r w x).clamp t) : ℂ) *
      potential P a.α (fun _ => 1) (frozen (params r w x).Q f)
        (frozenGraph (family w hs V₀ V₁ x)) a₀ ((params r w x).clamp t) y =
      SourceCouplingPaid.frozen (params r w x) (strip w x).κ w.tower t a₀ y :=
  LateQuadraticFrozen.frozen_eq (P := params r w x) (t := t) w.frozen habs (strip w x) rfl
    ((actual r w hs V₀ V₁ x).mono fun _ hk => hk t) a₀ y

end Gsqg.ComparisonFrozenGraph
