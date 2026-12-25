module

public import Gsqg.LateQuadraticLimit
public import Gsqg.SourceCouplingPaid

@[expose] public section

/-!
# Identifying the whole frozen nonlinear graph on the mixed spectrum

The positive-frequency coefficient of the first row is the negative
of the oriented seed. With this sign the error in the frozen-wave
coefficient formula is identically zero. The projection to nonzero
outputs is not used in identifying the input or its potential.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Gsqg.GraphFront
namespace Gsqg.LateQuadraticFrozen
open Weighted (Front both)
open VerticalJet (Jet domain)
open LateQuadraticLimit (Input potential frozen)
open EarlySpectral (Scale)
open SlowProjection (front)
open StripWave (amplitude mu)
open StripWaveTail (coeff)
open WaveAssembly (seed)
open WaveVarying (modes)
open StripWaveAssembly (mode)
open Mixed (mixed assemble)
open SourceTailPotential (Absolute)
open LateSpace (Params)

set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 150000

variable {F : Front} {α L f K G N Q T Λ s : ℝ}
  {ha : 0 < α} {hu : α < 1} {he : F.ε ≤ 1/10} {hl : 0 ≤ f}
  {g : WaveCone.Frozen F ha hu f (mu L) K G (WaveAssembly.pair F ha hu f)}
  {p : WaveHigh.Series F he ha hu f (mu L) hl (seed g 0)}

def first (g : WaveCone.Frozen F ha hu f (mu L) K G (WaveAssembly.pair F ha hu f))
    (t : ℝ) := amplitude L f t • (-seed g 1)

theorem coefficients (h : StripWaveAssembly.Frozen p N) (s k : ℝ) :
    modes (first g) s k + mode L f (coeff p) s k =
      assemble 0 (StripWaveEquation.input p s) k := by
  apply sub_eq_zero.mp
  rw [h.compare_modes]
  simp [modes,WaveVarying.error,first]

variable {I : Set ℝ} [CompactSpace I] {A B : Input I F.ε} {t : I}

theorem actual (h : StripWaveAssembly.Frozen p N)
    (h₁ : ∀ᵐ k ∂mixed, A k t = front F 1 (modes (first g) s k))
    (h₂ : ∀ᵐ k ∂mixed, B k t = front F 1 (mode L f (coeff p) s k)) :
    ∀ᵐ k ∂mixed, (A+B) k t =
      front F 1 (assemble 0 (StripWaveEquation.input p s) k) := by
  filter_upwards [h₁,h₂,Lp.coeFn_add A B] with k hk ht hv
  rw [hv,Pi.add_apply,add_apply,hk,ht,← map_add,coefficients h]

theorem on_path (h : StripWaveAssembly.Frozen p N) (τ : I → ℝ)
    (h₁ : ∀ᵐ k ∂mixed, ∀ t : I, A k t = front F 1 (modes (first g) (τ t) k))
    (h₂ : ∀ᵐ k ∂mixed, ∀ t : I, B k t = front F 1 (mode L f (coeff p) (τ t) k)) :
    ∀ᵐ k ∂mixed, ∀ t : I, (A+B) k t =
      front F 1 (assemble 0 (StripWaveEquation.input p (τ t)) k) := by
  filter_upwards [h₁,h₂,Lp.coeFn_add A B] with k hk ht hv
  intro t
  rw [hv,Pi.add_apply,add_apply,hk,ht,← map_add,coefficients h]

variable {P : Params}

theorem clamped (t : Icc P.a 0) : (P.clamp t : ℝ) = t := by
  change max P.a (min (t:ℝ) 0) = (t:ℝ)
  rw [min_eq_left t.property.2,max_eq_right t.property.1]

theorem ratio_eq (w : WaveTrace.Strip T P.Q Λ f) (hw : P.a = w.start)
    (t : Icc P.a 0) :
    LateSymbolLimit.ratio w (P.clamp t) = f / w.κ t := by
  change f / w.κ (max w.start (P.clamp t)) = _
  rw [clamped t,← hw,max_eq_right t.property.1]

end Gsqg.LateQuadraticFrozen
