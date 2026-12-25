module

public import Gsqg.MixedDeriv
public import Gsqg.PicardEnergy
public import Gsqg.Plateau

@[expose] public section

/-!
# From spatial derivative estimates to uniform Picard energies

For ou:local(i) the coordinate derivatives up to order `m` bound the
normalized squared Sobolev norm of that same order. The identity below
uses the angular Fourier variables and retains the zeroth order term.
The argument is pointwise in time, so it includes both endpoints.
-/

noncomputable section
open MeasureTheory Set Module
open scoped ContDiff Real
namespace Gsqg.JetEnergy

open MixedDeriv Decay
open SobolevEmbedding (energy)

variable {f : Field} {B : ℝ}

/-- Parseval at order zero with the normalized cell volume. -/
theorem energy_zero_le (hf : Continuous f) (hB : ∀ x ∈ cell, |f x| ≤ B) :
    energy 0 f ≤ B ^ 2 := by
  rw [SobolevEmbedding.energy_zero hf]
  have hc : IsCompact cell := isCompact_Icc
  calc
    _ ≤ ((2 * π) ^ 2)⁻¹ * ∫ _ : Point in cell, B ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine setIntegral_mono_on ((hf.pow 2).continuousOn.integrableOn_compact hc)
        (continuousOn_const.integrableOn_compact hc) measurableSet_Icc ?_
      intro x hx
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB x hx) 2
    _ = B ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Plateau.volume_cell, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 2 Real.two_pi_pos.ne'), one_mul]

/-- One Sobolev order is the sum of the previous order for the original
function and its two coordinate derivatives. This is exact, with no loss
of derivatives and with the constant mode included. -/
theorem energy_succ (hf : SmoothPeriodic f) (m : ℕ) :
    energy (m + 1) f = energy m f + energy m (fun x => fderiv ℝ f x (1,0)) +
      energy m (fun x => fderiv ℝ f x (0,1)) := by
  have hx := smooth_periodic_deriv hf (1,0)
  have hy := smooth_periodic_deriv hf (0,1)
  have h₁ : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  refine (summable_sobolev hf (m+1)).hasSum.unique ?_
  refine HasSum.congr_fun (((summable_sobolev hf m).hasSum.add
    (summable_sobolev hx m).hasSum).add (summable_sobolev hy m).hasSum) ?_
  intro k
  rw [FourierDeriv.fourier_fst h₁ hf.2, FourierDeriv.fourier_snd h₁ hf.2]
  simp only [norm_mul, Complex.norm_I, Complex.norm_intCast, one_mul, mul_pow,
    sq_abs, sobolevWeight]
  rw [pow_succ _ m]
  ring

/-- Extend a word of coordinate derivatives by one coordinate. -/
theorem energy_succ_jet (hf : SmoothPeriodic f) (p : List (Fin 2)) (m : ℕ) :
    energy (m+1) (jet p f) =
      energy m (jet p f) + energy m (jet (0 :: p) f) + energy m (jet (1 :: p) f) := by
  simp only [jet_cons, Basis.finTwoProd_zero, Basis.finTwoProd_one]
  exact energy_succ ⟨jet_smooth hf.1 p, jet_periodic hf.2 p⟩ m

/-- Each step in the Sobolev recurrence produces three nonnegative terms.
A bound on the jets through `p.length + m` thus gives an explicit constant. -/
theorem energy_jet_le (hf : SmoothPeriodic f) (m : ℕ) (p : List (Fin 2))
    (hB : ∀ q : List (Fin 2), q.length ≤ p.length + m → ∀ x ∈ cell, |jet q f x| ≤ B) :
    energy m (jet p f) ≤ 3 ^ m * B ^ 2 := by
  induction m generalizing p with
  | zero =>
    rw [pow_zero, one_mul]
    exact energy_zero_le (jet_smooth hf.1 p).continuous (hB p le_rfl)
  | succ m ih =>
    have h (q : List (Fin 2)) (hq : q.length ≤ p.length + 1) :
        energy m (jet q f) ≤ 3 ^ m * B ^ 2 :=
      ih q (fun r hr => hB r (by omega))
    rw [energy_succ_jet hf]
    exact (add_le_add (add_le_add (h p (by omega)) (h (0 :: p) le_rfl)) (h (1 :: p) le_rfl)).trans_eq
      (by rw [pow_succ]; ring)

/-- Conversion from coordinate jet estimates to the Sobolev norm used in
the interpolation and passage to the limit in the Picard iteration. -/
theorem energy_le (hf : SmoothPeriodic f) (m : ℕ)
    (hB : ∀ p : List (Fin 2), p.length ≤ m → ∀ x ∈ cell, |jet p f x| ≤ B) :
    energy m f ≤ 3 ^ m * B ^ 2 :=
  energy_jet_le hf m [] (by simpa only [List.length_nil, zero_add] using hB)

variable {α S : ℝ} {w : ℕ → Path} {v : ℕ → Velocity}

/-- The precise bound required by `SobolevEmbedding.picard_limit`. The
constant can depend on the derivative order, but not the iteration or time. -/
theorem uniform_energy (h : ∀ n, PicardEnergy.Step α S f (w n) (w (n+1)) (v n))
    (h0 : ∀ r ∈ Icc 0 S, w 0 r = f)
    (hjet : ∀ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ n r, r ∈ Icc 0 S →
      ∀ p : List (Fin 2), p.length ≤ m → ∀ x, |jet p (w n r) x| ≤ A)
    (m : ℕ) : ∃ C : ℝ, ∀ i t, t ∈ Icc 0 S → energy m (w i t) ≤ C := by
  obtain ⟨A, _, hA⟩ := hjet m
  exact ⟨3 ^ m * A ^ 2, fun i t ht => energy_le (PicardEnergy.slice_iterate h h0 i ht) m
    (fun p hp x _ => hA i t ht p hp x)⟩

end Gsqg.JetEnergy
