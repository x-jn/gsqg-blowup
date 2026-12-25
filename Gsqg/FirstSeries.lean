module

public import Gsqg.FirstAnalyticMajorant
public import Gsqg.CompositionSeries

@[expose] public section

/-!
# Summing the odd image correction

The power after extracting the graph difference is 2q+2 for q ≥ 0.
Factoring the first two copies of b out of the series yields the exact
majorant g of (st:E1). Absolute convergence is proved before passing
from the coefficient series to physical synthesis.
-/

noncomputable section
namespace Gsqg.FirstSeries

open MeasureTheory Filter
open scoped ENNReal
open Wiener
open Mixed (first)
open FirstAnalyticMajorant (g size base)

variable {N : ℕ} {b z : ℝ → ℝ≥0∞} {δ A : ℝ≥0∞}

private theorem extract {m : Measure ℝ} [SigmaFinite m] (hm : (m ∗ m) ≪ m)
    (b z : ℝ → ℝ≥0∞) (n : ℕ) :
    star m (starPow m b (n+2)) z =ᵐ[m] sandwich m (star m b b) (starPow m b n) z := by
  apply (withDensity_eq_iff_of_sigmaFinite (measurable_star _ _ _).aemeasurable
    (measurable_sandwich _ _ _ _).aemeasurable).mp
  rw [sandwich_spec hm, star_spec hm, star_spec hm, starPow, star_spec hm, starPow, star_spec hm,
    Measure.conv_assoc (m.withDensity (starPow m b n)), Measure.conv_comm (m.withDensity (starPow m b n))]

/-- The identity holds at all atoms, including the mean. -/
theorem series_eq (hN : 0 < N) (δ : ℝ≥0∞) (b z : ℝ → ℝ≥0∞) :
    (fun k => ∑' q : ℕ, δ^(2*q) *
      star (first N hN) (starPow (first N hN) b (2*q+2)) z k) =ᵐ[first N hN]
      star (first N hN) (g hN δ b) z := by
  have hm := first_conv_ac N hN
  refine EventuallyEq.trans ?_ (sandwich_series hm (star (first N hN) b b) z
    (fun q => measurable_starPow _ b (2*q)) (fun q => δ^(2*q)))
  filter_upwards [ae_all_iff.mpr (fun q : ℕ => extract hm b z (2*q))] with k hk
  exact tsum_congr fun q => congrArg (δ^(2*q) * ·) (hk q)

theorem sum_le (hN : 0 < N) {U : ℕ → ℝ → ℝ≥0∞}
    (hu : ∀ q, ∀ᵐ k ∂first N hN, U q k ≤ A * δ^(2*q) *
      star (first N hN) (starPow (first N hN) b (2*q+2)) z k) :
    ∀ᵐ k ∂first N hN, (∑' q, U q k) ≤ A * star (first N hN) (g hN δ b) z k := by
  filter_upwards [ae_all_iff.mpr hu,series_eq hN δ b z] with k hk he
  rw [← he, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun q => (hk q).trans_eq (mul_assoc ..)

private theorem geometric (hN : 0 < N) (hb : bracket (first N hN) 0 b ≤ 5)
    (hd : δ ≤ 1/10) : bracket (first N hN) 0 (FirstAnalyticMajorant.series hN δ b) ≤ 2 := by
  have hsmall : (δ * bracket (first N hN) 0 b)^2 ≤ 2⁻¹ := by
    refine (pow_le_pow_left₀ zero_le (mul_le_mul' hd hb) 2).trans ?_
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]
  unfold FirstAnalyticMajorant.series
  rw [bracket_series (fun q => measurable_starPow (first N hN) b (2*q)),
    ← ENNReal.tsum_geometric_two]
  refine tsum_le_tsum fun q => ?_
  refine (mul_le_mul_right (bracket_starPow (first_conv_ac N hN) (by simp)
    (le_refl 0) b (2*q)) _).trans ?_
  rw [← mul_pow, pow_mul]
  exact pow_le_pow_left₀ zero_le hsmall q

theorem bracket_g (hN : 0 < N) (hb : bracket (first N hN) 0 b ≤ 5)
    (hd : δ ≤ 1/10) : bracket (first N hN) 0 (g hN δ b) ≤ 50 := by
  have hm := first_conv_ac N hN
  have ht := (bracket_star hm (le_refl 0) b b).trans (mul_le_mul' hb hb)
  refine (bracket_star hm (le_refl 0) _ _).trans ((mul_le_mul' ht (geometric hN hb hd)).trans ?_)
  norm_num

theorem absolute {E : Type*} [NormedAddCommGroup E] (hN : 0 < N)
    (hb : bracket (first N hN) 0 b ≤ 5) (hd : δ ≤ 1/10)
    (hz : bracket (first N hN) 0 z < ⊤) (hA : A < ⊤)
    {U : ℕ → ℝ → E} (hU : ∀ q, Integrable (U q) (first N hN))
    (hu : ∀ q, ∀ᵐ k ∂first N hN, ‖U q k‖ₑ ≤ A * δ^(2*q) *
      star (first N hN) (starPow (first N hN) b (2*q+2)) z k) :
    Absolute (first N hN) (analytic 0) U := by
  refine absolute_of_bound (fun q => (hU q).1) (measurable_analytic 0)
    (B := fun k => A * star (first N hN) (g hN δ b) z k) ?_
    (sum_le hN (U := fun q k => ‖U q k‖ₑ) hu)
  rw [← bracket_eq (measurable_const.fun_mul (measurable_star _ _ _)),
    bracket_smul (measurable_star _ _ _)]
  have h := (bracket_star (first_conv_ac N hN) (le_refl 0) (g hN δ b) z).trans
    (mul_le_mul_left (bracket_g hN hb hd) _)
  exact (mul_le_mul_right h _).trans_lt (by finiteness)

section Timed
variable {I : Type*} {r : I → ℝ} {u v w : I → ℝ → ℝ≥0∞}

theorem size_mono (hN : 0 < N) (r : I → ℝ) (hu : ∀ t, u t ≤ᵐ[first N hN] v t) :
    size N r u ≤ size N r v := by
  exact tsum_le_tsum fun i => iSup_mono fun t => mul_le_mul_right (Mixed.ae_atoms_iff.mp (hu t) i) _

theorem size_bound (hN : 0 < N) (hr : ∀ t, 0 ≤ r t)
    (hu : size N r u ≤ 1) (hd : δ ≤ 1/10)
    (h : ∀ t, ∀ᵐ k ∂first N hN,
      w t k ≤ A * star (first N hN) (g hN δ (base u t)) (v t) k) :
    size N r w ≤ A * (50 * size N r v) := by
  have he := size_mono hN r (v := fun t k =>
    A * star (first N hN) (g hN δ (base u t)) (v t) k) h
  rw [FirstAnalyticMajorant.size_mul] at he
  exact he.trans (mul_le_mul_right
    ((FirstAnalyticMajorant.size_star hN hr (fun t => g hN δ (base u t)) v).trans
      (mul_le_mul_left (FirstAnalyticMajorant.size_g hN hr hu hd) _)) _)

end Timed

theorem bracket_le_size {I : Type*} {r : I → ℝ} (hN : 0 < N)
    (u : I → ℝ → ℝ≥0∞) (t : I) (ht : 0 ≤ r t) :
    bracket (first N hN) 0 (u t) ≤ size N r u := by
  rw [bracket,mass,first,Star.lintegral_atoms_weighted]
  refine tsum_le_tsum fun n => ?_
  rw [Mixed.firstGrid_apply]
  let k := (n:ℝ)/N
  have hp : 1 ≤ joint 1 (r t) 1 k := by
    rw [joint, pow_one]
    exact one_le_mul_of_one_le_of_one_le (analytic_ge_one ht k) (le_add_right le_rfl)
  have h0 : analytic 0 k = 1 := by simp [analytic]
  change u t k * analytic 0 k ≤ _
  rw [h0,mul_one]
  exact (le_mul_of_one_le_left zero_le hp).trans (le_iSup (fun s => joint 1 (r s) 1 k * u s k) t)

/-- Actual Taylor weight including the polynomial factor 12 for each
of the 2q+2 undifferenced inputs. -/
def cost (C P α : ℝ) := 16 * (12*C)^2 * P^(-1-α)

theorem weight {C P α w : ℝ} (hC : 0 ≤ C) (hP : 0 < P) (q : ℕ)
    (hw : w ≤ C^(2*q+2) * P ^ (-α-((2*q+2:ℕ):ℝ))) :
    ENNReal.ofReal (16*P*w) * 12^(2*q+2) ≤
      ENNReal.ofReal (cost C P α) * (ENNReal.ofReal (12*C/P))^(2*q) := by
  have he : 16*P*(C^(2*q+2) * P ^ (-α-((2*q+2:ℕ):ℝ))) * 12^(2*q+2) =
      cost C P α * (12*C/P)^(2*q) := by
    have hp : P * P ^ (-α-((2*q+2:ℕ):ℝ)) = P^(-1-α) / P^(2*q) := by
      rw [← Real.rpow_natCast P (2*q), ← Real.rpow_sub hP, mul_comm,
        ← Real.rpow_add_one hP.ne']
      congr 1
      push_cast
      ring
    unfold cost
    rw [mul_assoc 16 P, mul_left_comm P, hp,div_pow,mul_pow,pow_add,pow_add]
    ring
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ 16*P by positivity))
    (show (0:ℝ) ≤ 12^(2*q+2) by positivity)
  have hc : 0 ≤ cost C P α := by unfold cost; positivity
  have hx := ENNReal.ofReal_le_ofReal (hb.trans_eq he)
  rw [ENNReal.ofReal_mul' (by positivity : (0:ℝ) ≤ 12^(2*q+2)),
      ENNReal.ofReal_mul hc,ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ 12*C/P)] at hx
  simpa only [show ENNReal.ofReal 12 = 12 by norm_num] using hx

end Gsqg.FirstSeries
