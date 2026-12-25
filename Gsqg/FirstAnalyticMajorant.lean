module

public import Gsqg.FirstAnalytic
public import Gsqg.Star
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Time-uniform first-lattice majorants in (st:E1g)

The time set may be uncountable. We take the weighted supremum at each
atom before summing over frequencies. This uses the exact lattice
convolution and entails no exchange of a supremum with an integral.
-/

noncomputable section

namespace Gsqg.FirstAnalyticMajorant

open MeasureTheory Set
open scoped ENNReal
open Gsqg.Mixed (first firstGrid spike)
open Gsqg.Wiener (joint analytic horizontal star starPow)

variable {I : Type*} {N : ℕ} {r : I → ℝ} {b u v : I → ℝ → ℝ≥0∞}
    {δ : ℝ≥0∞}

/-- A single mode with both horizontal weights. -/
def peak (r : I → ℝ) (b : I → ℝ → ℝ≥0∞) (k : ℝ) :=
  ⨆ t : I, joint 1 (r t) 1 k * b t k

/-- The time-dependent Wiener norm on a grid of spacing 1/N. -/
def size (N : ℕ) (r : I → ℝ) (b : I → ℝ → ℝ≥0∞) :=
  ∑' i : ℤ, peak r b ((i:ℝ)/N)

theorem size_eq (hN : 0 < N) (r : I → ℝ) (b : I → ℝ → ℝ≥0∞) :
    size N r b = ∫⁻ k, (1 + ENNReal.ofReal |k|) *
      (⨆ t : I, analytic (r t) k * b t k) ∂first N hN := by
  simp only [size, first, Mixed.atoms, lintegral_sum_measure, lintegral_dirac,
    Mixed.firstGrid_apply, ENNReal.mul_iSup]
  refine tsum_congr fun i => iSup_congr fun t => ?_
  simp only [joint, horizontal, one_mul, pow_one]
  ac_rfl

private theorem peak_add (r : I → ℝ) (u v : I → ℝ → ℝ≥0∞) (k : ℝ) :
    peak r (fun t x => u t x + v t x) k ≤ peak r u k + peak r v k := by
  refine iSup_le fun t => ?_
  rw [mul_add]
  exact add_le_add (le_iSup (fun s => joint 1 (r s) 1 k * u s k) t)
    (le_iSup (fun s => joint 1 (r s) 1 k * v s k) t)

theorem size_add (N : ℕ) (r : I → ℝ) (u v : I → ℝ → ℝ≥0∞) :
    size N r (fun t x => u t x + v t x) ≤ size N r u + size N r v := by
  unfold size
  rw [← tsum_add]
  exact tsum_le_tsum fun _ => peak_add r u v _

theorem size_mul (N : ℕ) (r : I → ℝ) (c : ℝ≥0∞) (b : I → ℝ → ℝ≥0∞) :
    size N r (fun t x => c * b t x) = c * size N r b := by
  unfold size peak
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [ENNReal.mul_iSup]
  exact iSup_congr fun t => mul_left_comm _ _ _

theorem size_spike (hN : 0 < N) (r : I → ℝ) (c : ℝ≥0∞) :
    size N r (fun _ => spike c) ≤ c := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  rw [size, tsum_eq_single (0:ℤ)]
  · refine iSup_le fun t => ?_
    simp [joint,analytic,horizontal]
  intro i hi
  have hi' : (i:ℝ) / N ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hi) hn
  simp [peak,Mixed.spike_ne c hi']

/-- On an atomic lattice the representatives off the grid do not affect
the product. This also permits an uncountable time supremum. -/
theorem grid_star (hN : 0 < N) (f g : ℝ → ℝ≥0∞) (n : ℤ) :
    star (first N hN) f g ((n:ℝ)/N) =
      ∑' i : ℤ, f ((n:ℝ)/N - (i:ℝ)/N) * g ((i:ℝ)/N) := by
  have hf : AEMeasurable f (first N hN) := by
    unfold first Mixed.atoms
    exact aemeasurable_sum_measure_iff.mpr fun _ => aemeasurable_dirac
  have he : star (first N hN) f g = star (first N hN) (hf.mk f) g := by
    unfold Wiener.star
    rw [withDensity_congr_ae hf.ae_eq_mk]
  rw [he, Star.first_strip N hN hf.measurable_mk]
  refine tsum_congr fun i => ?_
  rw [← sub_div, ← Int.cast_sub]
  exact congrArg (fun x => x * g ((i:ℝ)/N)) (Mixed.ae_atoms_iff.mp hf.ae_eq_mk (n-i)).symm

/-- Absolute discrete convolution at a single atom. -/
theorem peak_star (hN : 0 < N) (hr : ∀ t, 0 ≤ r t)
    (u v : I → ℝ → ℝ≥0∞) (n : ℤ) :
    peak r (fun t => star (first N hN) (u t) (v t)) ((n:ℝ)/N) ≤
    ∑' i : ℤ, peak r u (((n-i:ℤ):ℝ)/N) * peak r v ((i:ℝ)/N) := by
  refine iSup_le fun t => ?_
  dsimp only
  rw [grid_star hN (u t) (v t), ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [Int.cast_sub, sub_div]
  have hw := Wiener.joint_add 1 (hr t) zero_le_one ((n:ℝ)/N - (i:ℝ)/N) ((i:ℝ)/N)
  rw [sub_add_cancel] at hw
  refine (mul_le_mul_left hw _).trans ?_
  rw [mul_mul_mul_comm]
  let a := (n:ℝ)/N - (i:ℝ)/N
  let c := (i:ℝ)/N
  exact mul_le_mul' (le_iSup (fun s => joint 1 (r s) 1 a * u s a) t)
    (le_iSup (fun s => joint 1 (r s) 1 c * v s c) t)

theorem size_star (hN : 0 < N) (hr : ∀ t, 0 ≤ r t)
    (u v : I → ℝ → ℝ≥0∞) :
    size N r (fun t => star (first N hN) (u t) (v t)) ≤ size N r u * size N r v := by
  refine (tsum_le_tsum (peak_star hN hr u v)).trans_eq ?_
  unfold size
  rw [tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [ENNReal.tsum_mul_right]
  exact congrArg (fun x => x * peak r v ((i:ℝ)/N))
    ((Equiv.subRight i).tsum_eq (fun n : ℤ => peak r u ((n:ℝ)/N)))

private theorem unit_at (hN : 0 < N) (n : ℤ) :
    (Measure.dirac (0:ℝ)).rnDeriv (first N hN) ((n:ℝ)/N) = spike 1 ((n:ℝ)/N) := by
  have he : (first N hN).withDensity (spike 1) = Measure.dirac 0 := by
    change (first N hN).withDensity (({0}:Set ℝ).indicator 1) = Measure.dirac 0
    rw [withDensity_indicator_one (measurableSet_singleton _),
      Measure.restrict_singleton, Mixed.first_zero, one_smul]
  have h : (Measure.dirac (0:ℝ)).rnDeriv (first N hN) =ᵐ[first N hN] spike 1 := by
    rw [← he]
    exact Measure.rnDeriv_withDensity _ (measurable_const.indicator (measurableSet_singleton _))
  exact Mixed.ae_atoms_iff.mp h n

theorem size_power (hN : 0 < N) (hr : ∀ t, 0 ≤ r t) (b : I → ℝ → ℝ≥0∞) (q : ℕ) :
    size N r (fun t => starPow (first N hN) (b t) q) ≤ size N r b ^ q := by
  induction q with
  | zero =>
    rw [pow_zero]
    refine le_trans ?_ (size_spike hN r 1)
    simp only [size, peak, starPow, unit_at hN]
    exact le_rfl
  | succ q ih =>
    rw [pow_succ]
    exact (size_star hN hr (fun t => starPow (first N hN) (b t) q) b).trans
      (mul_le_mul_left ih _)

theorem size_sum (N : ℕ) (r : I → ℝ) (f : ℕ → I → ℝ → ℝ≥0∞) :
    size N r (fun t k => ∑' q, f q t k) ≤ ∑' q, size N r (f q) := by
  unfold size
  conv_rhs => rw [tsum_comm]
  refine tsum_le_tsum fun i => iSup_le fun t => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun q =>
    le_iSup (fun s => joint 1 (r s) 1 ((i:ℝ)/N) * f q s ((i:ℝ)/N)) t

/-- The period error series, with δ = C / 𝖫. -/
def series (hN : 0 < N) (δ : ℝ≥0∞) (b : ℝ → ℝ≥0∞) (k : ℝ) :=
  ∑' q : ℕ, δ^(2*q) * starPow (first N hN) b (2*q) k

theorem size_series (hN : 0 < N) (hr : ∀ t, 0 ≤ r t) (hb : size N r b ≤ 5)
    (hd : δ ≤ 1/10) : size N r (fun t => series hN δ (b t)) ≤ 2 := by
  have hsmall : (δ * size N r b)^2 ≤ 2⁻¹ := by
    refine (pow_le_pow_left₀ zero_le (mul_le_mul' hd hb) 2).trans ?_
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]
  refine (size_sum N r (fun q t k =>
    δ^(2*q) * starPow (first N hN) (b t) (2*q) k)).trans ?_
  rw [← ENNReal.tsum_geometric_two]
  refine tsum_le_tsum fun q => ?_
  rw [size_mul]
  refine (mul_le_mul_right (size_power hN hr b (2*q)) _).trans ?_
  rw [← mul_pow, pow_mul]
  exact pow_le_pow_left₀ zero_le hsmall q

/-- The envelope b = 3δ₀ + 2(σ₁(Z₁)+σ₁(Z₂)). -/
def base (u : I → ℝ → ℝ≥0∞) (t : I) (k : ℝ) := spike 3 k + 2*u t k

theorem size_base (hN : 0 < N) (hu : size N r u ≤ 1) : size N r (base u) ≤ 5 := by
  refine (size_add N r (fun _ => spike 3) (fun t k => 2*u t k)).trans ?_
  rw [size_mul]
  refine (add_le_add (size_spike hN r 3) (mul_le_mul_right hu _)).trans ?_
  norm_num

/-- The majorant g = b ⋆ b ⋆ ∑ δ^(2q) b^⋆(2q). -/
def g (hN : 0 < N) (δ : ℝ≥0∞) (b : ℝ → ℝ≥0∞) :=
  star (first N hN) (star (first N hN) b b) (series hN δ b)

theorem size_g (hN : 0 < N) (hr : ∀ t, 0 ≤ r t) (hu : size N r u ≤ 1)
    (hd : δ ≤ 1/10) :
    size N r (fun t => g hN δ (base u t)) ≤ 50 := by
  have hb := size_base hN hu
  have h₂ := (size_star hN hr (base u) (base u)).trans (mul_le_mul' hb hb)
  refine (size_star hN hr
    (fun t => star (first N hN) (base u t) (base u t))
    (fun t => series hN δ (base u t))).trans ?_
  refine (mul_le_mul' h₂ (size_series hN hr hb hd)).trans ?_
  norm_num

section Pointwise
variable {ρ : ℝ} {x X y Y : ℝ → ℝ≥0∞}

private def Dominates (N : ℕ) (ρ : ℝ) (x X : ℝ → ℝ≥0∞) :=
  ∀ n : ℤ, analytic ρ ((n:ℝ)/N) * x ((n:ℝ)/N) ≤ X ((n:ℝ)/N)

private theorem Dominates.product (hN : 0 < N) (hr : 0 ≤ ρ)
    (hx : Dominates N ρ x X) (hy : Dominates N ρ y Y) :
    Dominates N ρ (star (first N hN) x y) (star (first N hN) X Y) := by
  intro n
  rw [grid_star hN, grid_star hN, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  have hw := Wiener.analytic_add hr ((n:ℝ)/N - (i:ℝ)/N) ((i:ℝ)/N)
  rw [sub_add_cancel] at hw
  refine (mul_le_mul_left hw _).trans ?_
  rw [mul_mul_mul_comm, ← sub_div, ← Int.cast_sub]
  exact mul_le_mul' (hx (n-i)) (hy i)

private theorem Dominates.power (hN : 0 < N) (hr : 0 ≤ ρ)
    (hx : Dominates N ρ x X) (q : ℕ) :
    Dominates N ρ (starPow (first N hN) x q) (starPow (first N hN) X q) := by
  induction q with
  | zero =>
    intro n
    simp only [starPow, unit_at hN]
    by_cases hn : (n:ℝ)/N = 0
    · simp [hn, analytic]
    simp [Mixed.spike_ne (1:ℝ≥0∞) hn]
  | succ q ih => exact Dominates.product hN hr ih hx

private theorem Dominates.series_le (hN : 0 < N) (hr : 0 ≤ ρ)
    (hx : Dominates N ρ x X) (δ : ℝ≥0∞) :
    Dominates N ρ (series hN δ x) (series hN δ X) := by
  intro n
  unfold series
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun q => ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (Dominates.power hN hr hx (2*q) n) _

/-- The stronger pointwise inequality used immediately before (st:E1g). -/
theorem envelope (hN : 0 < N) (hr : ∀ t, 0 ≤ r t)
    (b : I → ℝ → ℝ≥0∞) (δ : ℝ≥0∞) (n : ℤ) :
    (⨆ t, analytic (r t) ((n:ℝ)/N) * g hN δ (b t) ((n:ℝ)/N)) ≤
    g hN δ (fun k => ⨆ t, analytic (r t) k * b t k) ((n:ℝ)/N) := by
  refine iSup_le fun t => ?_
  have h : Dominates N (r t) (b t) (fun k => ⨆ s, analytic (r s) k * b s k) :=
    fun j => le_iSup (fun s => analytic (r s) ((j:ℝ)/N) * b s ((j:ℝ)/N)) t
  exact Dominates.product hN (hr t) (Dominates.product hN (hr t) h h)
    (Dominates.series_le hN (hr t) h δ) n

end Pointwise

/-- (st:E1g) with the actual first-strip radius. The analytic
coefficient of each mode is computed at its own time. -/
theorem st_E1g (hN : 0 < N) {l L : ℝ} (hl : 0 < l) (hL : 0 < L)
    (u : Icc (-(L^40)) (0:ℝ) → ℝ → ℝ≥0∞)
    (hd : δ ≤ 1/10)
    (hu : (∫⁻ k, (1 + ENNReal.ofReal |k|) *
      (⨆ t : Icc (-(L^40)) (0:ℝ), analytic (FirstAnalytic.rho l (L^40) t) k * u t k) ∂first N hN) ≤ 1) :
    (∫⁻ k, (1 + ENNReal.ofReal |k|) *
      (⨆ t : Icc (-(L^40)) (0:ℝ), analytic (FirstAnalytic.rho l (L^40) t) k *
        g hN δ (base u t) k) ∂first N hN) ≤ 50 := by
  let r (t : Icc (-(L^40)) (0:ℝ)) := FirstAnalytic.rho l (L^40) t
  have hr (t) : 0 ≤ r t := (show 0 ≤ l/16/2 by positivity).trans
    (FirstAnalytic.bounds hl (pow_pos hL 40) t.property).1
  exact (size_eq hN r (fun t => g hN δ (base u t))).symm.trans_le
    (size_g hN hr ((size_eq hN r u).trans_le hu) hd)

/-- The geometric-series condition follows at the original period
𝖫 = 2π/δ₁, δ₁ = λ_f/N. Only the coarser lower bound N ≥ L is needed. -/
theorem period_small {C α : ℝ} (hα : 0 < α) (h₁ : α < 1) (hC : 0 ≤ C) (A : ℝ) :
    ∀ᶠ L : ℝ in Filter.atTop, ∀ l ∈ Ioc 0 A,
      ENNReal.ofReal (C / (2*Real.pi / (l / (FirstScale.waveCount α L : ℝ)))) ≤ 1/10 := by
  filter_upwards [Filter.eventually_ge_atTop (2:ℝ),Filter.eventually_ge_atTop (10*C*A)]
    with L hL he
  intro l hl
  have hl' := hl.1
  have hN := (FirstScale.waveCount_bounds hα h₁ hL).2.1
  have hp : 0 < (FirstScale.waveCount α L : ℝ) := by linarith
  have h : C / (2*Real.pi / (l / (FirstScale.waveCount α L : ℝ))) ≤ 1/10 := by
    rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hp]
    have hm := mul_le_mul_of_nonneg_left hl.2 (show 0 ≤ 10*C by positivity)
    linarith only [hm, he, hN, mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three]) hp.le]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- The admissible threshold is independent of the time-dependent data.
Here u = σ₁(Z₁)+σ₁(Z₂), and the wave count is the rounded count
specified in Proposition 5.13. -/
theorem actual {C α : ℝ} (hα : 0 < α) (h₁ : α < 1) (hC : 0 ≤ C) (A : ℝ) :
    ∀ᶠ L : ℝ in Filter.atTop, ∀ l ∈ Ioc 0 A,
      let N := FirstScale.waveCount α L
      let δ := ENNReal.ofReal (C / (2*Real.pi / (l / (N:ℝ))))
      let r := fun t : Icc (-(L^40)) (0:ℝ) => FirstAnalytic.rho l (L^40) t
      ∃ hN : 0 < N, ∀ u, size N r u ≤ 1 →
        size N r (fun t => g hN δ (base u t)) ≤ 50 := by
  filter_upwards [Filter.eventually_ge_atTop (2:ℝ), period_small hα h₁ hC A] with L hL hd
  intro l hl N δ r
  have hN : 0 < N := (FirstScale.first_amplitude_pos hα h₁ hL hl.1).1
  refine ⟨hN, fun u hu => size_g hN ?_ hu (hd l hl)⟩
  intro t
  have hl' := hl.1
  exact (show 0 ≤ l/16/2 by positivity).trans
    (FirstAnalytic.bounds hl' (pow_pos (by linarith : 0 < L) 40) t.property).1

/-- The two bounds in (st:E1) have the same majorant. This form
applies to either τ or σᵢ, with A the corresponding kernel constant. -/
theorem propagated (hN : 0 < N) (hr : ∀ t, 0 ≤ r t) (hu : size N r u ≤ 1)
    (hd : δ ≤ 1/10) (A : ℝ≥0∞)
    (h : ∀ t k, b t k ≤ A * star (first N hN) (g hN δ (base u t)) (v t) k) :
    size N r b ≤ A * (50 * size N r v) := by
  have he : size N r b ≤ size N r (fun t k =>
      A * star (first N hN) (g hN δ (base u t)) (v t) k) :=
    tsum_le_tsum fun _ => iSup_mono fun t => mul_le_mul_right (h t _) _
  rw [size_mul] at he
  exact he.trans (mul_le_mul_right ((size_star hN hr (fun t => g hN δ (base u t)) v).trans
    (mul_le_mul_left (size_g hN hr hu hd) _)) _)

end Gsqg.FirstAnalyticMajorant
