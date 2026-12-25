module

public import Gsqg.FlatSum
public import Gsqg.Spec
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The maximum of the initial series

§6 (`ou:s:X`) and §7, proof of `in:main`. Index 0 denotes the first strip. Its
horizontal support need not be small. The strict maximum belongs to the origin
on the torus, so **every** point of the lattice must be excluded on the plane.
-/

noncomputable section

namespace Gsqg.Plateau

open Filter MeasureTheory Real Set
open scoped Topology ContDiff

theorem volume_cell : volume.real cell = (2 * π) ^ 2 := by
  have h : 0 ≤ π - -π := sub_nonneg.mpr (neg_nonpos.mpr pi_pos.le |>.trans pi_pos.le)
  rw [measureReal_def, cell, Icc_prod_eq, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h]
  ring

/-- Subtracting the zero Fourier coefficient normalizes a continuous datum.
Both integrals exist because the cell is compact. -/
theorem mean_sub_mean {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    mean (fun x => f x - mean f) = 0 := by
  have hc : IsCompact cell := isCompact_Icc
  have hi : IntegrableOn f cell := hf.continuousOn.integrableOn_compact hc
  have hk : IntegrableOn (fun _ => mean f) cell :=
    integrableOn_const hc.measure_lt_top.ne
  unfold mean at hk ⊢
  rw [integral_sub hi hk, setIntegral_const, smul_eq_mul, volume_cell,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 Real.two_pi_pos.ne'), one_mul, sub_self,
    mul_zero]

private theorem reduce_coordinate (x : ℝ) :
    ∃ k : ℤ, x - 2 * π * k ∈ Icc (-π) π := by
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos x (-π)
  rw [zsmul_eq_mul, mul_comm (k : ℝ), show -π + 2 * π = π by ring] at hk
  exact ⟨k, Ico_subset_Icc_self hk⟩

/-- Reduce both coordinates before using a support bound restricted to the cell. -/
theorem reduce_to_cell (x : ℝ × ℝ) : ∃ k, x - lattice k ∈ cell := by
  obtain ⟨m, hm⟩ := reduce_coordinate x.1
  obtain ⟨n, hn⟩ := reduce_coordinate x.2
  refine ⟨(m,n), ?_⟩
  rw [cell, Icc_prod_eq]
  exact ⟨hm, hn⟩

/-- The rectangular support condition only starts with the second strip,
and it is imposed only on a single period cell. -/
theorem eventually_zero {q : ℕ → ℝ × ℝ → ℝ} {r s : ℕ → ℝ}
    (hper : ∀ n x k, q n (x + lattice k) = q n x)
    (hsupp : ∀ n x, x ∈ cell → q (n+1) x ≠ 0 → |x.1| ≤ r n ∧ |x.2| ≤ s n)
    (hr : Tendsto r atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 0))
    {x : ℝ × ℝ} (hx : x ∉ range lattice) : ∀ᶠ n in atTop, q (n+1) x = 0 := by
  obtain ⟨k, hk⟩ := reduce_to_cell x
  let y := x - lattice k
  have hy : y ≠ 0 := fun h => hx ⟨k, (sub_eq_zero.mp h).symm⟩
  have hy' : y.1 ≠ 0 ∨ y.2 ≠ 0 := by
    by_contra! he
    exact hy (Prod.ext he.1 he.2)
  have h : ∀ᶠ n in atTop, r n < |y.1| ∨ s n < |y.2| := by
    rcases hy' with h | h
    · exact (hr.eventually (gt_mem_nhds (abs_pos.mpr h))).mono fun _ hn => Or.inl hn
    · exact (hs.eventually (gt_mem_nhds (abs_pos.mpr h))).mono fun _ hn => Or.inr hn
  filter_upwards [h] with n hn
  have hshift := hper (n+1) (x - lattice k) k
  rw [sub_add_cancel] at hshift
  rw [hshift]
  by_contra hne
  obtain ⟨h₁, h₂⟩ := hsupp n y hk hne
  exact hn.elim (not_lt_of_ge h₁) (not_lt_of_ge h₂)

/-- A single missing positive summand forces strict inequality for the
entire series. There is no assumption of a uniform gap. -/
theorem strict_tsum {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hsum : Summable a)
    (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) (hmiss : ∃ n, b n = 0) :
    (∑' n, a n * b n) < ∑' n, a n := by
  obtain ⟨i, hi⟩ := hmiss
  apply Summable.tsum_lt_tsum_of_nonneg (i := i) _ _ _ hsum
  · exact fun n => mul_nonneg (ha n).le (hb n).1
  · exact fun n => mul_le_of_le_one_right (ha n).le (hb n).2
  · simpa only [hi, mul_zero] using ha i

/-- `ou:theta0` with the index shifted by one. -/
def raw (a : ℕ → ℝ) (q : ℕ → ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑' n, a n * q n x

/-- Uniform convergence at order zero follows from the amplitude majorant. -/
theorem continuous_raw {a : ℕ → ℝ} {q : ℕ → ℝ × ℝ → ℝ}
    (ha : ∀ n, 0 < a n) (hsum : Summable a)
    (hq : ∀ n x, q n x ∈ Icc (0 : ℝ) 1) (hc : ∀ n, Continuous (q n)) :
    Continuous (raw a q) := by
  unfold raw
  refine continuous_tsum (fun n => continuous_const.mul (hc n)) hsum ?_
  intro n x
  rw [Real.norm_of_nonneg (mul_nonneg (ha n).le (hq n x).1)]
  exact mul_le_of_le_one_right (ha n).le (hq n x).2

/-- §7. Use one and the same datum for all conclusions. Only the values at
the origin of the plateaux are needed for strict maximality and evenness. -/
theorem centered_shape {a r s : ℕ → ℝ} {q : ℕ → ℝ × ℝ → ℝ}
    (ha : ∀ n, 0 < a n) (hsum : Summable a)
    (hq : ∀ n x, q n x ∈ Icc (0 : ℝ) 1) (hc : ∀ n, Continuous (q n))
    (h0 : ∀ n, q n 0 = 1) (heven : ∀ n x, q n (-x) = q n x)
    (hper : ∀ n x k, q n (x + lattice k) = q n x)
    (hsupp : ∀ n x, x ∈ cell → q (n+1) x ≠ 0 → |x.1| ≤ r n ∧ |x.2| ≤ s n)
    (hr : Tendsto r atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 0)) :
    let f := fun x => raw a q x - mean (raw a q)
    mean f = 0 ∧ (∀ x k, f (x + lattice k) = f x) ∧ (∀ x, f (-x) = f x) ∧
    (∀ x, x ∉ range lattice → f x < f 0) := by
  refine ⟨mean_sub_mean (continuous_raw ha hsum hq hc), ?_, ?_, ?_⟩
  · intro x k
    simp only [raw, hper]
  · intro x
    simp only [raw, heven]
  · intro x hx
    refine sub_lt_sub_right ?_ _
    have hcenter : raw a q 0 = ∑' n, a n := by simp only [raw, h0, mul_one]
    rw [hcenter]
    obtain ⟨n, hn⟩ := (eventually_zero hper hsupp hr hs hx).exists
    exact strict_tsum (b := fun i => q i x) ha hsum (fun i => hq i x) ⟨n + 1, hn⟩

/-! ## Discharging the summability and shrinkage conditions from `ou:seq` -/

/-- The horizontal half-width `R_b w` in the original physical variables. -/
def horizontal (α l : ℝ) : ℝ :=
  exp (α / 100 * √l) * exp (1000 * log (l ^ (5 / 4 : ℝ)) ^ 2) * exp (-√l)

/-- Conversion from the expression with the integer power of Q in `ou:par2`. -/
theorem horizontal_eq (α l : ℝ) :
    horizontal α l =
      exp (α / 100 * √l) * exp (log (l ^ (5 / 4 : ℝ)) ^ 2) ^ 1000 * exp (-√l) := by
  rw [horizontal, ← Real.exp_natCast_mul]
  norm_num

/-- The scale recursion has explicit solution `L₁^((5/4)^n)`. -/
theorem scale_formula {L : ℕ → ℝ} (hL : 1 < L 0)
    (hstep : ∀ n, L (n+1) = L n ^ (5 / 4 : ℝ)) (n : ℕ) :
    L n = L 0 ^ ((5 / 4 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hstep, ih, pow_succ, Real.rpow_mul (zero_le_one.trans hL.le)]

theorem scale_tendsto {L : ℕ → ℝ} (hL : 1 < L 0)
    (hstep : ∀ n, L (n+1) = L n ^ (5 / 4 : ℝ)) :
    Tendsto L atTop atTop := by
  have hp : Tendsto (fun n : ℕ => (5 / 4 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact ((tendsto_rpow_atTop_of_base_gt_one _ hL).comp hp).congr
    (fun n => (scale_formula hL hstep n).symm)

/-- Zeroth-order majorant for `ou:X`(ii). This only needs `L₁ > 1`. -/
theorem summable_majorant {L : ℕ → ℝ} (hL : 1 < L 0)
    (hstep : ∀ n, L (n+1) = L n ^ (5 / 4 : ℝ)) {c : ℝ} (hc : 0 < c) :
    Summable (fun n => exp (-c * L n)) := by
  have hl := Real.log_pos hL
  have hlin (n : ℕ) : (n : ℝ) / 4 + 1 ≤ (5 / 4 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hgeom : Summable (fun n : ℕ => exp (n * (-c * log (L 0) / 4))) :=
    Real.summable_exp_nat_mul_iff.mpr (by
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hl)
        (by norm_num))
  refine hgeom.of_nonneg_of_le (fun _ => (exp_pos _).le) ?_
  intro n
  apply Real.exp_monotone
  have hm : log (L 0) * (n / 4 : ℝ) ≤ L n := by
    rw [scale_formula hL hstep n, Real.rpow_def_of_pos (zero_lt_one.trans hL)]
    have hp : log (L 0) * (n / 4 : ℝ) ≤ log (L 0) * (5 / 4 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left (by linarith [hlin n]) hl.le
    linarith [Real.add_one_le_exp (log (L 0) * (5 / 4 : ℝ) ^ n)]
  linarith [mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr hc.le)]

/-- For the actual amplitudes, the first strip is a finite exception. -/
theorem summable_amplitudes {a L : ℕ → ℝ} (hL : 1 < L 0)
    (hstep : ∀ n, L (n+1) = L n ^ (5 / 4 : ℝ)) {c : ℝ} (hc : 0 < c)
    (ha : ∀ n, 0 ≤ a (n+1)) (hup : ∀ n, a (n+1) ≤ exp (-c * L n)) :
    Summable a := by
  apply (summable_nat_add_iff 1).mp
  exact (summable_majorant hL hstep hc).of_nonneg_of_le ha hup

/-- `ou:s:X`, before `ou:Cbounds`. Compare the logarithmic loss directly with
`√l`. The bound holds eventually, uniformly over the allowed exponents. -/
theorem horizontal_bound :
    ∀ᶠ l : ℝ in atTop, ∀ α : ℝ, α < 1 → horizontal α l ≤ exp (-(9 / 10 * √l)) := by
  have hb := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / 20000 by norm_num)
  filter_upwards [hb, eventually_gt_atTop 0] with l hl hlpos
  intro α hα
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (sqrt_nonneg _)] at hl
  unfold horizontal
  rw [Real.log_rpow hlpos, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hl, sqrt_nonneg l, mul_le_mul_of_nonneg_right hα.le (sqrt_nonneg l)]

theorem horizontal_tendsto {α : ℝ} (hα : α < 1) :
    Tendsto (horizontal α) atTop (𝓝 0) := by
  have hupper : Tendsto (fun l : ℝ => exp (-(9 / 10 * √l))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Real.tendsto_sqrt_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 9 / 10))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun _ =>
      mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (exp_pos _).le
  · exact horizontal_bound.mono fun _ hl => hl α hα

theorem vertical_tendsto : Tendsto (fun l : ℝ => 5 / 4 * exp (-√l)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, mul_zero] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp Real.tendsto_sqrt_atTop).const_mul
      (5 / 4 : ℝ)

/-- Eventually the preceding scale is at least the current index. In
particular the majorant for differentiated terms may use this lower bound. -/
theorem scale_eventually_linear {L : ℕ → ℝ} (hL : 1 < L 0)
    (hstep : ∀ n, L (n+1) = L n ^ (5 / 4 : ℝ)) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) + 1 ≤ L n := by
  have hp (n : ℕ) : 0 < L n := by
    rw [scale_formula hL hstep n]
    exact Real.rpow_pos_of_pos (zero_lt_one.trans hL) _
  obtain ⟨N, hN⟩ := ((Real.tendsto_log_atTop.comp
      (scale_tendsto hL hstep)).eventually_ge_atTop 8).exists
  change 8 ≤ log (L N) at hN
  have hlin (n : ℕ) (hn : N ≤ n) :
      8 + 2 * ((n : ℝ) - N) ≤ log (L n) := by
    induction n, hn using Nat.le_induction with
    | base => simpa
    | succ n hn ih =>
      rw [hstep, Real.log_rpow (hp n), Nat.cast_succ]
      linarith [Nat.cast_le (α := ℝ) |>.mpr hn]
  filter_upwards [eventually_ge_atTop (N + N)] with n hn
  have hn' : (N : ℝ) + N ≤ n := by exact_mod_cast hn
  linarith [hlin n ((Nat.le_add_right N N).trans hn), Real.log_le_sub_one_of_pos (hp n)]

theorem horizontal_pos (α l : ℝ) : 0 < horizontal α l := by
  unfold horizontal
  exact mul_pos (mul_pos (exp_pos _) (exp_pos _)) (exp_pos _)

/-- Each strip is constant on its own neighborhood, including the first strip
whose plateau depends only on the vertical coordinate. -/
theorem plateau_neighborhoods {q : ℕ → Field} {α δ : ℝ} {L : ℕ → ℝ}
    (hδ : 0 < δ)
    (hp₀ : ∀ x : Point, |x.2| ≤ 3 / 4 * δ → q 0 x = 1)
    (hp : ∀ n (x : Point), |x.1| ≤ 1 / 2 * horizontal α (L n) →
      |x.2| ≤ 3 / 4 * exp (-√(L n)) → q (n+1) x = 1) :
    ∀ j, q j =ᶠ[𝓝 0] fun _ => 1 := by
  rintro (_ | n)
  · exact FlatSum.rectangle_plateau zero_lt_one
      (show 0 < 3 / 4 * δ by positivity) (fun x _ => hp₀ x)
  · refine FlatSum.rectangle_plateau ?_ ?_ (hp n)
    · exact mul_pos (by norm_num : (0:ℝ) < 1/2) (horizontal_pos α (L n))
    · exact mul_pos (by norm_num) (exp_pos _)

/-- Amplitudes in the box `ou:s:X`, including the fixed first amplitude. -/
theorem amplitudes_of_box {a L : ℕ → ℝ} {α δ c C : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hL : 1 < L 0) (hstep : ∀ n, L (n+1) = L n ^ (5 / 4 : ℝ))
    (ha₀ : a 0 = δ ^ α)
    (ha : ∀ n, a (n+1) ∈ Icc (exp (-C * L n)) (exp (-c * L n))) :
    (∀ n, 0 < a n) ∧ Summable a := by
  have hap (n : ℕ) : 0 < a (n+1) := (exp_pos _).trans_le (ha n).1
  refine ⟨?_, summable_amplitudes hL hstep hc (fun n => (hap n).le) (fun n => (ha n).2)⟩
  rintro (_ | n)
  · exact ha₀.symm ▸ Real.rpow_pos_of_pos hδ α
  · exact hap n

/-- All spatial derivative tensors descend along the same lattice. -/
theorem periodic_derivative {q : Field} (h : Periodic q) (k : ℕ) :
    Periodic (iteratedFDeriv ℝ k q) := by
  intro x m
  rw [← iteratedFDeriv_comp_add_right, show (fun z => q (z + lattice m)) = q
    from funext (fun z => h z m)]

/-- Fixed-strip bounds follow by compactness. There is no uniformity in
the strip index or derivative order in this assertion. -/
theorem derivative_bound {q : Field} (hq : SmoothPeriodic q) (k : ℕ) :
    ∃ b : ℝ, ∀ z, ‖iteratedFDeriv ℝ k q z‖ ≤ b := by
  have hcont : Continuous (iteratedFDeriv ℝ k q) :=
    hq.1.continuous_iteratedFDeriv (by simp)
  have hc : IsCompact cell := isCompact_Icc
  obtain ⟨b, hb⟩ := hc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨b, fun z => ?_⟩
  obtain ⟨m, hm⟩ := reduce_to_cell z
  have heq := periodic_derivative hq.2 k (z - lattice m) m
  rw [sub_add_cancel] at heq
  rw [heq]
  exact hb _ hm

private theorem promote_tail {P : ℕ → Prop}
    (h : ∀ᶠ n in atTop, P (n+1)) : ∀ᶠ j in atTop, P j := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨N + 1, ?_⟩
  rintro (_ | n) hn
  · exact False.elim ((Nat.not_succ_le_zero N) hn)
  · exact hN n (Nat.le_of_succ_le_succ hn)

/-- The low-order bounds needed in `ou:X`(ii) are eventual in the strip index
for each fixed derivative order. All exceptional terms are controlled on the
period cell separately. -/
theorem strip_majorants_of_scales {a L : ℕ → ℝ} {q : ℕ → Field} {c : ℝ}
    (hL : 1 < L 0) (hstep : ∀ n, L (n+1) = L n ^ (5 / 4 : ℝ)) (hc : 0 < c)
    (ha : ∀ n, 0 ≤ a (n+1) ∧ a (n+1) ≤ exp (-c * L n))
    (hq : ∀ n, SmoothPeriodic (q n))
    (hscale : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ z ∈ cell,
      exp (-√(L n)) ^ k * ‖iteratedFDeriv ℝ k (q (n+1)) z‖ ≤ B) :
    ∃ v : ℕ → ℕ → ℝ, (∀ k, Summable (v k)) ∧ ∀ k j z,
      ‖iteratedFDeriv ℝ k (fun y => a j * q j y) z‖ ≤ v k j := by
  let prev : ℕ → ℝ := fun j => L (j - 1)
  refine FlatSum.strip_majorants (a := a) (q := q) (fun n => (hq n).1)
    (fun k n => derivative_bound (hq n) k) hc (L := prev) ?_ ?_ ?_
  · apply promote_tail
    simpa only [prev, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      scale_eventually_linear hL hstep
  · exact promote_tail (Eventually.of_forall ha)
  · intro k
    obtain ⟨B, hB, h⟩ := hscale k
    refine ⟨B, hB, promote_tail ?_⟩
    filter_upwards [h] with n hn z
    obtain ⟨m, hm⟩ := reduce_to_cell z
    have heq := periodic_derivative (hq (n+1)).2 k (z - lattice m) m
    rw [sub_add_cancel] at heq
    rw [heq]
    exact hn _ hm

/-- The part of membership in `𝒳` that is used for the shape of a *single*
initial datum. Uniform all-order bounds across choices of data are needed
for compactness, but each individual smooth periodic strip already has
finite derivative bounds on its period cell. -/
structure StripBounds (α δ c C : ℝ) (L threshold a : ℕ → ℝ) (q : ℕ → Field) : Prop where
  amp_first : a 0 = δ ^ α
  amp_later : ∀ n, a (n+1) ∈ Icc (exp (-C * L n)) (exp (-c * L n))
  regular : ∀ n, SmoothPeriodic (q n)
  even : ∀ n x, q n (-x) = q n x
  range : ∀ n x, q n x ∈ Icc (0 : ℝ) 1
  first : ∀ x : Point, |x.2| ≤ 3 / 4 * δ → q 0 x = 1
  later : ∀ n (x : Point), |x.1| ≤ 1 / 2 * horizontal α (L n) →
    |x.2| ≤ 3 / 4 * exp (-√(L n)) → q (n+1) x = 1
  support : ∀ n x, x ∈ cell → q (n+1) x ≠ 0 →
    |x.1| ≤ horizontal α (L n) ∧ |x.2| ≤ 5 / 4 * exp (-√(L n))
  derivatives : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ n, k ≤ FlatSum.orderCap threshold (n+2) (L (n+1)) → ∀ z ∈ cell,
      exp (-√(L n)) ^ k * ‖iteratedFDeriv ℝ k (q (n+1)) z‖ ≤ B

/-- The entire geometric conclusion of §7 for any admissible sequence. This
keeps the same `a,q` throughout. No convergence hypotheses are imposed. -/
theorem datum_of_strips {α δ c C : ℝ} {L threshold a : ℕ → ℝ} {q : ℕ → Field}
    (hα : α < 1) (hδ : 0 < δ) (hc : 0 < c) (hL : 1 < L 0)
    (hstep : ∀ n, L (n+1) = L n ^ (5 / 4 : ℝ))
    (hx : StripBounds α δ c C L threshold a q) :
    Datum (fun z => raw a q z - mean (raw a q)) := by
  obtain ⟨ha, hsum⟩ := amplitudes_of_box hc hδ hL hstep hx.amp_first hx.amp_later
  have hp := plateau_neighborhoods hδ hx.first hx.later
  have ht := scale_tendsto hL hstep
  obtain ⟨hmean, hper, heven, hstrict⟩ := centered_shape ha hsum hx.range
    (fun j => (hx.regular j).1.continuous) (fun j => (hp j).eq_of_nhds)
    hx.even (fun j => (hx.regular j).2) hx.support
    ((horizontal_tendsto hα).comp ht) (vertical_tendsto.comp ht)
  have ht' := (tendsto_add_atTop_iff_nat 1).mpr
    (FlatSum.orderCap_tendsto threshold ht)
  obtain ⟨v, hv, hv'⟩ := strip_majorants_of_scales (a := a) hL hstep hc
    (fun n => ⟨(ha _).le, (hx.amp_later n).2⟩) hx.regular (fun k => by
      obtain ⟨B, hB, h⟩ := hx.derivatives k
      exact ⟨B, hB, (ht'.eventually_ge_atTop k).mono h⟩)
  obtain ⟨hsm, hflat⟩ := FlatSum.smooth_flat_sub (fun n => (hx.regular n).1)
    hp hv hv' (mean (raw a q))
  exact ⟨⟨hsm, hper⟩, hmean, heven, hstrict, hflat⟩

end Gsqg.Plateau
