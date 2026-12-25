module

public import Gsqg.HeatCutoff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# A common Gevrey-2 cutoff for §§3, 5, 6 and 7

We use the positive-half-line flat exponential and the normalized primitive
of its product with the reflected exponential. A real differentiation
recursion proves the factorial estimate, including at the junction.
-/

noncomputable section
open Set Real Filter MeasureTheory
open scoped ContDiff Topology

namespace Gsqg.GevreyBump

/-- The weighted family closes under differentiation. -/
def atom (m : ℕ) (x : ℝ) := (x⁻¹)^m * expNegInvGlue x

theorem atom_smooth (m : ℕ) : ContDiff ℝ ∞ (atom m) := by
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using!
    (expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) (Polynomial.X ^ m))

theorem atom_deriv (m : ℕ) :
    deriv (atom m) = fun x => atom (m+2) x - (m : ℝ) * atom (m+1) x := by
  funext x
  have h := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (Polynomial.X ^ m) x).deriv
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.derivative_X_pow, Polynomial.eval_C] at h
  unfold atom
  rw [h]
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_sub_one]
    push_cast
    simp only [pow_succ]
    ring

theorem atom_bound (m : ℕ) (x : ℝ) : |atom m x| ≤ (m.factorial : ℝ) := by
  rcases le_or_gt x 0 with hx|hx
  · simp [atom, expNegInvGlue.zero_of_nonpos hx]
  have h := Real.pow_div_factorial_le_exp x⁻¹ (inv_pos.mpr hx).le m
  rw [atom, expNegInvGlue, ite_eq_right hx.not_ge, abs_of_pos (by positivity),
    Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm]
  exact (div_le_iff₀ (by positivity)).mp h

theorem atom_iterated (n m : ℕ) (x : ℝ) :
    |iteratedDeriv n (atom m) x| ≤ 2^n * ((m+2*n).factorial : ℝ) := by
  induction n generalizing m with
  | zero => simpa using atom_bound m x
  | succ n ih =>
    have hd (j : ℕ) : ContDiffAt ℝ n (atom j) x :=
      ((atom_smooth j).of_le (by simp)).contDiffAt
    rw [iteratedDeriv_succ', atom_deriv, iteratedDeriv_fun_sub (hd (m+2))
      (contDiffAt_const.mul (hd (m+1))), iteratedDeriv_const_mul_field]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, Nat.abs_cast]
    refine (add_le_add (ih (m+2)) (mul_le_mul_of_nonneg_left (ih (m+1))
      (Nat.cast_nonneg m))).trans ?_
    rw [show m+2*n.succ = m+2+2*n by omega, pow_succ, mul_assoc,
      two_mul (↑(m+2+2*n).factorial : ℝ), mul_add]
    apply add_le_add le_rfl
    rw [show m+2+2*n = (m+1+2*n)+1 by omega, Nat.factorial_succ, Nat.cast_mul,
      mul_left_comm (m : ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show m ≤ m+1+2*n+1 by omega)) (by positivity)) (by positivity)

theorem exp_bound (n : ℕ) (x : ℝ) :
    |iteratedDeriv n expNegInvGlue x| ≤ 8^n * (n.factorial : ℝ)^2 := by
  have h := atom_iterated n 0 x
  simp only [show atom 0 = expNegInvGlue by ext; simp [atom], zero_add] at h
  refine h.trans ?_
  have he := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n = n by omega] at he
  have hb : ((2*n).factorial : ℝ) ≤ (2:ℝ)^(2*n) * n.factorial * n.factorial := by
    exact_mod_cast (show (2*n).factorial ≤ 2^(2*n) * n.factorial * n.factorial from by
      rw [← he]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.choose_le_two_pow _ _)))
  refine (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2^n)).trans_eq ?_
  rw [pow_mul, show (8:ℝ) = 2 * 2^2 by norm_num, mul_pow]
  ring

def density (x : ℝ) := expNegInvGlue x * expNegInvGlue (1-x)

theorem density_smooth : ContDiff ℝ ∞ density := by
  unfold density
  fun_prop

theorem density_nonneg (x : ℝ) : 0 ≤ density x :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem density_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < density x :=
  mul_pos (expNegInvGlue.pos_of_pos hx.1) (expNegInvGlue.pos_of_pos (sub_pos.mpr hx.2))

theorem density_left {x : ℝ} (hx : x ≤ 0) : density x = 0 := by
  rw [density, expNegInvGlue.zero_of_nonpos hx, zero_mul]

theorem density_right {x : ℝ} (hx : 1 ≤ x) : density x = 0 := by
  rw [density, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx), mul_zero]

theorem density_bound (n : ℕ) (x : ℝ) :
    |iteratedDeriv n density x| ≤ 16^n * (n.factorial : ℝ)^2 := by
  have hd : ContDiffAt ℝ n expNegInvGlue x :=
    ((expNegInvGlue.contDiff (n := ⊤)).of_le (by simp)).contDiffAt
  have hr : ContDiffAt ℝ n (fun x : ℝ => expNegInvGlue (1-x)) x :=
    ((show ContDiff ℝ ∞ (fun x : ℝ => expNegInvGlue (1-x)) from by fun_prop).of_le (by simp)).contDiffAt
  unfold density
  rw [iteratedDeriv_fun_mul hd hr]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum : (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)) = 2^n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [show (16:ℝ) = 2 * 8 by norm_num, mul_pow, ← hsum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hb : (i.factorial : ℝ) * (n-i).factorial ≤ n.factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos n) (Nat.factorial_mul_factorial_dvd_factorial hi')
  simp only [iteratedDeriv_comp_const_sub, smul_eq_mul, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (exp_bound i x) (Nat.cast_nonneg _))
    (exp_bound (n-i) (1-x)) (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = (n.choose i : ℝ) * (8 ^ i * 8 ^ (n-i)) *
        ((i.factorial : ℝ) * (n-i).factorial)^2 := by ring
    _ ≤ _ := by
      rw [← pow_add, Nat.add_sub_of_le hi']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (by positivity)

def primitive (x : ℝ) := ∫ t in (0:ℝ)..x, density t

theorem primitive_deriv (x : ℝ) : HasDerivAt primitive (density x) x := by
  have hc := density_smooth.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem primitive_smooth : ContDiff ℝ ∞ primitive := by
  rw [contDiff_infty_iff_deriv, show deriv primitive = density from
    funext fun x => (primitive_deriv x).deriv]
  exact ⟨fun x => (primitive_deriv x).differentiableAt, density_smooth⟩

theorem primitive_mono : Monotone primitive :=
  monotone_of_deriv_nonneg (fun x => (primitive_deriv x).differentiableAt)
    (fun x => by rw [(primitive_deriv x).deriv]; exact density_nonneg x)

theorem primitive_left {x : ℝ} (hx : x ≤ 0) : primitive x = 0 := by
  have he : EqOn density (fun _ => 0) (uIcc 0 x) := by
    rw [uIcc_of_ge hx]
    exact fun _ hy => density_left hy.2
  rw [primitive, intervalIntegral.integral_congr he]
  simp

theorem primitive_right {x : ℝ} (hx : 1 ≤ x) : primitive x = primitive 1 := by
  have he : EqOn density (fun _ => 0) (uIcc 1 x) := by
    rw [uIcc_of_le hx]
    exact fun _ hy => density_right hy.1
  have hc := density_smooth.continuous
  rw [primitive, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 x), intervalIntegral.integral_congr he]
  simp [primitive]

theorem mass_positive : 0 < primitive 1 := by
  rw [primitive, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ density_nonneg)
      ((density_smooth.continuous.intervalIntegrable 0 1).1)]
  refine lt_of_lt_of_le (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr
    (zero_lt_one : (0:ℝ) < 1))) (measure_mono ?_)
  exact fun t ht => ⟨(density_pos ht).ne', ht.1, ht.2.le⟩

def transition (x : ℝ) := primitive x / primitive 1

theorem transition_smooth : ContDiff ℝ ∞ transition := primitive_smooth.div_const _

theorem transition_zero {x : ℝ} (hx : x ≤ 0) : transition x = 0 := by
  rw [transition, primitive_left hx, zero_div]

theorem transition_one {x : ℝ} (hx : 1 ≤ x) : transition x = 1 := by
  rw [transition, primitive_right hx, div_self mass_positive.ne']

theorem transition_range (x : ℝ) : transition x ∈ Icc (0:ℝ) 1 := by
  rcases le_total x 0 with hx|hx
  · rw [transition_zero hx]; exact left_mem_Icc.mpr zero_le_one
  rcases le_total 1 x with h|h
  · rw [transition_one h]; exact right_mem_Icc.mpr zero_le_one
  have hh := primitive_mono hx
  rw [primitive_left le_rfl] at hh
  exact ⟨div_nonneg hh mass_positive.le, (div_le_one mass_positive).mpr (primitive_mono h)⟩

theorem transition_deriv : deriv transition = fun x => density x / primitive 1 :=
  funext fun x => ((primitive_deriv x).div_const _).deriv

theorem transition_bound (n : ℕ) (x : ℝ) :
    |iteratedDeriv (n+1) transition x| ≤
      (primitive 1)⁻¹ * (16^n * (n.factorial : ℝ)^2) := by
  rw [iteratedDeriv_succ', transition_deriv, iteratedDeriv_div_const, abs_div,
    abs_of_pos mass_positive, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_left (density_bound n x) (inv_pos.mpr mass_positive).le

/-- With b ≥ 1 exactly one transition can be nonconstant. -/
def shape (b x : ℝ) := transition (b-x) + transition (b+x) - 1

theorem shape_smooth (b : ℝ) : ContDiff ℝ ∞ (shape b) :=
  ((transition_smooth.comp (contDiff_const.sub contDiff_id)).add
    (transition_smooth.comp (contDiff_const.add contDiff_id))).sub contDiff_const

theorem shape_eq {b : ℝ} (hb : 1 ≤ b) (x : ℝ) : shape b x = transition (b-|x|) := by
  rcases le_total 0 x with hx|hx
  · rw [shape, abs_of_nonneg hx, transition_one (show 1 ≤ b+x by linarith)]
    ring
  · rw [shape, abs_of_nonpos hx, transition_one (show 1 ≤ b-x by linarith)]
    ring_nf

theorem shape_even (b x : ℝ) : shape b (-x) = shape b x := by
  rw [shape, shape, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

def B : ℝ := max 16 (2 * (primitive 1)⁻¹)

theorem B_ge : 16 ≤ B := le_max_left _ _

theorem B_one : 1 ≤ B := by linarith [B_ge]

theorem shape_bound {b : ℝ} (hb : 1 ≤ b) (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (shape b) x| ≤ B^(n+1) * (n.factorial : ℝ)^2 := by
  have hB := B_one
  cases n with
  | zero =>
    obtain ⟨h0,h1⟩ := transition_range (b-|x|)
    simpa [shape_eq hb x, abs_of_nonneg h0] using h1.trans hB
  | succ n =>
    have hh : ContDiffAt ℝ (n+1 : ℕ) (fun z : ℝ => transition (b-z)) x :=
      ((transition_smooth.comp (contDiff_const.sub contDiff_id)).of_le (by simp)).contDiffAt
    have hh' : ContDiffAt ℝ (n+1 : ℕ) (fun z : ℝ => transition (b+z)) x :=
      ((transition_smooth.comp (contDiff_const.add contDiff_id)).of_le (by simp)).contDiffAt
    unfold shape
    rw [iteratedDeriv_fun_sub (hh.add hh') contDiffAt_const, iteratedDeriv_fun_add hh hh']
    simp only [iteratedDeriv_comp_const_sub, iteratedDeriv_comp_const_add, smul_eq_mul,
      iteratedDeriv_const, Nat.succ_ne_zero, ite_false, sub_zero]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine (add_le_add (transition_bound n _) (transition_bound n _)).trans ?_
    rw [← two_mul, ← mul_assoc, ← mul_assoc]
    have hc : 2*(primitive 1)⁻¹ ≤ B := le_max_right _ _
    have hfac : (n.factorial : ℝ) ≤ (n+1).factorial :=
      by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    have ht : 16^n ≤ B^(n+1) :=
      (pow_le_pow_left₀ (by norm_num) B_ge n).trans (pow_le_pow_right₀ hB (Nat.le_succ n))
    rw [pow_succ B (n+1), mul_comm (B^(n+1))]
    exact mul_le_mul (mul_le_mul hc ht (by positivity) (by linarith))
      (pow_le_pow_left₀ (by positivity) hfac _) (by positivity) (by positivity)

def scaled (a b x : ℝ) := shape b (a*x)

theorem scaled_smooth (a b : ℝ) : ContDiff ℝ ∞ (scaled a b) :=
  (shape_smooth _).comp (contDiff_const.mul contDiff_id)

theorem scaled_even (a b x : ℝ) : scaled a b (-x) = scaled a b x := by
  rw [scaled, mul_neg, shape_even]
  rfl

theorem scaled_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (x : ℝ) :
    scaled a b x = transition (b-a*|x|) := by
  rw [scaled, shape_eq hb, abs_mul, abs_of_nonneg ha]

theorem scaled_range {a b : ℝ} (hb : 1 ≤ b) (x : ℝ) : scaled a b x ∈ Icc (0:ℝ) 1 := by
  rw [scaled, shape_eq hb]
  exact transition_range _

theorem scaled_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (scaled a b) x| ≤ a^n * (B^(n+1) * (n.factorial : ℝ)^2) := by
  have hd : ContDiff ℝ n (shape b) := (shape_smooth _).of_le (by simp)
  unfold scaled
  simp only [iteratedDeriv_comp_const_mul hd, abs_mul, abs_pow, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (shape_bound hb n _) (pow_nonneg ha _)

/-- The one fixed cutoff, independent of α and the strip parameters. -/
def ρ := scaled 2 2

def K := 2 * B

theorem even (x : ℝ) : ρ (-x) = ρ x := scaled_even _ _ _

theorem range (x : ℝ) : ρ x ∈ Icc (0:ℝ) 1 := scaled_range (by norm_num : (1:ℝ) ≤ 2) _

theorem formula (x : ℝ) : ρ x = transition (2-2*|x|) :=
  scaled_eq (by norm_num) (by norm_num) _

theorem K_pos : 0 < K := mul_pos zero_lt_two (by linarith [B_one])

theorem cutoff : HeatCutoff.Cutoff ρ K where
  positive := K_pos
  smooth := scaled_smooth _ _
  plateau x hx := by rw [formula]; exact transition_one (by linarith)
  support x hx := by rw [formula]; exact transition_zero (by linarith)
  gevrey n x := by
    refine (scaled_bound (a := 2) (b := 2) (by norm_num) (by norm_num) n x).trans ?_
    have hb : 0 < B := by linarith [B_one]
    rw [K, mul_pow, ← mul_assoc]
    gcongr
    norm_num
    omega

theorem exists_cutoff : ∃ (f : ℝ → ℝ) (L : ℝ), HeatCutoff.Cutoff f L ∧
    (∀ x, f (-x) = f x) ∧ ∀ x, f x ∈ Icc (0:ℝ) 1 := ⟨ρ, K, cutoff, even, range⟩

theorem measurable : Measurable ρ := cutoff.smooth.continuous.measurable

theorem abs_le (x : ℝ) : |ρ x| ≤ 1 := by rw [abs_of_nonneg (range x).1]; exact (range x).2

/-- The auxiliary cutoff in the proof of (st:ext) has a different plateau.
The same constant K works for every strip scale R. -/
def exterior (R : ℝ) := scaled (2/R) (7/2)

theorem exterior_properties {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (exterior R) ∧
    (∀ x, exterior R (-x) = exterior R x) ∧
    (∀ x, exterior R x ∈ Icc (0:ℝ) 1) ∧
    (∀ x, |x| ≤ 5/4*R → exterior R x = 1) ∧
    (∀ x, 7/4*R ≤ |x| → exterior R x = 0) ∧
    ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n (exterior R) x| ≤
      K^(n+1) * (n.factorial : ℝ)^2 / R^n := by
  have ha : 0 < 2/R := by positivity
  have hb : (1:ℝ) ≤ 7/2 := by norm_num
  refine ⟨scaled_smooth _ _, scaled_even _ _, scaled_range hb, ?_, ?_, ?_⟩
  · intro x hx
    rw [exterior, scaled_eq ha.le hb]
    apply transition_one
    rw [div_mul_eq_mul_div]
    have he : 2*|x|/R ≤ 5/2 := (div_le_iff₀ hR).mpr (by linarith)
    linarith
  · intro x hx
    rw [exterior, scaled_eq ha.le hb]
    apply transition_zero
    rw [div_mul_eq_mul_div]
    have he : 7/2 ≤ 2*|x|/R := (le_div_iff₀ hR).mpr (by linarith)
    linarith
  · intro n x
    refine (scaled_bound ha.le hb n x).trans ?_
    have hp : 0 < B := by linarith [B_one]
    rw [div_pow, div_mul_eq_mul_div, ← mul_assoc, K, mul_pow]
    gcongr
    norm_num
    omega

/-- The auxiliary initial-data cutoff in the construction of (S3). -/
def initial := scaled (10/3) 3

theorem initial_properties :
    ContDiff ℝ ∞ initial ∧
    (∀ x, initial (-x) = initial x) ∧
    (∀ x, initial x ∈ Icc (0:ℝ) 1) ∧
    (∀ x, |x| ≤ 6/10 → initial x = 1) ∧
    (∀ x, 9/10 ≤ |x| → initial x = 0) := by
  have ha : (0:ℝ) ≤ 10/3 := by norm_num
  have hb : (1:ℝ) ≤ 3 := by norm_num
  refine ⟨scaled_smooth _ _, scaled_even _ _, scaled_range hb, ?_, ?_⟩
  · intro x hx
    rw [initial, scaled_eq ha hb]
    exact transition_one (by linarith)
  · intro x hx
    rw [initial, scaled_eq ha hb]
    exact transition_zero (by linarith)

/-- Identity with the half-line normalization of §7. -/
theorem transition_integral (x : ℝ) :
    transition x = (∫ t in Iic x, density t) / (∫ t in (0:ℝ)..1, density t) := by
  rw [transition]
  congr 1
  rcases le_total x 0 with hx|hx
  · rw [primitive_left hx]
    exact (setIntegral_eq_zero_of_forall_eq_zero fun _ ht =>
      density_left ((mem_Iic.mp ht).trans hx)).symm
  rw [primitive, intervalIntegral.integral_of_le hx, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards with t
  rcases le_or_gt t 0 with ht|ht
  · simp [indicator, density_left ht]
  · simp [indicator, ht]

theorem compact : HasCompactSupport ρ := by
  refine HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (K := Icc (-1:ℝ) 1) ?_
  intro x hx
  exact _root_.abs_le.mp (le_of_not_ge (fun h => hx (cutoff.support x h)))

end Gsqg.GevreyBump
