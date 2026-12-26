module

public import Gsqg.WaveSummation
public import Gsqg.Spec
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Joint smoothness of the radial and horizontal series

Write the radial variable as a fraction of a common admissible radius.
In logarithmic coordinates, differentiation multiplies a mode by a
linear form whose norm is at most twice the degree. The spare quarter
of the radius pays for every finite number of derivatives.
-/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff
namespace Gsqg.Plane.Seed.Reference.Series

open WaveCoefficients (window Coeff)
open WaveSummation (joint)
open WaveBootstrap (weight)

abbrev Index := ℕ × ℤ

def symbol (i : Index) : Point →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((i.1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
  Complex.I • Complex.ofRealCLM.comp ((i.2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem symbol_apply (i : Index) (x : Point) :
    symbol i x = ↑((i.1 : ℝ) * x.1) + Complex.I * ↑((i.2 : ℝ) * x.2) := rfl

theorem symbol_bound (i : Index) (h : i.2 ∈ window i.1) :
    ‖symbol i‖ ≤ 2 * (i.1 : ℝ) := by
  have hk : |(i.2 : ℝ)| ≤ (i.1 : ℝ) := by
    exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp h)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [symbol_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    norm_mul,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs (i.2:ℝ),
    two_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le x) (by positivity))
    (mul_le_mul hk (norm_snd_le x) (norm_nonneg _) (by positivity))

def region : Set Point := Iio (Real.log (3/4)) ×ˢ univ

theorem region_open : IsOpen region := isOpen_Iio.prod isOpen_univ
theorem region_convex : Convex ℝ region := (convex_Iio _).prod convex_univ

theorem exp_bound (i : Index) {x : Point} (hx : x ∈ region) :
    ‖Complex.exp (symbol i x)‖ ≤ (3/4:ℝ)^i.1 := by
  rw [Complex.norm_exp,symbol_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le
    ((Real.exp_le_exp.mpr hx.1.le).trans_eq (Real.exp_log (by norm_num))) _

variable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

def charge (A : Index → E) (j : ℕ) (i : Index) :=
  ‖symbol i‖^j * (3/4:ℝ)^i.1 * ‖A i‖

def Normal (A : Index → E) : Prop := ∀ j, Summable (charge A j)

def term (A : Index → E) (i : Index) (x : Point) := Complex.exp (symbol i x) • A i

def derivative (A : Index → E) (i : Index) (x : Point) : Point →L[ℝ] E :=
  (Complex.exp (symbol i x) • symbol i).smulRight (A i)

def direction (A : Index → E) (v : Point) (i : Index) := symbol i v • A i

theorem term_has (A : Index → E) (i : Index) (x : Point) :
    HasFDerivAt (term A i) (derivative A i x) x :=
  (symbol i).hasFDerivAt.cexp.smul_const (A i)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem term_bound (A : Index → E) (i : Index) {x : Point} (hx : x ∈ region) :
    ‖term A i x‖ ≤ charge A 0 i := by
  rw [term,norm_smul,charge,pow_zero,one_mul]
  exact mul_le_mul_of_nonneg_right (exp_bound i hx) (norm_nonneg _)

theorem derivative_apply (A : Index → E) (i : Index) (x v : Point) :
    derivative A i x v = term (direction A v) i x := by
  exact mul_smul (Complex.exp (symbol i x)) (symbol i v) (A i)

theorem derivative_bound (A : Index → E) (i : Index) {x : Point} (hx : x ∈ region) :
    ‖derivative A i x‖ ≤ charge A 1 i := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold charge; positivity) fun v => ?_
  rw [derivative_apply,term,direction,norm_smul,norm_smul,charge,pow_one]
  exact (mul_le_mul (exp_bound i hx)
    (mul_le_mul_of_nonneg_right ((symbol i).le_opNorm v) (norm_nonneg _))
    (by positivity) (by positivity)).trans_eq (by ring)

variable {A : Index → E}

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem Normal.direction (h : Normal A) (v : Point) : Normal (direction A v) := by
  intro j
  refine Summable.of_nonneg_of_le (fun _ => by unfold charge; positivity)
    ?_ ((h (j+1)).mul_right ‖v‖)
  intro i
  rw [charge,Series.direction,norm_smul,charge,pow_succ]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((symbol i).le_opNorm v) (norm_nonneg _))
    (by positivity)).trans_eq (by ring)

variable [CompleteSpace E]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem Normal.term_sum (h : Normal A) {x : Point} (hx : x ∈ region) :
    Summable fun i => term A i x :=
  Summable.of_norm_bounded (h 0) (fun i => term_bound A i hx)

theorem Normal.has (h : Normal A) {x : Point} (hx : x ∈ region) :
    HasFDerivAt (fun z => ∑' i, term A i z) (∑' i, derivative A i x) x :=
  hasFDerivAt_tsum_of_isPreconnected (h 1) region_open region_convex.isPreconnected
    (fun i x _ => term_has A i x) (fun i _ hx => derivative_bound A i hx)
    hx (h.term_sum hx) hx

theorem Normal.smooth (h : Normal A) (n : ℕ) :
    ContDiffOn ℝ n (fun z => ∑' i, term A i z) region := by
  induction n generalizing A with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hx => (h.has hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      region_open.uniqueDiffOn]
    refine ⟨by simp,fun x => ∑' i, derivative A i x,contDiffOn_clm_apply.mpr ?_,
      fun _ hx => (h.has hx).hasFDerivWithinAt⟩
    intro v
    apply (ih (h.direction v)).congr
    intro x hx
    have hs : Summable (fun i => derivative A i x) :=
      Summable.of_norm_bounded (h 1) (fun i => derivative_bound A i hx)
    change (ContinuousLinearMap.apply ℝ E v) (∑' i, derivative A i x) = _
    rw [(ContinuousLinearMap.apply ℝ E v).map_tsum hs]
    exact tsum_congr fun i => derivative_apply A i x v

end Gsqg.Plane.Seed.Reference.Series
