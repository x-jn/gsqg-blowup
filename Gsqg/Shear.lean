module

public import Gsqg.Velocity
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Complex.OperatorNorm

@[expose] public section

/-!
# Uniform estimates, commuting derivatives, and stationary shears

The Sobolev step in ou:local(i) uses two full orders above the derivative
being bounded. All Fourier sums below use the normalization of in:eq.
-/

noncomputable section

open Filter Set
open scoped Real ContDiff

namespace Gsqg.Shear

open Synthesis

/-- Sobolev norm in the angular Fourier convention, with normalized cell volume. -/
def H (n : ℕ) (f : Field) : ℝ :=
  √(∑' k, Decay.sobolevWeight n k * ‖fourier f k‖ ^ 2)

/-- A finite constant independent of the function and exponent. -/
def embedding (m : ℕ) : ℝ :=
  √(∑' k : Mode, 1 / weight k ^ 4) * √((3 : ℝ) ^ (m + 2))

theorem embedding_nonneg (m : ℕ) : 0 ≤ embedding m := by unfold embedding; positivity

theorem weight_sq (k : Mode) :
    weight k ^ 2 ≤ 3 * (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
  unfold weight Decay.weight
  rw [← sq_abs (k.1 : ℝ), ← sq_abs (k.2 : ℝ)]
  nlinarith [sq_nonneg (1 - |(k.1 : ℝ)|), sq_nonneg (1 - |(k.2 : ℝ)|),
    sq_nonneg (|(k.1 : ℝ)| - |(k.2 : ℝ)|)]

theorem weight_pow (k : Mode) (n : ℕ) :
    (weight k ^ n) ^ 2 ≤ 3 ^ n * Decay.sobolevWeight n k := by
  rw [← pow_mul, mul_comm n, pow_mul, Decay.sobolevWeight, ← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) (weight_sq k) _

variable {f : Field} {α : ℝ}

/-- Cauchy–Schwarz with the summable lattice weight w(k)⁻⁴. -/
theorem moment_bound (hf : SmoothPeriodic f) (m : ℕ) :
    (∑' k, weight k ^ m * ‖fourier f k‖) ≤ embedding m * H (m + 2) f := by
  refine le_of_tendsto ((moments hf m).hasSum) (Eventually.of_forall fun s => ?_)
  let a := fun k => 1 / weight k ^ 2
  let b := fun k => weight k ^ (m + 2) * ‖fourier f k‖
  have h (k : Mode) : weight k ^ m * ‖fourier f k‖ = a k * b k := by
    simp only [a, b, pow_add]
    have hpos := weight_pos k
    field_simp
  have ha : (∑ k ∈ s, a k ^ 2) ≤ ∑' k : Mode, 1 / weight k ^ 4 := by
    simp only [a, div_pow, one_pow, ← pow_mul, show 2 * 2 = 4 by rfl]
    exact Decay.summable_plane.sum_le_tsum s (fun k _ => by positivity)
  have hb : (∑ k ∈ s, b k ^ 2) ≤
      3 ^ (m + 2) * ∑' k, Decay.sobolevWeight (m + 2) k * ‖fourier f k‖ ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((Decay.summable_sobolev hf (m+2)).sum_le_tsum s
        (fun k _ => mul_nonneg (Decay.sobolevWeight_nonneg _ _) (sq_nonneg _))) (by positivity))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [show b k = weight k ^ (m + 2) * ‖fourier f k‖ from rfl, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_pow k _) (sq_nonneg _)
  simp_rw [h]
  refine (Real.sum_mul_le_sqrt_mul_sqrt s a b).trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ (3 : ℝ) ^ (m+2)), embedding, H, mul_assoc]

theorem term_bound (a : Mode → ℂ) (n : ℕ) (k : Mode) (x : Point) :
    ‖iteratedFDeriv ℝ n (fun y => a k * basis k y) x‖ ≤ weight k ^ n * ‖a k‖ := by
  change ‖iteratedFDeriv ℝ n (fun y => a k • basis k y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' ((basis_smooth k).of_le (by simp)).contDiffAt,
    norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (basis_bound k n x) (norm_nonneg _)

/-- Termwise differentiation under a uniform summable bound at each order. -/
theorem realSeries_bound {a : Mode → ℂ} (ha : Moments a) (n : ℕ) (x : Point) :
    ‖iteratedFDeriv ℝ n (realSeries a) x‖ ≤ ∑' k, weight k ^ n * ‖a k‖ := by
  have h := Complex.reCLM.norm_iteratedFDeriv_comp_left ((series_smooth ha).contDiffAt
    (x := x)) (by simp : (n : WithTop ℕ∞) ≤ ∞)
  rw [Complex.reCLM_norm, one_mul] at h
  refine h.trans ?_
  unfold series
  rw [iteratedFDeriv_tsum_apply (N := ⊤) (𝕜 := ℝ)
    (f := fun k y => a k * basis k y)
    (v := fun i k => weight k ^ i * ‖a k‖)
    (fun k => contDiff_const.mul (basis_smooth k))
    (fun i _ => ha i) (fun i k z _ => term_bound a i k z) (le_top : (n : ℕ∞) ≤ ⊤)]
  exact tsum_of_norm_bounded (ha n).hasSum (fun k => term_bound a n k x)

theorem spatial_bound (hf : SmoothPeriodic f) (n : ℕ) (x : Point) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ embedding n * H (n + 2) f := by
  have h := realSeries_bound (moments hf) n x
  rw [inversion hf] at h
  exact h.trans (moment_bound hf n)

/-- The H³ control of the spatial gradient in the first Picard estimate. -/
theorem grad_bound (hf : SmoothPeriodic f) (x : Point) :
    gradSize f x ≤ √2 * embedding 1 * H 3 f := by
  have h := spatial_bound hf 1 x
  rw [norm_iteratedFDeriv_one] at h
  have h₁ := (fderiv ℝ f x).le_opNorm (1,0)
  have h₂ := (fderiv ℝ f x).le_opNorm (0,1)
  simp [Prod.norm_def] at h₁ h₂
  have h₃ := sq_le_sq.mpr (h₁.trans ((le_abs_self _)))
  have h₄ := sq_le_sq.mpr (h₂.trans ((le_abs_self _)))
  refine le_trans ?_ (show √2 * ‖fderiv ℝ f x‖ ≤ _ by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
  unfold gradSize
  rw [← Real.sqrt_sq (norm_nonneg (fderiv ℝ f x)), ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by linarith)

theorem coeff_bound (d : Mode → ℝ)
    (hd : ∀ k, |d k * symbol α k| ≤ 1) (f : Field) (k : Mode) :
    ‖coeff α f d k‖ ≤ ‖fourier f k‖ := by
  simp only [coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  rw [← abs_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hd k)

/-- No extra spatial derivative is lost in the velocity estimate. -/
theorem velocity_component_bound (hf : SmoothPeriodic f)
    (d : Mode → ℝ) (hd : ∀ k, |d k * symbol α k| ≤ 1) (n : ℕ) (x : Point) :
    ‖iteratedFDeriv ℝ n (realSeries (coeff α f d)) x‖ ≤ embedding n * H (n + 2) f := by
  have hh (n : ℕ) (k : Mode) :
      weight k ^ n * ‖coeff α f d k‖ ≤ weight k ^ n * ‖fourier f k‖ :=
    mul_le_mul_of_nonneg_left (coeff_bound d hd f k) (pow_nonneg (weight_pos k).le _)
  have hm : Moments (coeff α f d) := fun m => (moments hf m).of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (weight_pos k).le _) (norm_nonneg _)) (hh m)
  exact (realSeries_bound hm n x).trans
    (((hm n).tsum_le_tsum (hh n) (moments hf n)).trans (moment_bound hf n))

theorem velocity_bound (hα : α ≤ 1) (hf : SmoothPeriodic f) (n : ℕ) (x : Point) :
    ‖iteratedFDeriv ℝ n (fun y => (velocity α f y).1) x‖ ≤ embedding n * H (n + 2) f ∧
    ‖iteratedFDeriv ℝ n (fun y => (velocity α f y).2) x‖ ≤ embedding n * H (n + 2) f :=
  ⟨velocity_component_bound hf west
    (fun k => by simpa only [west, neg_mul, abs_neg] using Decay.snd_symbol_bound hα k) n x,
    velocity_component_bound hf north (Decay.fst_symbol_bound hα) n x⟩

/-- Spatial differentiation multiplies the coefficient by i times the
pairing with the frequency vector, in the physical 2π convention. -/
theorem fourier_derivative (hf : SmoothPeriodic f) (v : Point) (k : Mode) :
    fourier (fun x => fderiv ℝ f x v) k =
      (v.1 * (Complex.I * k.1) + v.2 * (Complex.I * k.2)) * fourier f k := by
  have h (x : Point) : fderiv ℝ f x v =
      v.1 * fderiv ℝ f x (1,0) + v.2 * fderiv ℝ f x (0,1) := by
    have he : v.1 • ((1,0) : Point) + v.2 • ((0,1) : Point) = v := by
      ext <;> simp
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, he]
  have hc := hf.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  simp_rw [h]
  rw [FourierDeriv.fourier_add
    (f := fun x => v.1 * fderiv ℝ f x (1,0))
    (g := fun x => v.2 * fderiv ℝ f x (0,1))
    (continuous_const.mul (FourierDeriv.derivative_continuous hc (1,0)))
    (continuous_const.mul (FourierDeriv.derivative_continuous hc (0,1))),
    Constant.fourier_scale, Constant.fourier_scale, FourierDeriv.fourier_fst hc hf.2,
    FourierDeriv.fourier_snd hc hf.2]
  ring

/-- The Fourier constitutive law commutes with directional derivatives. -/
theorem velocity_differentiation (hf : SmoothPeriodic f) (hα : α ≤ 2) (v : Point) :
    (fun x => fderiv ℝ (velocity α f) x v) =
      velocity α (fun x => fderiv ℝ f x v) := by
  have h := velocity_smooth hα hf
  have hp := velocity_periodic α f
  have hf' := Decay.smooth_periodic_deriv hf v
  have h₁ : SmoothPeriodic (fun x => (velocity α f x).1) :=
    ⟨h.fst, fun x k => congrArg Prod.fst (hp x k)⟩
  have h₂ : SmoothPeriodic (fun x => (velocity α f x).2) :=
    ⟨h.snd, fun x k => congrArg Prod.snd (hp x k)⟩
  refine FourierUnique.velocity_unique
    ((h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    (velocity_smooth hα hf').continuous (fun x k => ?_) (velocity_periodic _ _) ?_
    (velocity_law hα hf')
  · rw [Quotient.periodic_fderiv hp]
  intro k
  have h₁' (x : Point) : (fderiv ℝ (velocity α f) x v).1 =
      fderiv ℝ (fun y => (velocity α f y).1) x v := by
    exact congrArg (fun L : Point →L[ℝ] ℝ => L v)
      ((h.differentiable (by simp) x).hasFDerivAt.fst.fderiv.symm)
  have h₂' (x : Point) : (fderiv ℝ (velocity α f) x v).2 =
      fderiv ℝ (fun y => (velocity α f y).2) x v := by
    exact congrArg (fun L : Point →L[ℝ] ℝ => L v)
      ((h.differentiable (by simp) x).hasFDerivAt.snd.fderiv.symm)
  simp_rw [h₁', h₂', fourier_derivative h₁, fourier_derivative h₂,
    fourier_derivative hf, (velocity_law hα hf k).1, (velocity_law hα hf k).2]
  constructor <;> ring

/-- Passage from the scalar uniform estimate for the kernel to the
corresponding estimate on the velocity derivative in ou:local(i). -/
theorem velocity_derivative_bound (hf : SmoothPeriodic f) (hα : α ≤ 2)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hu : ∀ g, SmoothPeriodic g → ∀ b : ℝ, 0 ≤ b → (∀ x, |g x| ≤ b) →
      ∀ x, ‖velocity α g x‖ ≤ C * b) (hd : ∀ x, ‖fderiv ℝ f x‖ ≤ B)
    (x : Point) : ‖fderiv ℝ (velocity α f) x‖ ≤ C * B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hB)
  intro v
  rw [congrFun (velocity_differentiation hf hα v) x, mul_assoc]
  refine hu _ (Decay.smooth_periodic_deriv hf v) _ (mul_nonneg hB (norm_nonneg _)) ?_ x
  intro y
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ f y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hd y) (norm_nonneg _))

/-- A shear with arbitrary smooth periodic profile, along an integer direction. -/
def liftProfile (p : Mode) (g : ℝ → ℝ) : Field := g ∘ Constant.angle p

theorem liftProfile_regular (p : Mode) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hp : Function.Periodic g (2 * π)) : SmoothPeriodic (liftProfile p g) := by
  refine ⟨hg.comp_continuousLinearMap, ?_⟩
  intro x k
  simp only [liftProfile, Function.comp_apply, Constant.angle_lattice]
  simpa only [zsmul_eq_mul] using hp.zsmul (p.1 * k.1 + p.2 * k.2) (Constant.angle p x)

theorem liftProfile_deriv (p : Mode) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (x v : Point) :
    fderiv ℝ (liftProfile p g) x v = deriv g (Constant.angle p x) * Constant.angle p v := by
  rw [liftProfile, (((hg.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x
    (Constant.angle p).hasFDerivAt).fderiv]
  rfl

/-- The velocity of a shear has zero normal component. This also covers
nonprimitive directions, without changing the torus or the multiplier. -/
theorem tangent (hα : α ≤ 2) (p : Mode) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hp : Function.Periodic g (2 * π)) :
    (fun x => Constant.angle p (velocity α (liftProfile p g) x)) = 0 := by
  let v : Point := (-(p.2 : ℝ), p.1)
  let f := liftProfile p g
  let u := velocity α f
  have hf := liftProfile_regular p hg hp
  have hu : Continuous u := (velocity_smooth hα hf).continuous
  have eqn : (fun x => fderiv ℝ f x v) = 0 := by
    funext x
    change fderiv ℝ (liftProfile p g) x v = 0
    rw [liftProfile_deriv p hg, show Constant.angle p v = 0 by
      simp only [v, Constant.angle_apply]; ring, mul_zero]
  refine FourierUnique.fourier_injective ((Constant.angle p).continuous.comp hu)
    continuous_const (fun x k => congrArg (Constant.angle p) (velocity_periodic α f x k))
    (fun _ _ => rfl) ?_
  intro k
  have hz := fourier_derivative hf v k
  rw [eqn, show fourier (0 : Field) k = 0 by simp [fourier]] at hz
  change fourier (fun x => Constant.angle p (u x)) k = fourier (0 : Field) k
  simp_rw [Constant.angle_apply]
  rw [FourierDeriv.fourier_add (f := fun x => p.1 * (u x).1)
      (g := fun x => p.2 * (u x).2) (continuous_const.mul hu.fst) (continuous_const.mul hu.snd),
    Constant.fourier_scale, Constant.fourier_scale,
    show fourier (0 : Field) k = 0 by simp [fourier]]
  have law : VelocityLaw α f u := velocity_law hα hf
  rw [(law k).1, (law k).2]
  simp only [v, Complex.ofReal_neg, Complex.ofReal_intCast] at hz ⊢
  linear_combination (symbol α k : ℂ) * hz

/-- In particular, every smooth one-dimensional periodic datum is a
stationary smooth solution, for every positive closed interval. -/
theorem stationary (hα : α ≤ 2) (p : Mode) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hp : Function.Periodic g (2 * π)) {S : ℝ} (hS : 0 < S) :
    Solves α (liftProfile p g) S (fun _ => liftProfile p g)
      (fun _ => velocity α (liftProfile p g)) where
  positive := hS
  initial := rfl
  smooth := ((liftProfile_regular p hg hp).1.comp contDiff_snd).contDiffOn
  velocitySmooth := ((velocity_smooth hα (liftProfile_regular p hg hp)).comp
    contDiff_snd).contDiffOn
  periodic := fun _ _ => (liftProfile_regular p hg hp).2
  velocityPeriodic := fun _ _ => velocity_periodic _ _
  law := fun _ _ => velocity_law hα (liftProfile_regular p hg hp)
  transport t _ x := by
    rw [liftProfile_deriv p hg, congrFun (tangent hα p hg hp) x, Pi.zero_apply, mul_zero, neg_zero]
    exact hasDerivWithinAt_const _ _ _

theorem lifetime_shear (hα : α ≤ 2) (p : Mode) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hp : Function.Periodic g (2 * π)) : lifetime α (liftProfile p g) = ⊤ :=
  Constant.lifetime_top fun _ hS => ⟨_, _, stationary hα p hg hp hS⟩

end Gsqg.Shear
