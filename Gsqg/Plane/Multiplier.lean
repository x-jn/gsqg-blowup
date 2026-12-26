module

public import Gsqg.Plane.Multiplier.Potential
public import Gsqg.Plane.Multiplier.Gradient
public import Gsqg.Plane.Sobolev
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Equivalence of the physical and continuous-frequency planar velocity laws

With the unnormalised angular forward transform of `Plane.fourier`, the
velocity is the absolutely convergent inverse transform of
`i (J ξ) |ξ|^(α-2) f̂(ξ)`. The identity holds componentwise at every point.
In particular, the normalization fixes the additive constant of the field.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric LineDeriv
open scoped Real FourierTransform RealInnerProductSpace

namespace Gsqg.Plane

variable {α : ℝ}

namespace Multiplier

/-- Classical identification of the potential kernel and the velocity
kernel away from the origin. -/
theorem kernel_eq_rot_gradient (α : ℝ) {z : E} (hz : z ≠ 0) :
    kernel α z = rot (gradient (potentialKernel α) z) := by
  let c := -α * rieszConstant α * ‖z‖ ^ (-2 - α)
  have hi : InnerProductSpace.toDual ℝ E (c • z) = c • innerSL ℝ z := by
    ext d
    rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    rfl
  have hd : HasGradientAt (potentialKernel α) (c • z) z := by
    rw [hasGradientAt_iff_hasFDerivAt, hi]
    exact potentialKernel_derivative α hz
  rw [hd.gradient, rot_smul]
  rfl

theorem complexify_apply (f : Data) (x : E) : complexify f x = (f x : ℂ) := rfl

theorem derivative_complexify (f : Data) (d x : E) :
    (∂_{d} (complexify f)) x = (fderiv ℝ f x d : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd : HasFDerivAt (complexify f)
      (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (f.differentiable x).hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]

theorem angular_derivative (f : SchwartzMap E ℂ) (d ξ : E) :
    angular (∂_{d} f) ξ = Complex.I * (⟪ξ,d⟫ : ℂ) * angular f ξ := by
  have hg : (inner ℝ · d).HasTemperateGrowth := ((innerSL ℝ).flip d).hasTemperateGrowth
  rw [angular, SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg, real_inner_smul_left, smul_eq_mul,
    Complex.real_smul, angular]
  push_cast
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- The coordinate direction pulled back by the quarter turn. -/
def transverse (j : Fin 2) : E := -rot (EuclideanSpace.single j 1)

theorem rot_transverse (j : Fin 2) : rot (transverse j) = EuclideanSpace.single j 1 := by
  ext i
  fin_cases i <;> simp [transverse, rot]

theorem transverse_component (j : Fin 2) (ξ : E) : ⟪ξ,transverse j⟫ = rot ξ j := by
  rw [real_inner_comm (transverse j), ← rot_inner_rot, rot_transverse,
    EuclideanSpace.inner_single_left, map_one, one_mul]

end Multiplier

open Multiplier

/-- The scalar Fourier transform in angular coordinates, with no
normalizing factor in the forward direction. -/
theorem fourier_angular_integral (f : Data) (ξ : E) :
    Integrable (fun z => Complex.exp (-(⟪z,ξ⟫ : ℂ) * Complex.I) * f z) ∧
    fourier f ξ = ∫ z, Complex.exp (-(⟪z,ξ⟫ : ℂ) * Complex.I) * f z :=
  angular_integral (complexify f) ξ

theorem fourier_angular_inverse (f : Data) (x : E) :
    Integrable (fun ξ => phase x ξ * fourier f ξ) ∧
    (f x : ℂ) = ((2 * π) ^ 2 : ℝ)⁻¹ • ∫ ξ, phase x ξ * fourier f ξ :=
  angular_inverse (complexify f) x

/-- The prescribed cycle-coordinate representative has exactly the stated
Sobolev norm in angular coordinates, for every real order. -/
theorem Represents.angular_norm_sq {s : ℝ} {f : Data} {F : Spectrum} (h : Represents s f F) :
    Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖fourier f ξ‖ ^ 2) ∧
    ‖F‖ ^ 2 = ((2 * π) ^ 2 : ℝ)⁻¹ * ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖fourier f ξ‖ ^ 2 := by
  let W (ξ : E) := (1 + ‖ξ‖ ^ 2) ^ s * ‖fourier f ξ‖ ^ 2
  have he : (fun ζ => ‖F ζ‖ ^ 2) =ᵐ[volume] fun ζ => W ((2 * π) • ζ) := by
    filter_upwards [h] with ζ hζ
    rw [hζ, weighted, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat, show s / 2 * 2 = s by ring]
    unfold W
    rw [fourier, inv_smul_smul₀ Real.two_pi_pos.ne', norm_smul,
      Real.norm_of_nonneg Real.two_pi_pos.le]
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  refine ⟨(integrable_comp_smul_iff volume W Real.two_pi_pos.ne').mp (hi.congr he), ?_⟩
  have hF : ‖F‖ ^ 2 = ∫ ζ, ‖F ζ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
  have hj := Measure.integral_comp_smul_of_nonneg volume W (2 * π) (hR := Real.two_pi_pos.le)
  rw [finrank_euclideanSpace_fin] at hj
  exact hF.trans ((integral_congr_ae he).trans hj)

theorem small_iff_angular (s ε : ℝ) (f : Data) :
    Small s ε f ↔ Real.sqrt
      (((2 * π) ^ 2 : ℝ)⁻¹ * ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖fourier f ξ‖ ^ 2) < ε := by
  rw [small_iff, ← (hsMap_represents s f).angular_norm_sq.2, Real.sqrt_sq (norm_nonneg _)]

/-- The unrotated inverse power, including its low-frequency integrability. -/
theorem potential_angular_inverse (ha : 0 < α) (hu : α < 1) (f : Data) (x : E) :
    Integrable (fun z => potentialKernel α z * f (x - z)) ∧
    Integrable (fun ξ => ‖ξ‖ ^ (α - 2) • (phase x ξ * fourier f ξ)) ∧
    (↑(∫ z, potentialKernel α z * f (x - z)) : ℂ) =
      ((2 * π) ^ 2 : ℝ)⁻¹ • ∫ ξ, ‖ξ‖ ^ (α - 2) • (phase x ξ * fourier f ξ) := by
  obtain ⟨hi, hj, he⟩ := potential_inverse ha hu (complexify f) x
  have hc (z : E) : potentialKernel α z • complexify f (x - z) =
      (↑(potentialKernel α z * f (x - z)) : ℂ) := by
    rw [Complex.real_smul, complexify_apply, Complex.ofReal_mul]
  simp only [hc] at hi he
  rw [integral_complex_ofReal] at he
  exact ⟨hi.re, hj, he⟩

/-- The Riesz potential with convolution taken against Lebesgue measure. -/
def rieszPotential (α : ℝ) (f : Data) (x : E) : ℝ :=
  ∫ z, potentialKernel α z * f (x - z)

private theorem derivative_majorant (f : Data) (x : E) :
    ∃ A : ℝ, ∀ z : E, ∀ y ∈ ball x 1,
      ‖fderiv ℝ f (y - z)‖ ≤ A * (1 + ‖z‖) ^ (-(3 : ℝ)) := by
  let C := 2 ^ (3 : ℕ) * (Finset.Iic (3, 1)).sup (schwartzSeminormFamily ℝ E ℝ) f
  refine ⟨(2 + ‖x‖) ^ 3 * C, fun z y hy => ?_⟩
  have h : (1 + ‖y - z‖) ^ 3 * ‖fderiv ℝ f (y - z)‖ ≤ C := by
    have h' := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (3, 1))
      (le_refl 3) (le_refl 1) f (y - z)
    rw [norm_iteratedFDeriv_one] at h'
    exact h'
  have hy' : ‖y - x‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hy
  have hz : 1 + ‖z‖ ≤ (2 + ‖x‖) * (1 + ‖y - z‖) := by
    have hzy := norm_sub_norm_le z y
    rw [norm_sub_rev] at hzy
    nlinarith [norm_sub_norm_le y x, norm_nonneg (y - z),
      mul_nonneg (norm_nonneg x) (norm_nonneg (y - z))]
  rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ↑(3 : ℕ) by norm_num,
    Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz 3)
    (norm_nonneg (fderiv ℝ f (y - z)))).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private theorem rot_neg_rot (v : E) : rot (-rot v) = v := by
  ext i
  fin_cases i <;> simp [rot]

/-- Ordinary spatial differentiability of the potential, including for
Schwartz data with nonzero mean. Differentiate the smooth datum first. -/
theorem rieszPotential_hasGradientAt (ha : 0 < α) (hu : α < 1) (f : Data) (x : E) :
    HasGradientAt (rieszPotential α f) (-rot (velocity α f x)) x := by
  let g (z : E) := (1 + ‖z‖) ^ (-(3 : ℝ))
  have hg : Integrable g := integrable_one_add_norm (by norm_num [E])
  have hg₀ (z : E) : 0 ≤ g z := Real.rpow_nonneg (by positivity) _
  have hg₁ (z : E) : ‖g z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hg₀ z)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by norm_num)
  obtain ⟨A, hA⟩ := derivative_majorant f x
  have hw := (radial_weight_integrable ha (by linarith) hg hg₁).const_mul (rieszConstant α * A)
  let F (y z : E) := potentialKernel α z * f (y - z)
  let D (y z : E) := potentialKernel α z • fderiv ℝ f (y - z)
  have hm : AEStronglyMeasurable (D x) volume := by
    have hc : Continuous (fderiv ℝ f) := (SchwartzMap.fderivCLM ℝ E ℝ f).continuous
    have hk : Measurable (potentialKernel α) := by unfold potentialKernel; fun_prop
    exact (hk.smul (hc.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hb (z y : E) (hy : y ∈ ball x 1) :
      ‖D y z‖ ≤ rieszConstant α * A * (‖z‖ ^ (-α) * ‖g z‖) := by
    have hc := rieszConstant_pos ha hu
    unfold D potentialKernel
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hg₀ z)]
    refine (mul_le_mul_of_nonneg_left (hA z y hy) (by positivity)).trans_eq ?_
    unfold g
    ring
  have hi : Integrable (D x) := hw.mono' hm
    (Eventually.of_forall fun z => hb z x (mem_ball_self zero_lt_one))
  have hd : HasFDerivAt (rieszPotential α f) (∫ z, D x z) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := D)
      (ball_mem_nhds x zero_lt_one) ?_ (potential_angular_inverse ha hu f x).1 hm
      (Eventually.of_forall hb) hw ?_
    · exact Eventually.of_forall fun y =>
        (potential_angular_inverse ha hu f y).1.aestronglyMeasurable
    · filter_upwards with z
      intro y _
      exact ((f.differentiable (y - z)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const z)).const_mul (potentialKernel α z)
  have he : (∫ z, D x z) = InnerProductSpace.toDual ℝ E (-rot (velocity α f x)) := by
    ext d
    rw [ContinuousLinearMap.integral_apply hi, InnerProductSpace.toDual_apply_apply,
      ← rot_inner_rot, rot_neg_rot, real_inner_comm (rot d), velocity_direction ha hu]
    rfl
  rw [hasGradientAt_iff_hasFDerivAt, ← he]
  exact hd

theorem velocity_eq_rot_gradient (ha : 0 < α) (hu : α < 1) (f : Data) (x : E) :
    velocity α f x = rot (gradient (rieszPotential α f) x) := by
  rw [(rieszPotential_hasGradientAt ha hu f x).gradient, rot_neg_rot]

theorem velocitySymbol_zero (α : ℝ) (j : Fin 2) : velocitySymbol α j 0 = 0 := by
  simp [velocitySymbol, show rot 0 = 0 from rotLI.map_zero]

theorem norm_velocitySymbol_le (α : ℝ) (j : Fin 2) (ξ : E) :
    ‖velocitySymbol α j ξ‖ ≤ ‖ξ‖ ^ (α - 1) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [velocitySymbol_zero, norm_zero]
    exact Real.rpow_nonneg (norm_nonneg _) _
  have hπ : ‖rot ξ j‖ ≤ ‖ξ‖ := (PiLp.norm_apply_le (rot ξ) j).trans_eq (norm_rot ξ)
  have hp := Real.rpow_nonneg (norm_nonneg ξ) (α - 2)
  rw [velocitySymbol, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_right hπ hp).trans_eq ?_
  rw [mul_comm, ← Real.rpow_add_one (norm_ne_zero_iff.mpr hξ)]
  ring_nf

theorem velocitySymbol_locallyIntegrable (ha : 0 < α) (j : Fin 2) :
    LocallyIntegrable (velocitySymbol α j) volume := by
  have hm : Measurable (velocitySymbol α j) := by
    have hr := continuous_rot
    unfold velocitySymbol
    fun_prop
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1 - α)
    (by simp [E]) (by simp [E]; linarith) ?_ hm.aestronglyMeasurable
  exact Eventually.of_forall fun ξ => by
    rw [one_mul, show -(1 - α) = α - 1 by ring]
    exact norm_velocitySymbol_le α j ξ

theorem potentialPower_locallyIntegrable (ha : 0 < α) :
    LocallyIntegrable (fun ξ : E => ‖ξ‖ ^ (α - 2)) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 2 - α)
    (by simp [E]) (by simp [E]; linarith) ?_ (measurable_id.norm.pow_const _).aestronglyMeasurable
  exact Eventually.of_forall fun ξ => by
    rw [one_mul, show -(2 - α) = α - 2 by ring,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _)]

theorem velocity_fourierLaw (ha : 0 < α) (hu : α < 1) (f : Data) :
    FourierLaw α f (velocity α f) := by
  intro x j
  let g := ∂_{transverse j} (complexify f)
  have hspec : (fun ξ => ‖ξ‖ ^ (α - 2) • (phase x ξ * angular g ξ)) =
      fun ξ => phase x ξ * velocitySpectrum α f j ξ := by
    funext ξ
    unfold g
    rw [angular_derivative, transverse_component, angular_complexify,
      Complex.real_smul, velocitySpectrum, velocitySymbol]
    ring
  have hsource : (fun z => potentialKernel α z • g (x - z)) =
      fun z => (↑(potentialKernel α z * fderiv ℝ f (x - z) (transverse j)) : ℂ) := by
    funext z
    unfold g
    rw [derivative_complexify, Complex.real_smul, Complex.ofReal_mul]
  have hphys := velocity_direction ha hu f x (transverse j)
  rw [rot_transverse, EuclideanSpace.inner_single_left, map_one, one_mul] at hphys
  obtain ⟨_,hi,he⟩ := potential_inverse ha hu g x
  rw [hspec] at hi
  rw [hspec, hsource, integral_complex_ofReal, ← hphys] at he
  exact ⟨hi, he⟩

theorem FourierLaw.spectrum_integrable {f : Data} {u : E → E}
    (h : FourierLaw α f u) (j : Fin 2) : Integrable (velocitySpectrum α f j) := by
  have hi := (h 0 j).1
  simpa only [phase_inner, inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_mul] using hi

theorem velocitySpectrum_integrable (ha : 0 < α) (hu : α < 1) (f : Data) (j : Fin 2) :
    Integrable (velocitySpectrum α f j) :=
  (velocity_fourierLaw ha hu f).spectrum_integrable j

/-- The Fourier transform in the sense of tempered distributions, using the
bilinear pairing against every complex Schwartz test function. Both pairings
are absolutely convergent even when the velocity itself need not be in L¹. -/
theorem FourierLaw.distribution {f : Data} {u : E → E}
    (h : FourierLaw α f u) (j : Fin 2) (φ : SchwartzMap E ℂ) :
    Integrable (fun x => (u x j : ℂ) * angular φ x) ∧
    Integrable (fun ξ => velocitySpectrum α f j ξ * φ ξ) ∧
    (∫ x, (u x j : ℂ) * angular φ x) = ∫ ξ, velocitySpectrum α f j ξ * φ ξ := by
  let g := velocitySpectrum α f j
  let K := ((2 * π) ^ 2 : ℝ)⁻¹
  let F (x ξ : E) := phase x ξ * (angular φ x * g ξ)
  have hi : Integrable (angular φ) := by
    simpa only [phase_inner, inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_mul] using (angular_inverse φ 0).1
  have hprod : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hd := hi.mul_prod (h.spectrum_integrable j)
    have hp : Continuous (fun p : E × E => phase p.1 p.2) := by simp_rw [phase_inner]; fun_prop
    refine hd.norm.mono' (hp.aestronglyMeasurable.mul hd.aestronglyMeasurable) ?_
    filter_upwards with p
    change ‖phase p.1 p.2 * (angular φ p.1 * g p.2)‖ ≤ ‖angular φ p.1 * g p.2‖
    rw [norm_mul, norm_phase, one_mul]
  have hl : (fun x => (u x j : ℂ) * angular φ x) = fun x => K • ∫ ξ, F x ξ := by
    funext x
    rw [(h x j).2, smul_mul_assoc, ← integral_mul_const]
    apply congrArg (fun z : ℂ => K • z)
    apply integral_congr_ae
    filter_upwards with ξ
    unfold F g
    ring
  have hr : (fun ξ => velocitySpectrum α f j ξ * φ ξ) = fun ξ => K • ∫ x, F x ξ := by
    funext ξ
    rw [(angular_inverse φ ξ).2, mul_smul_comm, ← integral_const_mul]
    apply congrArg (fun z : ℂ => K • z)
    apply integral_congr_ae
    filter_upwards with x
    unfold F g
    simp_rw [phase_inner]
    rw [real_inner_comm ξ x]
    ring
  rw [hl, hr]
  refine ⟨hprod.integral_prod_left.smul K, hprod.integral_prod_right.smul K, ?_⟩
  rw [integral_smul, integral_smul, integral_integral_swap hprod]

theorem Law.fourierLaw {f : Data} {u : E → E} (ha : 0 < α) (hu : α < 1)
    (h : Law α f u) : FourierLaw α f u :=
  h.eq_velocity.symm ▸ velocity_fourierLaw ha hu f

theorem law_iff_fourierLaw (ha : 0 < α) (hu : α < 1) (f : Data) (u : E → E) :
    Law α f u ↔ FourierLaw α f u := by
  refine ⟨Law.fourierLaw ha hu, fun h => ?_⟩
  rw [law_iff ha hu f u]
  funext x
  ext j
  exact Complex.ofReal_injective ((h x j).2.trans (velocity_fourierLaw ha hu f x j).2.symm)

theorem Solves.fourierLaw {f : Data} {S : ℝ} {θ : ScalarPath} {u : VectorPath}
    (ha : 0 < α) (hu : α < 1) (h : Solves α f S θ u) (t : ℝ) (ht : t ∈ Icc 0 S) :
    FourierLaw α (θ t) (u t) :=
  (h.law t ht).fourierLaw ha hu

end Gsqg.Plane
