module

public import Gsqg.Plane.Statement
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Concentration of planar data in the inhomogeneous Sobolev norm

The amplitude and length of a concentrated profile are independent. First
the Fourier transform is rescaled with its two-dimensional Jacobian. A
second change of variables in the squared norm gives the single power of
length in the final estimate. Nonpositive orders only need an L² bound.
-/

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal FourierTransform RealInnerProductSpace

namespace Gsqg.Plane

variable {b q : Data} {A δ s C K : ℝ}

/-- Fourier scaling in cycles per unit length. -/
theorem fourier_cycles_rescale (hδ : 0 < δ)
    (hb : ∀ x : E, b x = A * q (δ⁻¹ • x)) (ζ : E) :
    (𝓕 (complexify b)) ζ = (A * δ ^ 2) • (𝓕 (complexify q)) (δ • ζ) := by
  have hcv := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y : E => Complex.exp (↑(-2 * Real.pi * ⟪y, δ • ζ⟫) * Complex.I) • complexify q y) hδ.le
  rw [finrank_euclideanSpace_fin] at hcv
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq',
    mul_smul, ← hcv, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  have hi : ⟪δ⁻¹ • x, δ • ζ⟫ = ⟪x, ζ⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
  change _ • (b x : ℂ) = A • (_ • (q (δ⁻¹ • x) : ℂ))
  rw [hi, hb x, Complex.ofReal_mul A, Complex.real_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Fourier scaling in the angular frequency convention of the statements. -/
theorem fourier_rescale (hδ : 0 < δ) (hb : ∀ x : E, b x = A * q (δ⁻¹ • x)) (ξ : E) :
    fourier b ξ = (A * δ ^ 2) • fourier q (δ • ξ) := by
  unfold fourier
  rw [fourier_cycles_rescale hδ hb, smul_comm δ]

/-- In particular a gap of fixed positive radius in the profile provides
a gap of radius inversely proportional to the physical length. -/
theorem Gap.rescale (hq : Gap K q) (hδ : 0 < δ) (hb : ∀ x : E, b x = A * q (δ⁻¹ • x)) :
    Gap (K / δ) b := by
  intro ξ hξ
  rw [fourier_rescale hδ hb, hq (δ • ξ) (by
    rw [norm_smul, Real.norm_of_nonneg hδ.le, mul_comm]
    exact (le_div_iff₀ hδ).mp hξ), smul_zero]

theorem Parity.rescale {sym : Bool} (hq : Parity sym q)
    (hb : ∀ x : E, b x = A * q (δ⁻¹ • x)) : Parity sym b := by
  intro he x
  rw [hb, hb, smul_neg, hq he]

private theorem rescale_weight (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (ζ : E) :
    δ ^ (max s 0) * (1 + (2 * Real.pi * ‖ζ‖) ^ 2) ^ (s / 2) ≤
      (1 + (2 * Real.pi * ‖δ • ζ‖) ^ 2) ^ (max s 0 / 2) := by
  have hbase : 1 ≤ 1 + (2 * Real.pi * ‖ζ‖) ^ 2 := by
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hd : δ ^ (max s 0) = (δ ^ 2) ^ (max s 0 / 2) := by
    rw [← Real.rpow_two δ, ← Real.rpow_mul hδ.le]
    congr 1
    ring
  calc
    _ ≤ δ ^ (max s 0) * (1 + (2 * Real.pi * ‖ζ‖) ^ 2) ^ (max s 0 / 2) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hbase (div_le_div_of_nonneg_right
          (le_max_left _ _) zero_le_two)) (Real.rpow_nonneg hδ.le _)
    _ = (δ ^ 2 * (1 + (2 * Real.pi * ‖ζ‖) ^ 2)) ^ (max s 0 / 2) := by
      rw [hd, Real.mul_rpow (sq_nonneg _) (zero_le_one.trans hbase)]
    _ ≤ _ := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      rw [norm_smul, Real.norm_of_nonneg hδ.le]
      nlinarith [pow_le_pow_left₀ hδ.le hδ₁ 2]

theorem weighted_rescale_le (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hb : ∀ x : E, b x = A * q (δ⁻¹ • x)) (ζ : E) :
    ‖weighted s b ζ‖ ≤ |A| * δ ^ (1 - max s 0) * δ * ‖weighted (max s 0) q (δ • ζ)‖ := by
  unfold weighted
  rw [fourier_cycles_rescale hδ hb, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg δ),
    Real.norm_of_nonneg (by positivity), Real.rpow_sub hδ, Real.rpow_one]
  have hw := rescale_weight (s := s) hδ hδ₁ ζ
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hδ (max s 0))).mp
  convert mul_le_mul_of_nonneg_right hw
    (show 0 ≤ |A| * δ ^ 2 * ‖(𝓕 (complexify q)) (δ • ζ)‖ by positivity) using 1
  · ring
  · field_simp

private theorem spectrum_norm_sq (F : Spectrum) {f : E → ℂ} (hF : (F : E → ℂ) =ᵐ[volume] f) :
    ‖F‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- A pointwise estimate after frequency dilation, including the precise
two-dimensional factor, gives an actual L² representative and norm bound. -/
private theorem spectrum_rescale_bound {v w : E → ℂ} {F : Spectrum}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hF : (F : E → ℂ) =ᵐ[volume] v) (hw : Continuous w)
    (hdom : ∀ ζ : E, ‖w ζ‖ ≤ C * δ * ‖v (δ • ζ)‖) :
    ∃ G : Spectrum, (G : E → ℂ) =ᵐ[volume] w ∧ ‖G‖ ≤ C * ‖F‖ := by
  have hv : Integrable (fun ζ => ‖v ζ‖ ^ 2) := by
    have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
    apply h.congr
    filter_upwards [hF] with ζ hζ
    rw [hζ]
  have hres := (hv.comp_smul hδ.ne').const_mul ((C * δ) ^ 2)
  have hle : ∀ ζ, ‖w ζ‖ ^ 2 ≤ (C * δ) ^ 2 * ‖v (δ • ζ)‖ ^ 2 := by
    intro ζ
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hdom ζ) 2
  have hw' : Integrable (fun ζ => ‖w ζ‖ ^ 2) := by
    apply hres.mono' (hw.norm.pow 2).aestronglyMeasurable
    filter_upwards with ζ
    change ‖‖w ζ‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle ζ
  have hmem := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mpr hw'
  refine ⟨hmem.toLp w, hmem.coeFn_toLp, ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [spectrum_norm_sq _ hmem.coeFn_toLp, mul_pow, spectrum_norm_sq F hF]
  refine (integral_mono hw' hres hle).trans_eq ?_
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
    (fun ζ : E => ‖v ζ‖ ^ 2) δ (hR := hδ.le), finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp

/-- In dimension two, concentration costs one power of length in L², and
each positive derivative consumes one such power. -/
theorem Small.rescale (hq : Small (max s 0) C q) (hA : A ≠ 0)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hb : ∀ x : E, b x = A * q (δ⁻¹ • x)) :
    Small s (|A| * δ ^ (1 - max s 0) * C) b := by
  obtain ⟨F, hF, hFC⟩ := hq
  have hpos : 0 < |A| * δ ^ (1 - max s 0) := by positivity
  have hw : Continuous (weighted s b) := by
    have hwgt : Continuous (fun x : E => (1 + (2 * Real.pi * ‖x‖) ^ 2) ^ (s / 2)) := by
      apply Continuous.rpow_const (by fun_prop)
      intro x
      left
      positivity
    exact hwgt.smul (𝓕 (complexify b)).continuous
  obtain ⟨G, hG, hbound⟩ := spectrum_rescale_bound hδ hpos.le hF hw
    (weighted_rescale_le hδ hδ₁ hb)
  exact ⟨G, hG, hbound.trans_lt (mul_lt_mul_of_pos_left hFC hpos)⟩

namespace Spatial

/-- Physical concentration as a continuous linear operation on Schwartz data.
Positivity of the length is part of the domain. -/
def concentrate (A : ℝ) (hδ : 0 < δ) : Data →L[ℝ] Data :=
  A • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 δ⁻¹ (inv_ne_zero hδ.ne')))

theorem concentrate_apply (A : ℝ) (hδ : 0 < δ) (q : Data) (x : E) :
    concentrate A hδ q x = A * q (δ⁻¹ • x) := rfl

theorem compact (hq : Compact q) (hδ : 0 < δ)
    (hb : ∀ x : E, b x = A * q (δ⁻¹ • x)) : Compact b := by
  unfold Compact at *
  rw [show (b : E → ℝ) = (fun x => A * q (δ⁻¹ • x)) from funext hb]
  exact (hq.comp_smul (inv_ne_zero hδ.ne')).comp_left (g := fun r : ℝ => A * r) (mul_zero _)

theorem monomial_smul (k : ℕ × ℕ) (c : ℝ) (x : E) :
    monomial k (c • x) = c ^ (k.1 + k.2) * monomial k x := by
  simp only [monomial, PiLp.smul_apply, smul_eq_mul, mul_pow, pow_add]
  ring

/-- Integrability and zero moments are preserved on the very same datum. -/
theorem moments {m : ℕ} (hq : Moments m q) (hδ : 0 < δ)
    (hb : ∀ x : E, b x = A * q (δ⁻¹ • x)) : Moments m b := by
  intro k hk
  obtain ⟨hi, he⟩ := hq k hk
  have hf : (fun x => monomial k x * b x) =
      (fun x => (A * δ ^ (k.1 + k.2)) * (monomial k (δ⁻¹ • x) * q (δ⁻¹ • x))) := by
    funext x
    have hp := monomial_smul k δ (δ⁻¹ • x)
    rw [smul_inv_smul₀ hδ.ne'] at hp
    rw [hb x, hp]
    ring
  rw [hf]
  refine ⟨(hi.comp_smul (inv_ne_zero hδ.ne')).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y : E => monomial k y * q y) hδ.le, he, smul_zero, mul_zero]

/-- The same spatial concentration and any positive amplitude preserve
the nonnegative compact peak, including infinite flatness. -/
theorem peak (hq : Peak q) (hA : 0 < A) (hδ : 0 < δ)
    (hb : ∀ x : E, b x = A * q (δ⁻¹ • x)) : Peak b := by
  have heven : Central b := by
    intro x
    rw [hb, hb, smul_neg, hq.even]
  have hpos : 0 < b 0 := by
    rw [hb, smul_zero]
    have hq0 : 0 < q 0 := by
      obtain ⟨x, hx⟩ := exists_ne (0 : E)
      exact (hq.nonneg x).trans_lt (hq.strict x hx)
    exact mul_pos hA hq0
  refine ⟨compact hq.compact hδ hb, heven, fun x => by rw [hb]; exact mul_nonneg hA.le (hq.nonneg _),
    fun h => hpos.ne' (by rw [h]; rfl), ?_, ?_⟩
  · intro x hx
    rw [hb, hb, smul_zero]
    exact mul_lt_mul_of_pos_left (hq.strict _ (smul_ne_zero (inv_ne_zero hδ.ne') hx)) hA
  · intro n hn
    let L : E →L[ℝ] E := δ⁻¹ • ContinuousLinearMap.id ℝ E
    have hd : ContDiff ℝ n ((q : E → ℝ) ∘ L) := (q.smooth n).comp L.contDiff
    have he : (b : E → ℝ) = A • ((q : E → ℝ) ∘ L) := funext hb
    rw [he, iteratedFDeriv_const_smul_apply hd.contDiffAt,
      L.iteratedFDeriv_comp_right (q.smooth n) _ le_rfl, map_zero, hq.flat n hn]
    ext v
    simp

/-- For a fixed acceleration N and any uniform profile bound, the same
length threshold applies to every profile. The gap radius of the profile
can also be fixed before the physical frequency K. -/
theorem concentration_eventually {α N ε c : ℝ} (hα : 0 < α) (hs : s < 1 + α)
    (hN : 0 < N) (hε : 0 < ε) (hc : 0 < c) (C K : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (q b : Data), (∀ x, b x = N * δ ^ α * q (δ⁻¹ • x)) →
        Small (max s 0) C q →
        Small s ε b ∧ (Gap c q → Gap K b) ∧
        (Compact q → Compact b) ∧ (∀ m, Moments m q → Moments m b) ∧
        (∀ sym, Parity sym q → Parity sym b) := by
  have hp : 0 < 1 + α - max s 0 := sub_pos.mpr (max_lt hs (by positivity))
  have hzero : Tendsto (fun δ : ℝ => N * δ ^ (1 + α - max s 0) * C) (𝓝 0) (𝓝 0) := by
    have hpow := (Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).tendsto
    simpa only [Real.zero_rpow hp.ne', mul_zero, zero_mul] using
      (hpow.const_mul N).mul_const C
  have hk : Tendsto (fun δ : ℝ => K * δ) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero, id_eq] using (tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul K
  filter_upwards [eventually_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds, (hzero.eventually_lt_const hε).filter_mono nhdsWithin_le_nhds,
    (hk.eventually_lt_const hc).filter_mono nhdsWithin_le_nhds] with δ hd hd₁ he hkδ
  have hδ : 0 < δ := hd
  have hA : 0 < N * δ ^ α := by positivity
  refine ⟨hδ, hd₁.le, ?_⟩
  intro q b hb hq
  refine ⟨?_, ?_, fun h => compact h hδ hb, fun m h => moments h hδ hb,
    fun sym h => h.rescale hb⟩
  · have hbound : |N * δ ^ α| * δ ^ (1 - max s 0) * C < ε := by
      rw [abs_of_pos hA, mul_assoc N, ← Real.rpow_add hδ,
        show α + (1 - max s 0) = 1 + α - max s 0 by ring]
      exact he
    obtain ⟨G, hG, hnorm⟩ := hq.rescale hA.ne' hδ hd₁.le hb
    exact ⟨G, hG, hnorm.trans hbound⟩
  · intro hg ξ hξ
    exact hg.rescale hδ hb ξ (hξ.trans ((le_div_iff₀ hδ).mpr hkδ.le))


section Equation

variable {α S τ : ℝ} {θ : ScalarPath} {u : VectorPath} {f : Data}

theorem rot_smul (a : ℝ) (x : E) : rot (a • x) = a • rot x := by
  ext i
  fin_cases i <;> simp [rot]

/-- The scalar factor δ^α leaves degree −1 on the kernel. The value at
zero satisfies the same identity. -/
theorem kernel_scale (hδ : 0 < δ) (α : ℝ) (x : E) :
    δ ^ α • kernel α (δ • x) = δ⁻¹ • kernel α x := by
  unfold kernel
  rw [norm_smul, Real.norm_of_nonneg hδ.le, Real.mul_rpow hδ.le (norm_nonneg _), rot_smul]
  simp only [smul_smul]
  have hp : δ ^ α * δ ^ (-2 - α) = (δ ^ 2)⁻¹ := by
    rw [← Real.rpow_add hδ, show α + (-2 - α) = -(2 : ℝ) by ring,
      Real.rpow_neg hδ.le, Real.rpow_two]
  congr 1
  calc
    _ = (δ ^ α * δ ^ (-2 - α)) *
        (-α * rieszConstant α * ‖x‖ ^ (-2 - α)) * δ := by ring
    _ = _ := by rw [hp]; field_simp

/-- Spatial scaling of the scalar that leaves the time variable unchanged. -/
def scalar (α : ℝ) (hδ : 0 < δ) : Data →L[ℝ] Data := concentrate (δ ^ α) hδ

theorem scalar_apply (α : ℝ) (hδ : 0 < δ) (f : Data) (x : E) :
    scalar α hδ f x = δ ^ α * f (δ⁻¹ • x) := rfl

def vector (δ : ℝ) (v : E → E) (x : E) : E := δ • v (δ⁻¹ • x)

theorem scalar_inverse (hδ : 0 < δ) (α : ℝ) (f : Data) :
    scalar α (inv_pos.mpr hδ) (scalar α hδ f) = f := by
  ext x
  rw [scalar_apply, scalar_apply, inv_inv, inv_smul_smul₀ hδ.ne', Real.inv_rpow hδ.le,
    ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hδ _).ne', one_mul]

theorem scalar_inverse' (hδ : 0 < δ) (α : ℝ) (f : Data) :
    scalar α hδ (scalar α (inv_pos.mpr hδ) f) = f := by
  ext x
  rw [scalar_apply, scalar_apply, inv_inv, smul_inv_smul₀ hδ.ne', Real.inv_rpow hδ.le,
    ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hδ _).ne', one_mul]

theorem vector_inverse (hδ : 0 < δ) (v : E → E) :
    vector δ⁻¹ (vector δ v) = v := by
  funext x
  simp only [vector, inv_inv, inv_smul_smul₀ hδ.ne']

theorem vector_inverse' (hδ : 0 < δ) (v : E → E) :
    vector δ (vector δ⁻¹ v) = v := by
  funext x
  simp only [vector, inv_inv, smul_inv_smul₀ hδ.ne']

/-- Actual convolution scaling. Absolute convergence is transported
before evaluating the integral. -/
theorem law (hδ : 0 < δ) {v : E → E} (hv : Law α f v) :
    Law α (scalar α hδ f) (vector δ v) := by
  intro x
  obtain ⟨hi, he⟩ := hv (δ⁻¹ • x)
  have hg : (fun y : E => scalar α hδ f y • kernel α (x-y)) =
      (fun y => δ⁻¹ • (f (δ⁻¹ • y) • kernel α (δ⁻¹ • x - δ⁻¹ • y))) := by
    funext y
    have hk := kernel_scale hδ α (δ⁻¹ • (x-y))
    rw [smul_inv_smul₀ hδ.ne', smul_sub] at hk
    rw [scalar_apply, mul_comm, mul_smul, hk, smul_comm]
  rw [hg]
  refine ⟨(hi.comp_smul (inv_ne_zero hδ.ne')).smul δ⁻¹, ?_⟩
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y : E => f y • kernel α (δ⁻¹ • x - y)) hδ.le,
    finrank_euclideanSpace_fin, ← he, smul_smul, show δ⁻¹ * δ ^ 2 = δ by field_simp]
  rfl

theorem derivative (hδ : 0 < δ) (α : ℝ) (f : Data) (v : E → E) (x : E) :
    fderiv ℝ (scalar α hδ f : E → ℝ) x (vector δ v x) =
      δ ^ α * fderiv ℝ (f : E → ℝ) (δ⁻¹ • x) (v (δ⁻¹ • x)) := by
  have hd : DifferentiableAt ℝ (fun y : E => f (δ⁻¹ • y)) x :=
    (f.differentiable _).comp x (differentiableAt_id.const_smul δ⁻¹)
  change fderiv ℝ (δ ^ α • (fun y : E => f (δ⁻¹ • y))) x (δ • v (δ⁻¹ • x)) = _
  rw [fderiv_const_smul hd, fderiv_comp_smul, smul_apply, smul_apply, map_smul,
    inv_smul_smul₀ hδ.ne']
  rfl

/-- The space dilation also respects the transport equation on the
closed interval, including both one-sided endpoint derivatives. -/
theorem solves (hδ : 0 < δ) (h : Solves α f S θ u) :
    Solves α (scalar α hδ f) S (fun t => scalar α hδ (θ t)) (fun t => vector δ (u t)) := by
  let g : ℝ × E → ℝ × E := fun p => (p.1, δ⁻¹ • p.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk (contDiff_snd.const_smul δ⁻¹)
  have hm : MapsTo g (Icc 0 S ×ˢ univ) (Icc 0 S ×ˢ univ) := fun _ hp => ⟨hp.1, mem_univ _⟩
  refine ⟨h.positive, by rw [h.initial], (scalar α hδ).continuous.comp_continuousOn h.decay,
    (h.smooth.comp hg.contDiffOn hm).const_smul (δ ^ α),
    (h.velocitySmooth.comp hg.contDiffOn hm).const_smul δ,
    fun t ht => law hδ (h.law t ht), ?_⟩
  intro t ht x
  have hd := (h.transport t ht (δ⁻¹ • x)).const_mul (δ ^ α)
  rw [derivative hδ]
  simpa only [scalar_apply, mul_neg] using hd


theorem solves_inverse (hδ : 0 < δ) (h : Solves α (scalar α hδ f) S θ u) :
    Solves α f S (fun t => scalar α (inv_pos.mpr hδ) (θ t))
      (fun t => vector δ⁻¹ (u t)) := by
  simpa only [scalar_inverse hδ] using solves (inv_pos.mpr hδ) h

theorem solves_iff (hδ : 0 < δ) :
    Solves α (scalar α hδ f) S (fun t => scalar α hδ (θ t)) (fun t => vector δ (u t)) ↔
      Solves α f S θ u := by
  refine ⟨fun h => ?_, solves hδ⟩
  simpa only [scalar_inverse hδ, vector_inverse hδ] using solves_inverse hδ h

/-- The same set of admissible closed lengths, even when there is no
finite upper bound on the lifespan. -/
theorem existsThrough_iff (hδ : 0 < δ) :
    ExistsThrough α (scalar α hδ f) S ↔ ExistsThrough α f S := by
  constructor
  · rintro ⟨ψ, v, h⟩
    exact ⟨_, _, solves_inverse hδ h⟩
  · rintro ⟨ψ, v, h⟩
    exact ⟨_, _, solves hδ h⟩

theorem lifetime_scale (hδ : 0 < δ) (α : ℝ) (f : Data) :
    lifetime α (scalar α hδ f) = lifetime α f := by
  simp only [lifetime, existsThrough_iff hδ]

/-- Maximality and uniqueness pass to the rescaled path by applying the
inverse spatial change to every competing solution. -/
theorem maximal (hδ : 0 < δ) (h : Maximal α f θ u) :
    Maximal α (scalar α hδ f) (fun t => scalar α hδ (θ t)) (fun t => vector δ (u t)) := by
  constructor
  · rw [lifetime_scale]
    exact h.positive
  · intro S hS hlt
    rw [lifetime_scale] at hlt
    exact solves hδ (h.solves S hS hlt)
  · intro S hex
    rw [lifetime_scale]
    exact h.extendible _ ((existsThrough_iff hδ).mp hex)
  · intro S ψ v hψ
    obtain ⟨hθ, hu⟩ := h.unique _ _ _ (solves_inverse hδ hψ)
    constructor
    · intro t ht
      simpa only [scalar_inverse' hδ] using congrArg (scalar α hδ) (hθ ht)
    · intro t ht
      simpa only [vector_inverse' hδ] using congrArg (vector δ) (hu ht)

theorem maximal_iff (hδ : 0 < δ) :
    Maximal α (scalar α hδ f) (fun t => scalar α hδ (θ t)) (fun t => vector δ (u t)) ↔
      Maximal α f θ u := by
  refine ⟨fun h => ?_, maximal hδ⟩
  simpa only [scalar_inverse hδ, vector_inverse hδ] using maximal (inv_pos.mpr hδ) h

theorem short_iff (hδ : 0 < δ) : Short α τ (scalar α hδ f) ↔ Short α τ f := by
  unfold Short
  rw [lifetime_scale]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨ψ, v, h⟩
    have hm := maximal (inv_pos.mpr hδ) h
    rw [scalar_inverse hδ] at hm
    exact ⟨_, _, hm⟩
  · rintro ⟨ψ, v, h⟩
    exact ⟨_, _, maximal hδ h⟩

end Equation
end Spatial
end Gsqg.Plane
