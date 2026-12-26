module

public import Gsqg.Plane.Statement
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Real Fourier cutoffs on the plane

The multiplier acts on Schwartz functions, in cycles per unit length.
The radius in `Gap` is measured in angular frequency. We prove the
conjugation identity needed to restrict the inverse transform to real
data. All the operators below are real continuous linear maps.
-/

@[expose] public section

noncomputable section

open MeasureTheory ComplexConjugate
open scoped FourierTransform RealInnerProductSpace

namespace Gsqg.Plane.Frequency

/-- Hermitian symmetry of the Fourier transform of a real Schwartz datum. -/
theorem hermitian (f : Data) (ζ : E) :
    (𝓕 (complexify f)) (-ζ) = conj ((𝓕 (complexify f)) ζ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [complexify, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    inner_neg_right, smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul, map_neg, neg_neg]

/-- The inverse transform of a Hermitian spectrum takes only real values. -/
theorem real_inverse (F : SchwartzMap E ℂ) (hF : ∀ ζ : E, F (-ζ) = conj (F ζ)) (x : E) :
    ((𝓕⁻ F) x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_conj]
  let a : E → ℂ := fun ζ =>
    Complex.exp ((↑(2 * Real.pi * ⟪ζ, x⟫) * Complex.I)) • F ζ
  refine Eq.trans ?_ (integral_neg_eq_self a volume)
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  simp only [a, hF, inner_neg_left, smul_eq_mul, map_mul, ← Complex.exp_conj,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]

/-- Reflection is a linear isometry, so evenness is preserved by Fourier transformation. -/
theorem reflected_transform (F : SchwartzMap E ℂ) (hF : ∀ ζ : E, F (-ζ) = F ζ) (x : E) :
    (𝓕 F) (-x) = (𝓕 F) x := by
  rw [SchwartzMap.fourier_coe]
  have h : (F : E → ℂ) ∘ LinearIsometryEquiv.neg ℝ = (F : E → ℂ) := funext hF
  exact (Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) F x).symm.trans
    (congrArg (fun u : E → ℂ => (𝓕 u) x) h)

theorem reflected_inverse (F : SchwartzMap E ℂ) (hF : ∀ ζ : E, F (-ζ) = F ζ) (x : E) :
    (𝓕⁻ F) (-x) = (𝓕⁻ F) x := by
  rw [SchwartzMap.fourierInv_coe]
  have h : (F : E → ℂ) ∘ LinearIsometryEquiv.neg ℝ = (F : E → ℂ) := funext hF
  exact (Real.fourierInv_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) F x).symm.trans
    (congrArg (fun u : E → ℂ => (𝓕⁻ u) x) h)

/-- Filtering on the frequency side. -/
def multiplier (m : E → ℝ) : Data →L[ℝ] SchwartzMap E ℂ :=
  SchwartzMap.smulLeftCLM ℂ m ∘L
    FourierTransform.fourierCLM ℝ (SchwartzMap E ℂ) ∘L
      SchwartzMap.postcompCLM Complex.ofRealCLM

/-- The real part of the inverse transform. The real part has no effect
when the symbol is even, as proved below. -/
def filter (m : E → ℝ) : Data →L[ℝ] Data :=
  SchwartzMap.postcompCLM Complex.reCLM ∘L
    FourierTransform.fourierInvCLM ℝ (SchwartzMap E ℂ) ∘L multiplier m

variable {m : E → ℝ}

theorem multiplier_apply (hm : Function.HasTemperateGrowth m) (f : Data) (ζ : E) :
    multiplier m f ζ = m ζ • (𝓕 (complexify f)) ζ :=
  SchwartzMap.smulLeftCLM_apply_apply hm _ ζ

theorem filter_inverse (hm : Function.HasTemperateGrowth m) (he : ∀ ζ, m (-ζ) = m ζ)
    (f : Data) : complexify (filter m f) = 𝓕⁻ (multiplier m f) := by
  have h : ∀ ζ : E, multiplier m f (-ζ) = conj (multiplier m f ζ) := by
    intro ζ
    rw [multiplier_apply hm, multiplier_apply hm, he, hermitian]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  refine SchwartzMap.ext fun x => ?_
  change (((𝓕⁻ (multiplier m f)) x).re : ℂ) = _
  exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans
    (real_inverse _ h x).symm)

theorem filter_transform (hm : Function.HasTemperateGrowth m) (he : ∀ ζ, m (-ζ) = m ζ)
    (f : Data) (ζ : E) : (𝓕 (complexify (filter m f))) ζ = m ζ • (𝓕 (complexify f)) ζ := by
  rw [filter_inverse hm he, FourierTransform.fourier_fourierInv_eq, multiplier_apply hm]

theorem filter_central (hm : Function.HasTemperateGrowth m) (he : ∀ ζ, m (-ζ) = m ζ)
    {f : Data} (hf : Central f) : Central (filter m f) := by
  have hreal : ∀ x, complexify f (-x) = complexify f x := by
    intro x
    simp only [complexify, SchwartzMap.postcompCLM_apply, hf x]
  have h : ∀ ζ : E, multiplier m f (-ζ) = multiplier m f ζ := by
    intro ζ
    rw [multiplier_apply hm, multiplier_apply hm, he, reflected_transform _ hreal]
  intro x
  exact congrArg Complex.re (reflected_inverse _ h x)

/-- The same weight is applied before and after the filter. -/
theorem weighted_filter (hm : Function.HasTemperateGrowth m) (he : ∀ ζ, m (-ζ) = m ζ)
    (s : ℝ) (f : Data) (ζ : E) :
    weighted s (filter m f) ζ = m ζ • weighted s f ζ := by
  unfold weighted
  rw [filter_transform hm he, smul_comm]

/-- A symbol bounded by one is contractive for every inhomogeneous Sobolev norm. -/
theorem represents_filter (hm : Function.HasTemperateGrowth m) (he : ∀ ζ, m (-ζ) = m ζ)
    (hb : ∀ ζ, ‖m ζ‖ ≤ 1) {s : ℝ} {f : Data} {F : Spectrum} (hf : Represents s f F) :
    ∃ G : Spectrum, Represents s (filter m f) G ∧ ‖G‖ ≤ ‖F‖ := by
  have hM : AEStronglyMeasurable (m • (F : E → ℂ)) volume :=
    hm.1.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
  have hle : ∀ ζ, ‖(m • (F : E → ℂ)) ζ‖ ≤ ‖F ζ‖ := by
    intro ζ
    change ‖m ζ • F ζ‖ ≤ ‖F ζ‖
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _)
  have hL := (Lp.memLp F).mono hM (Filter.Eventually.of_forall hle)
  refine ⟨hL.toLp _, ?_, Lp.norm_le_norm_of_ae_le ?_⟩
  · unfold Represents at *
    filter_upwards [hL.coeFn_toLp, hf] with ζ hζ hF
    rw [hζ, weighted_filter hm he, ← hF]
    rfl
  · filter_upwards [hL.coeFn_toLp] with ζ hζ
    rw [hζ]
    exact hle ζ

theorem small_filter (hm : Function.HasTemperateGrowth m) (he : ∀ ζ, m (-ζ) = m ζ)
    (hb : ∀ ζ, ‖m ζ‖ ≤ 1) {s ε : ℝ} {f : Data} (hf : Small s ε f) :
    Small s ε (filter m f) := by
  obtain ⟨F, hF, hε⟩ := hf
  obtain ⟨G, hG, hle⟩ := represents_filter hm he hb hF
  exact ⟨G, hG, hle.trans_lt hε⟩

variable {K : ℝ}

/-- The cutoff is one for angular frequencies of length at most K and
vanishes for angular frequencies of length at least 2K. -/
def cutoff (hK : 0 < K) : ContDiffBump (0 : E) where
  rIn := (2 * Real.pi)⁻¹ * K
  rOut := (2 * Real.pi)⁻¹ * (2 * K)
  rIn_pos := by positivity
  rIn_lt_rOut := mul_lt_mul_of_pos_left (by linarith) (by positivity)

theorem cutoff_one (hK : 0 < K) {ξ : E} (hξ : ‖ξ‖ ≤ K) :
    cutoff hK ((2 * Real.pi)⁻¹ • ξ) = 1 := by
  apply (cutoff hK).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hξ (by positivity)

theorem cutoff_zero (hK : 0 < K) {ξ : E} (hξ : 2 * K ≤ ‖ξ‖) :
    cutoff hK ((2 * Real.pi)⁻¹ • ξ) = 0 := by
  apply (cutoff hK).zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hξ (by positivity)

theorem cutoff_growth (hK : 0 < K) : Function.HasTemperateGrowth (cutoff hK : E → ℝ) :=
  (cutoff hK).hasCompactSupport.hasTemperateGrowth (cutoff hK).contDiff

/-- Complementary symbol of the low frequency cutoff. -/
def symbol (hK : 0 < K) (ζ : E) : ℝ := 1 - cutoff hK ζ

theorem symbol_growth (hK : 0 < K) : Function.HasTemperateGrowth (symbol hK) :=
  (Function.HasTemperateGrowth.const (1 : ℝ)).sub (cutoff_growth hK)

theorem symbol_even (hK : 0 < K) (ζ : E) : symbol hK (-ζ) = symbol hK ζ := by
  rw [symbol, symbol, (cutoff hK).neg]

theorem symbol_bound (hK : 0 < K) (ζ : E) : ‖symbol hK ζ‖ ≤ 1 := by
  rw [symbol, Real.norm_of_nonneg (sub_nonneg.mpr (cutoff hK).le_one)]
  exact sub_le_self _ (cutoff hK).nonneg

/-- A smooth high-pass filter on real Schwartz data. -/
def highPass (hK : 0 < K) : Data →L[ℝ] Data := filter (symbol hK)

theorem highPass_formula (hK : 0 < K) (f : Data) (ξ : E) :
    fourier (highPass hK f) ξ = symbol hK ((2 * Real.pi)⁻¹ • ξ) • fourier f ξ :=
  filter_transform (symbol_growth hK) (symbol_even hK) f _

theorem gap_highPass (hK : 0 < K) (f : Data) : Gap K (highPass hK f) := by
  intro ξ hξ
  rw [highPass_formula, symbol, cutoff_one hK hξ, sub_self, zero_smul]

theorem highPass_above (hK : 0 < K) (f : Data) {ξ : E} (hξ : 2 * K ≤ ‖ξ‖) :
    fourier (highPass hK f) ξ = fourier f ξ := by
  rw [highPass_formula, symbol, cutoff_zero hK hξ, sub_zero, one_smul]

theorem central_highPass (hK : 0 < K) {f : Data} (hf : Central f) :
    Central (highPass hK f) :=
  filter_central (symbol_growth hK) (symbol_even hK) hf

theorem parity_highPass (hK : 0 < K) {symmetric : Bool} {f : Data} (hf : Parity symmetric f) :
    Parity symmetric (highPass hK f) :=
  fun h => central_highPass hK (hf h)

theorem small_highPass (hK : 0 < K) {s ε : ℝ} {f : Data} (hf : Small s ε f) :
    Small s ε (highPass hK f) :=
  small_filter (symbol_growth hK) (symbol_even hK) (symbol_bound hK) hf

/-- A frequency gap for the perturbation means pointwise agreement
of the perturbed data with the prescribed background on the closed ball. -/
theorem gap_iff_agree (f b : Data) :
    Gap K b ↔ ∀ ξ : E, ‖ξ‖ ≤ K → fourier (f + b) ξ = fourier f ξ := by
  have hadd : ∀ ξ : E, fourier (f + b) ξ = fourier f ξ + fourier b ξ := by
    intro ξ
    unfold fourier complexify
    rw [map_add, FourierTransform.fourier_add]
    rfl
  simp only [Gap, hadd, add_eq_left]

section Exterior

open scoped BoundedContinuousFunction ContDiff

/-- The space in which we invert the compactly windowed feedback. -/
abbrev B := E →ᵇ ℝ

/-- Absolute mass in the two-dimensional cycles or physical variable. -/
def mass (f : Data) : ℝ := ∫ x, ‖f x‖

theorem mass_nonneg (f : Data) : 0 ≤ mass f :=
  integral_nonneg (fun _ => norm_nonneg _)

/-- Localizing a bounded continuous function by a Schwartz window. -/
def packet (ρ : Data) (u : B) (x : E) : ℂ := ↑(ρ x * u x)

theorem packet_bound (ρ : Data) (u : B) (x : E) :
    ‖packet ρ u x‖ ≤ ‖ρ x‖ * ‖u‖ := by
  rw [packet, Complex.norm_real, norm_mul]
  exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm x) (norm_nonneg _)

theorem packet_continuous (ρ : Data) (u : B) : Continuous (packet ρ u) :=
  Complex.continuous_ofReal.comp (ρ.continuous.mul u.continuous)

theorem packet_integrable (ρ : Data) (u : B) : Integrable (packet ρ u) :=
  (ρ.integrable.norm.mul_const ‖u‖).mono' (packet_continuous ρ u).aestronglyMeasurable
    (Filter.Eventually.of_forall (packet_bound ρ u))

theorem packet_moment (ρ : Data) (u : B) (n : ℕ) :
    Integrable (fun x => ‖x‖ ^ n * ‖packet ρ u x‖) := by
  refine ((ρ.integrable_pow_mul volume n).mul_const ‖u‖).mono' ?_ ?_
  · exact ((continuous_norm.pow n).mul (packet_continuous ρ u).norm).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (packet_bound ρ u x) (by positivity)

theorem packet_transform_bound (ρ : Data) (u : B) (ζ : E) :
    ‖(𝓕 (packet ρ u)) ζ‖ ≤ mass ρ * ‖u‖ := by
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  rw [mass, ← integral_mul_const]
  exact integral_mono (packet_integrable ρ u).norm (ρ.integrable.norm.mul_const _)
    (packet_bound ρ u)

/-- The windowed transform is smooth even if the unknown is only bounded and continuous. -/
theorem packet_transform_smooth (ρ : Data) (u : B) : ContDiff ℝ ∞ (𝓕 (packet ρ u)) :=
  Real.contDiff_fourier (N := ⊤) (fun n _ => packet_moment ρ u n)

def derivativeCost (ρ : Data) (n : ℕ) : ℝ :=
  (2 * Real.pi * ‖innerSL ℝ (E := E)‖) ^ n * ∫ x, ‖x‖ ^ n * ‖ρ x‖

theorem derivativeCost_nonneg (ρ : Data) (n : ℕ) : 0 ≤ derivativeCost ρ n :=
  mul_nonneg (by positivity) (integral_nonneg (fun x => by positivity))

theorem packet_derivative_bound (ρ : Data) (u : B) (n : ℕ) (ζ : E) :
    ‖iteratedFDeriv ℝ n (𝓕 (packet ρ u)) ζ‖ ≤ derivativeCost ρ n * ‖u‖ := by
  have ha := (packet_integrable ρ u).aestronglyMeasurable
  rw [Real.iteratedFDeriv_fourier (N := ⊤) (fun k _ => packet_moment ρ u k) ha le_top]
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  rw [derivativeCost, ← integral_const_mul, ← integral_mul_const]
  apply integral_mono
    (VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ) (packet_moment ρ u n) ha).norm
    (((ρ.integrable_pow_mul volume n).const_mul _).mul_const _)
  intro x
  refine (VectorFourier.norm_fourierPowSMulRight_le _ _ x n).trans ?_
  simp only [mul_assoc]
  gcongr
  exact packet_bound ρ u x

/-- Multiplication by the spectral window converts every derivative bound
above to estimates for all Schwartz seminorms. -/
def window (m ρ : Data) (u : B) (ζ : E) : ℂ := m ζ • (𝓕 (packet ρ u)) ζ

theorem window_smooth (m ρ : Data) (u : B) : ContDiff ℝ ∞ (window m ρ u) :=
  m.smooth'.smul (packet_transform_smooth ρ u)

def windowCost (m ρ : Data) (k n : ℕ) :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    (SchwartzMap.seminorm ℝ k i) m * derivativeCost ρ (n - i)

theorem windowCost_nonneg (m ρ : Data) (k n : ℕ) : 0 ≤ windowCost m ρ k n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (derivativeCost_nonneg _ _)

theorem window_bound (m ρ : Data) (u : B) (k n : ℕ) (ζ : E) :
    ‖ζ‖ ^ k * ‖iteratedFDeriv ℝ n (window m ρ u) ζ‖ ≤ windowCost m ρ k n * ‖u‖ := by
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le m.smooth'
    (packet_transform_smooth ρ u) ζ (n := n) (mod_cast le_top)) (by positivity : 0 ≤ ‖ζ‖ ^ k)).trans ?_
  rw [windowCost, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc, mul_left_comm (‖ζ‖ ^ k), mul_assoc ((n.choose i : ℝ) * _)]
  gcongr
  · exact SchwartzMap.le_seminorm ℝ k i m ζ
  · exact packet_derivative_bound ρ u _ ζ

/-- The windowed Fourier transform of the localized unknown. -/
def windowed (m ρ : Data) (u : B) : SchwartzMap E ℂ where
  toFun := window m ρ u
  smooth' := window_smooth m ρ u
  decay' k n := ⟨windowCost m ρ k n * ‖u‖, window_bound m ρ u k n⟩

theorem windowed_add (m ρ : Data) (u v : B) :
    windowed m ρ (u + v) = windowed m ρ u + windowed m ρ v := by
  have h : ∀ x : E, packet ρ (u + v) x = packet ρ u x + packet ρ v x := by
    intro x
    simp only [packet, add_apply, mul_add, Complex.ofReal_add]
  apply SchwartzMap.ext
  intro ζ
  change m ζ • (𝓕 (packet ρ (u + v))) ζ =
    m ζ • (𝓕 (packet ρ u)) ζ + m ζ • (𝓕 (packet ρ v)) ζ
  rw [← smul_add, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq,
    ← integral_add ((Real.fourierIntegral_convergent_iff _).mpr (packet_integrable ρ u))
      ((Real.fourierIntegral_convergent_iff _).mpr (packet_integrable ρ v))]
  simp only [h, smul_add]

theorem windowed_smul (m ρ : Data) (a : ℝ) (u : B) :
    windowed m ρ (a • u) = a • windowed m ρ u := by
  have h : ∀ x : E, packet ρ (a • u) x = a • packet ρ u x := by
    intro x
    simp only [packet, smul_apply, smul_eq_mul,
      Complex.real_smul, Complex.ofReal_mul, mul_left_comm]
  apply SchwartzMap.ext
  intro ζ
  change m ζ • (𝓕 (packet ρ (a • u))) ζ = a • m ζ • (𝓕 (packet ρ u)) ζ
  rw [smul_comm a (m ζ), Real.fourier_eq, Real.fourier_eq]
  congr 1
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [h, smul_comm]

def windowedLinear (m ρ : Data) : B →ₗ[ℝ] SchwartzMap E ℂ where
  toFun := windowed m ρ
  map_add' := windowed_add m ρ
  map_smul' := windowed_smul m ρ

/-- Continuity from the supremum norm into the full Schwartz topology. -/
def windowedCLM (m ρ : Data) : B →L[ℝ] SchwartzMap E ℂ where
  toLinearMap := windowedLinear m ρ
  cont := by
    refine WithSeminorms.continuous_normedSpace_dom B
      (schwartz_withSeminorms ℝ E ℂ) (windowedLinear m ρ) ?_
    rintro ⟨k,n⟩
    refine ⟨⟨windowCost m ρ k n, windowCost_nonneg _ _ _ _⟩, fun u => ?_⟩
    exact SchwartzMap.seminorm_le_bound ℝ k n (windowed m ρ u)
      (mul_nonneg (windowCost_nonneg m ρ k n) (norm_nonneg u)) (window_bound m ρ u k n)

/-- A smoothing map before inclusion back into bounded continuous functions. -/
def smoothFeedback (m ρ : Data) : B →L[ℝ] Data :=
  SchwartzMap.postcompCLM Complex.reCLM ∘L
    FourierTransform.fourierInvCLM ℝ (SchwartzMap E ℂ) ∘L windowedCLM m ρ

def incl : Data →L[ℝ] B := SchwartzMap.toBoundedContinuousFunctionCLM ℝ E ℝ

def feedback (m ρ : Data) : B →L[ℝ] B := incl ∘L smoothFeedback m ρ

theorem feedback_bound (m ρ : Data) (u : B) (x : E) :
    ‖feedback m ρ u x‖ ≤ mass m * mass ρ * ‖u‖ := by
  change ‖((𝓕⁻ (windowed m ρ u)) x).re‖ ≤ _
  rw [Real.norm_eq_abs, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  refine (Complex.abs_re_le_norm _).trans ((Real.norm_fourier_le_integral_norm _ _).trans ?_)
  rw [mul_assoc, mass, ← integral_mul_const]
  refine integral_mono (windowed m ρ u).integrable.norm (m.integrable.norm.mul_const _) ?_
  intro ζ
  change ‖m ζ • (𝓕 (packet ρ u)) ζ‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (packet_transform_bound ρ u ζ) (norm_nonneg _)

theorem feedback_norm (m ρ : Data) : ‖feedback m ρ‖ ≤ mass m * mass ρ := by
  have h := mul_nonneg (mass_nonneg m) (mass_nonneg ρ)
  refine (feedback m ρ).opNorm_le_bound h fun u => ?_
  exact (BoundedContinuousFunction.norm_le (mul_nonneg h (norm_nonneg _))).mpr
    (feedback_bound m ρ u)

theorem clip_apply (ρ f : Data) (x : E) :
    (SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ)) f x = ρ x * f x :=
  SchwartzMap.smulLeftCLM_apply_apply ρ.hasTemperateGrowth _ _

theorem smoothFeedback_incl (m ρ f : Data) :
    smoothFeedback m ρ (incl f) =
      filter (m : E → ℝ) (SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) f) := by
  have hf : packet ρ (incl f) =
      (complexify (SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) f) : E → ℂ) := by
    funext x
    rw [complexify, SchwartzMap.postcompCLM_apply, clip_apply]
    rfl
  have h : windowed m ρ (incl f) =
      multiplier (m : E → ℝ) (SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) f) := by
    refine SchwartzMap.ext fun ζ => ?_
    rw [multiplier_apply m.hasTemperateGrowth, SchwartzMap.fourier_coe, ← hf]
    rfl
  change SchwartzMap.postcompCLM Complex.reCLM (𝓕⁻ (windowed m ρ (incl f))) = _
  rw [h]
  rfl

/-- Inverse of I minus the small feedback on a Banach space. -/
def resolvent {m ρ : Data} (h : mass m * mass ρ < 1) : B →L[ℝ] B :=
  ↑(Units.oneSub (feedback m ρ) ((feedback_norm m ρ).trans_lt h))⁻¹

theorem resolvent_right {m ρ : Data} (h : mass m * mass ρ < 1) (u : B) :
    resolvent h u - feedback m ρ (resolvent h u) = u := by
  let U := Units.oneSub (feedback m ρ) ((feedback_norm m ρ).trans_lt h)
  exact congrArg (fun A : B →L[ℝ] B => A u) U.val_inv

theorem resolvent_left {m ρ : Data} (h : mass m * mass ρ < 1) (u : B) :
    resolvent h (u - feedback m ρ u) = u := by
  let U := Units.oneSub (feedback m ρ) ((feedback_norm m ρ).trans_lt h)
  exact congrArg (fun A : B →L[ℝ] B => A u) U.inv_val

/-- The low frequency correction h is the Schwartz lift of a solution in B.
It satisfies h = P(f + ρh), with P the smooth low-pass operator. -/
def correction {m ρ : Data} (h : mass m * mass ρ < 1) : Data →L[ℝ] Data :=
  filter (m : E → ℝ) +
    smoothFeedback m ρ ∘L resolvent h ∘L incl ∘L filter (m : E → ℝ)

theorem correction_incl {m ρ : Data} (h : mass m * mass ρ < 1) (f : Data) :
    incl (correction h f) = resolvent h (incl (filter (m : E → ℝ) f)) := by
  let u := incl (filter (m : E → ℝ) f)
  change incl (filter (m : E → ℝ) f + smoothFeedback m ρ (resolvent h u)) = _
  rw [map_add]
  exact (sub_eq_iff_eq_add.mp (resolvent_right h u)).symm

theorem correction_eq {m ρ : Data} (h : mass m * mass ρ < 1) (f : Data) :
    correction h f =
      filter (m : E → ℝ) (f + SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) (correction h f)) := by
  rw [map_add, ← smoothFeedback_incl, correction_incl]
  rfl

theorem correction_unique {m ρ : Data} (h : mass m * mass ρ < 1) {f g : Data}
    (hg : g = filter (m : E → ℝ) (f + SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) g)) :
    g = correction h f := by
  rw [map_add, ← smoothFeedback_incl] at hg
  have hg' : incl g - feedback m ρ (incl g) = incl (filter (m : E → ℝ) f) :=
    sub_eq_iff_eq_add.mpr ((congrArg incl hg).trans (map_add incl _ _))
  have hu : incl g = incl (correction h f) := by
    rw [correction_incl, ← hg', resolvent_left]
  exact SchwartzMap.ext fun x => congrArg (fun u : B => u x) hu

/-- The corrected profile equals f on the plateau of ρ and has a
spectral gap on the plateau of m. -/
def compensate {m ρ : Data} (h : mass m * mass ρ < 1) : Data →L[ℝ] Data :=
  ContinuousLinearMap.id ℝ Data +
    SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) ∘L correction h - correction h

theorem compensate_apply {m ρ : Data} (h : mass m * mass ρ < 1) (f : Data) (x : E) :
    compensate h f x = f x + (ρ x - 1) * correction h f x := by
  change f x + SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) (correction h f) x - correction h f x = _
  rw [clip_apply]
  ring

theorem compensate_agree {m ρ : Data} (h : mass m * mass ρ < 1) (f : Data)
    {x : E} (hx : ρ x = 1) : compensate h f x = f x := by
  rw [compensate_apply, hx, sub_self, zero_mul, add_zero]

theorem compensate_fourier {m ρ : Data} (h : mass m * mass ρ < 1) (hm : Central m)
    (f : Data) (ξ : E) :
    fourier (compensate h f) ξ = (1 - m ((2 * Real.pi)⁻¹ • ξ)) •
      fourier (f + SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) (correction h f)) ξ := by
  let g := f + SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) (correction h f)
  change fourier (g - correction h f) ξ = (1 - _) • fourier g ξ
  have hcorr : correction h f = filter (m : E → ℝ) g := correction_eq h f
  rw [hcorr, sub_smul, one_smul]
  unfold fourier complexify
  rw [map_sub, FourierTransform.fourier_sub]
  change _ - (𝓕 (complexify (filter (m : E → ℝ) g))) _ = _
  rw [filter_transform m.hasTemperateGrowth hm]
  rfl

theorem compensate_gap {m ρ : Data} (h : mass m * mass ρ < 1) (hm : Central m)
    (hmK : ∀ ξ : E, ‖ξ‖ ≤ K → m ((2 * Real.pi)⁻¹ • ξ) = 1) (f : Data) :
    Gap K (compensate h f) := by
  intro ξ hξ
  rw [compensate_fourier h hm, hmK ξ hξ, sub_self, zero_smul]

/-- Reflection commutes with each real even Fourier multiplier. -/
def reflect : Data →L[ℝ] Data :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (LinearIsometryEquiv.neg ℝ (E := E))

theorem reflect_apply (f : Data) (x : E) : reflect f x = f (-x) := rfl

theorem reflect_filter {m : Data} (hm : Central m) (f : Data) :
    reflect (filter (m : E → ℝ) f) = filter (m : E → ℝ) (reflect f) := by
  have h : (multiplier (m : E → ℝ) (reflect f) : E → ℂ) =
      (multiplier (m : E → ℝ) f : E → ℂ) ∘ LinearIsometryEquiv.neg ℝ := by
    funext ζ
    change multiplier (m : E → ℝ) (reflect f) ζ = multiplier (m : E → ℝ) f (-ζ)
    rw [multiplier_apply m.hasTemperateGrowth, multiplier_apply m.hasTemperateGrowth,
      hm ζ, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    exact congrArg (fun z : ℂ => m ζ • z)
      (Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) (complexify f) ζ)
  apply SchwartzMap.ext
  intro x
  change ((𝓕⁻ (multiplier (m : E → ℝ) f)) (-x)).re =
    ((𝓕⁻ (multiplier (m : E → ℝ) (reflect f))) x).re
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, h]
  exact congrArg Complex.re
    (Real.fourierInv_comp_linearIsometry (LinearIsometryEquiv.neg ℝ)
      (multiplier (m : E → ℝ) f) x).symm

theorem correction_central {m ρ : Data} (h : mass m * mass ρ < 1) (hm : Central m)
    (hρ : Central ρ) {f : Data} (hf : Central f) : Central (correction h f) := by
  have hr : reflect (correction h f) = correction h f := by
    apply correction_unique h
    have eq := congrArg reflect (correction_eq h f)
    rw [reflect_filter hm, map_add] at eq
    have h' : reflect f = f := SchwartzMap.ext hf
    have h'' : reflect (SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) (correction h f)) =
        SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) (reflect (correction h f)) := by
      refine SchwartzMap.ext fun x => ?_
      rw [reflect_apply, clip_apply, clip_apply, hρ x, reflect_apply]
    rwa [h', h''] at eq
  exact fun x => congrArg (fun g : Data => g x) hr

theorem compensate_central {m ρ : Data} (h : mass m * mass ρ < 1) (hm : Central m)
    (hρ : Central ρ) {f : Data} (hf : Central f) : Central (compensate h f) := by
  intro x
  rw [compensate_apply, compensate_apply, hρ x, hf x, correction_central h hm hρ hf x]

/-- A smooth centrally even window, viewed as a real Schwartz function. -/
def bumpData (b : ContDiffBump (0 : E)) : Data := b.hasCompactSupport.toSchwartzMap b.contDiff

theorem bump_central (b : ContDiffBump (0 : E)) : Central (bumpData b) := b.neg

theorem bump_mass_le (b : ContDiffBump (0 : E)) :
    mass (bumpData b) ≤ b.rOut ^ 2 * volume.real (Metric.ball (0 : E) 1) := by
  have hdim : Module.finrank ℝ E = 2 := by simp [E]
  have hv := Measure.addHaar_real_closedBall (volume : Measure E) 0 b.rOut_pos.le
  rw [hdim] at hv
  rw [← hv, ← integral_indicator_one measurableSet_closedBall]
  refine integral_mono (bumpData b).integrable.norm
    ((integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)) ?_
  intro x
  change ‖b x‖ ≤ (Metric.closedBall (0 : E) b.rOut).indicator (1 : E → ℝ) x
  rw [Real.norm_of_nonneg b.nonneg]
  by_cases hx : x ∈ Metric.closedBall (0 : E) b.rOut
  · rw [Set.indicator_of_mem hx]
    exact b.le_one
  · rw [Set.indicator_of_notMem hx]
    rw [Metric.mem_closedBall] at hx
    exact (b.zero_of_le_dist (not_le.mp hx).le).le

/-- The physical space window has value one throughout the given closed ball. -/
def core {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : E) := ⟨R, 2 * R, hR, by linarith⟩

theorem core_one {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) :
    bumpData (core hR) x = 1 := by
  apply (core hR).one_of_mem_closedBall
  rwa [Metric.mem_closedBall, dist_zero_right]

/-- Any fixed physical window allows a nonempty band of sufficiently small radii. -/
theorem small_band (ρ : Data) : ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, ∀ hK : 0 < K,
    K ≤ δ → mass (bumpData (cutoff hK)) * mass ρ ≤ 1 / 2 := by
  let p : ℝ → ℝ := fun k => ((2 * Real.pi)⁻¹ * (2 * k)) ^ 2 *
    volume.real (Metric.ball (0 : E) 1) * mass ρ
  have hp : Continuous p := by unfold p; fun_prop
  have hp0 : p 0 < 1 / 2 := by simp [p]
  obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.mp
    ((hp.tendsto 0).eventually (gt_mem_nhds hp0))
  refine ⟨d / 2, by positivity, fun K hK hKd => ?_⟩
  refine (mul_le_mul_of_nonneg_right (bump_mass_le (cutoff hK)) (mass_nonneg ρ)).trans ?_
  have hdist : dist K 0 < d := by rw [Real.dist_eq, sub_zero, abs_of_pos hK]; linarith
  exact (h hdist).le

/-- A continuous real linear correction that agrees on an entire physical
ball, opens an exact frequency gap and respects central symmetry. -/
theorem exterior_gap {R : ℝ} (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, 0 < K → K ≤ δ →
      ∃ T : Data →L[ℝ] Data, ∀ f : Data,
        (∀ x : E, ‖x‖ ≤ R → T f x = f x) ∧ Gap K (T f) ∧ (Central f → Central (T f)) := by
  obtain ⟨δ,hδ,hδ'⟩ := small_band (bumpData (core hR))
  refine ⟨δ,hδ,fun K hK hKδ => ?_⟩
  have h := (hδ' K hK hKδ).trans_lt (by norm_num : (1 : ℝ) / 2 < 1)
  refine ⟨compensate h,fun f => ⟨fun _ hx => compensate_agree h f (core_one hR hx),
    compensate_gap h (bump_central _) (fun _ hξ => cutoff_one hK hξ) f,
    fun hf => compensate_central h (bump_central _) (bump_central _) hf⟩⟩

/-- The L¹ mass of a real input controls the supremum of its Fourier transform. -/
theorem transform_le_mass (f : Data) (ζ : E) : ‖(𝓕 (complexify f)) ζ‖ ≤ mass f := by
  rw [SchwartzMap.fourier_coe]
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  simp only [mass, complexify, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    Complex.norm_real, le_refl]

theorem filter_bound (m f : Data) (x : E) :
    ‖filter (m : E → ℝ) f x‖ ≤ mass m * mass f := by
  change ‖((𝓕⁻ (multiplier (m : E → ℝ) f)) x).re‖ ≤ _
  rw [Real.norm_eq_abs, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  refine (Complex.abs_re_le_norm _).trans ((Real.norm_fourier_le_integral_norm _ _).trans ?_)
  rw [mass, ← integral_mul_const]
  refine integral_mono (multiplier (m : E → ℝ) f).integrable.norm (m.integrable.norm.mul_const _) ?_
  intro ζ
  dsimp only
  rw [multiplier_apply m.hasTemperateGrowth, norm_smul]
  exact mul_le_mul_of_nonneg_left (transform_le_mass f ζ) (norm_nonneg _)

/-- All derivative orders are estimated from the absolute moments of the symbol. -/
theorem filter_derivative_bound {m : Data} (hm : Central m) (f : Data) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (filter (m : E → ℝ) f : E → ℝ) x‖ ≤ derivativeCost m n * mass f := by
  let F := multiplier (m : E → ℝ) f
  let g := filter (m : E → ℝ) f
  have hreal : Complex.ofRealLI ∘ (g : E → ℝ) =
      (𝓕 (F : E → ℂ)) ∘ LinearIsometryEquiv.neg ℝ := by
    change (complexify g : E → ℂ) = _
    rw [filter_inverse m.hasTemperateGrowth hm, SchwartzMap.fourierInv_coe]
    exact funext (Real.fourierInv_eq_fourier_neg _)
  change ‖iteratedFDeriv ℝ n (g : E → ℝ) x‖ ≤ _
  rw [← Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := (g : E → ℝ))
    (g.smooth'.contDiffAt (x := x)) (i := n) (mod_cast le_top), hreal,
    LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  have ha : AEStronglyMeasurable (F : E → ℂ) volume := F.continuous.aestronglyMeasurable
  rw [Real.iteratedFDeriv_fourier (N := ⊤) (fun k _ => F.integrable_pow_mul volume k) ha le_top]
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  rw [derivativeCost, ← integral_const_mul, ← integral_mul_const]
  apply integral_mono
    (VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ) (F.integrable_pow_mul volume n) ha).norm
    (((m.integrable_pow_mul volume n).const_mul _).mul_const _)
  intro ζ
  refine (VectorFourier.norm_fourierPowSMulRight_le _ _ ζ n).trans ?_
  simp only [F, multiplier_apply m.hasTemperateGrowth, norm_smul, mul_assoc]
  gcongr
  exact transform_le_mass f ζ

theorem mass_clip_le (ρ f : Data) :
    mass (SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) f) ≤ mass ρ * ‖incl f‖ := by
  rw [mass, mass, ← integral_mul_const]
  refine integral_mono (SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) f).integrable.norm
    (ρ.integrable.norm.mul_const _) ?_
  intro x
  dsimp only
  rw [clip_apply, norm_mul]
  exact mul_le_mul_of_nonneg_left ((incl f).norm_coe_le_norm x) (norm_nonneg _)

theorem mass_add_le (f g : Data) : mass (f + g) ≤ mass f + mass g := by
  unfold mass
  rw [← integral_add f.integrable.norm g.integrable.norm]
  exact integral_mono (f + g).integrable.norm (f.integrable.norm.add g.integrable.norm)
    (fun x => norm_add_le (f x) (g x))

/-- The input of the low-pass map in the feedback equation retains controlled mass. -/
theorem correction_mass {m ρ : Data} (h : mass m * mass ρ < 1) (f : Data) :
    mass (f + SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) (correction h f)) ≤
      mass f / (1 - mass m * mass ρ) := by
  let g := f + SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) (correction h f)
  have hf : correction h f = filter (m : E → ℝ) g := correction_eq h f
  have hnc : ‖incl (correction h f)‖ ≤ mass m * mass g := by
    rw [hf]
    exact (BoundedContinuousFunction.norm_le (mul_nonneg (mass_nonneg m) (mass_nonneg g))).mpr
      (filter_bound m g)
  have hg : mass g ≤ mass f + mass ρ * (mass m * mass g) :=
    (mass_add_le _ _).trans (add_le_add_right ((mass_clip_le ρ _).trans
      (mul_le_mul_of_nonneg_left hnc (mass_nonneg _))) _)
  change mass g ≤ _
  rw [le_div_iff₀ (sub_pos.mpr h)]
  linarith

/-- The correction is small in the uniform norm for a narrow spectral window. -/
theorem correction_bound {m ρ : Data} (h : mass m * mass ρ < 1) (f : Data) (x : E) :
    ‖correction h f x‖ ≤ mass m * (mass f / (1 - mass m * mass ρ)) := by
  rw [correction_eq h f]
  exact (filter_bound _ _ _).trans
    (mul_le_mul_of_nonneg_left (correction_mass h f) (mass_nonneg _))

theorem correction_derivative_bound {m ρ : Data} (h : mass m * mass ρ < 1) (hm : Central m)
    (f : Data) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (correction h f : E → ℝ) x‖ ≤
      derivativeCost m n * (mass f / (1 - mass m * mass ρ)) := by
  rw [correction_eq h f]
  exact (filter_derivative_bound hm _ _ _).trans
    (mul_le_mul_of_nonneg_left (correction_mass h f) (derivativeCost_nonneg _ _))

theorem derivativeCost_bump (b : ContDiffBump (0 : E)) (n : ℕ) :
    derivativeCost (bumpData b) n ≤
      (2 * Real.pi * ‖innerSL ℝ (E := E)‖) ^ n * (b.rOut ^ n * mass (bumpData b)) := by
  unfold derivativeCost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mass, ← integral_const_mul]
  refine integral_mono ((bumpData b).integrable_pow_mul volume n)
    ((bumpData b).integrable.norm.const_mul _) ?_
  intro x
  change ‖x‖ ^ n * ‖b x‖ ≤ b.rOut ^ n * ‖b x‖
  rcases le_total ‖x‖ b.rOut with hx|hx
  · gcongr
  · rw [b.zero_of_le_dist (by rwa [dist_zero_right]), norm_zero, mul_zero, mul_zero]

/-- Once the window is sufficiently narrow, every unweighted derivative
of its low-pass output obeys the same estimate. -/
theorem derivativeCost_narrow (b : ContDiffBump (0 : E))
    (hb : 2 * Real.pi * ‖innerSL ℝ (E := E)‖ * b.rOut ≤ 1) (n : ℕ) :
    derivativeCost (bumpData b) n ≤ mass (bumpData b) := by
  refine (derivativeCost_bump b n).trans ?_
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_of_le_one_left (mass_nonneg _) (pow_le_one₀
    (mul_nonneg (by positivity) b.rOut_pos.le) hb)

theorem narrow_correction {b : ContDiffBump (0 : E)} {ρ : Data}
    (h : mass (bumpData b) * mass ρ < 1)
    (hsmall : mass (bumpData b) * mass ρ ≤ 1 / 2)
    (hb : 2 * Real.pi * ‖innerSL ℝ (E := E)‖ * b.rOut ≤ 1)
    (f : Data) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (correction h f : E → ℝ) x‖ ≤
      mass (bumpData b) * (2 * mass f) := by
  refine (correction_derivative_bound h (bump_central b) f n x).trans ?_
  have hd := sub_pos.mpr h
  refine mul_le_mul (derivativeCost_narrow _ hb _) ?_
    (div_nonneg (mass_nonneg _) hd.le) (mass_nonneg _)
  rw [div_le_iff₀ hd]
  nlinarith [mul_le_mul_of_nonneg_right hsmall (mass_nonneg f)]

theorem core_derivative_bound (ρ : Data) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => ρ y - 1) x‖ ≤ (SchwartzMap.seminorm ℝ 0 n) ρ + 1 := by
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (norm_sub_le _ _).trans
      (add_le_add (SchwartzMap.norm_le_seminorm ℝ ρ x) (by simp))
  | succ n =>
    rw [iteratedFDeriv_sub_const_apply (f := (ρ : E → ℝ)) (by omega)]
    exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ _ _ _).trans
      (le_add_of_nonneg_right zero_le_one)

/-- This constant depends on the physical cutoff and the derivative order,
independently of the frequency cutoff and of the data. -/
def exteriorCost (ρ : Data) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ((SchwartzMap.seminorm ℝ 0 i) ρ + 1)

theorem exteriorCost_nonneg (ρ : Data) (n : ℕ) : 0 ≤ exteriorCost ρ n :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- The actual perturbation outside the prescribed core is small in every Cⁿ norm.
No bound for derivatives of the input enters the right hand side. -/
theorem exterior_bound {b : ContDiffBump (0 : E)} {ρ : Data}
    (h : mass (bumpData b) * mass ρ < 1)
    (hsmall : mass (bumpData b) * mass ρ ≤ 1 / 2)
    (hb : 2 * Real.pi * ‖innerSL ℝ (E := E)‖ * b.rOut ≤ 1)
    (f : Data) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n ((compensate h f - f : Data) : E → ℝ) x‖ ≤
      exteriorCost ρ n * (mass (bumpData b) * (2 * mass f)) := by
  have heq : ((compensate h f - f : Data) : E → ℝ) =
      fun y => (ρ y - 1) • correction h f y := by
    funext y
    change compensate h f y - f y = _
    rw [compensate_apply, smul_eq_mul, add_sub_cancel_left]
  rw [heq]
  have hs : ContDiff ℝ ∞ (fun y => ρ y - 1) := ρ.smooth'.sub contDiff_const
  refine (norm_iteratedFDeriv_smul_le hs (correction h f).smooth' x
    (n := n) (mod_cast le_top)).trans ?_
  rw [exteriorCost, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (core_derivative_bound ρ i x) (by positivity))
    (narrow_correction h hsmall hb f _ _) (norm_nonneg _) (by positivity)

/-- For fixed physical window ρ and any fixed finite derivative order, the
cost of compensation is bounded by a constant times K² times the input mass. -/
theorem quadratic_bound {K : ℝ} (hK : 0 < K) {ρ : Data}
    (h : mass (bumpData (cutoff hK)) * mass ρ < 1)
    (hsmall : mass (bumpData (cutoff hK)) * mass ρ ≤ 1 / 2)
    (hb : 2 * Real.pi * ‖innerSL ℝ (E := E)‖ * (cutoff hK).rOut ≤ 1)
    (f : Data) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n ((compensate h f - f : Data) : E → ℝ) x‖ ≤
      (2 * exteriorCost ρ n * ((2 * Real.pi)⁻¹ * 2) ^ 2 *
        volume.real (Metric.ball (0 : E) 1)) * K ^ 2 * mass f := by
  refine (exterior_bound h hsmall hb f n x).trans ?_
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (bump_mass_le (cutoff hK))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mass_nonneg f))) (exteriorCost_nonneg ρ n)
  refine hmul.trans (le_of_eq ?_)
  simp only [cutoff]
  ring

/-- Uniform smallness and exact preservation hold for the same corrected profile.
The constants are fixed after the physical radius and before the frequency radius. -/
theorem exterior_gap_quantitative {R : ℝ} (hR : 0 < R) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, 0 < K → K ≤ δ →
      ∃ T : Data →L[ℝ] Data, ∀ f : Data,
        (∀ x : E, ‖x‖ ≤ R → T f x = f x) ∧ Gap K (T f) ∧ (Central f → Central (T f)) ∧
        ∀ (n : ℕ) (x : E),
          ‖iteratedFDeriv ℝ n ((T f - f : Data) : E → ℝ) x‖ ≤ C n * K ^ 2 * mass f := by
  let ρ := bumpData (core hR)
  let C : ℕ → ℝ := fun n => 2 * exteriorCost ρ n * ((2 * Real.pi)⁻¹ * 2) ^ 2 *
    volume.real (Metric.ball (0 : E) 1)
  have hC : ∀ n, 0 ≤ C n := by
    intro n
    have := exteriorCost_nonneg ρ n
    unfold C
    positivity
  let p : ℝ → ℝ := fun k => 2 * Real.pi * ‖innerSL ℝ (E := E)‖ * ((2 * Real.pi)⁻¹ * (2 * k))
  have hp : Continuous p := by unfold p; fun_prop
  have hp0 : p 0 < 1 := by simp [p]
  obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.mp
    ((hp.tendsto 0).eventually (gt_mem_nhds hp0))
  obtain ⟨δ,hδ,hδ'⟩ := small_band ρ
  refine ⟨C,hC,min δ (d/2),lt_min hδ (by positivity),fun K hK hKδ => ?_⟩
  obtain ⟨hKδ,hKd⟩ := le_min_iff.mp hKδ
  have hdist : dist K 0 < d := by rw [Real.dist_eq, sub_zero, abs_of_pos hK]; linarith
  have hb : 2 * Real.pi * ‖innerSL ℝ (E := E)‖ * (cutoff hK).rOut ≤ 1 := (h hdist).le
  have hm := hδ' K hK hKδ
  have hq := hm.trans_lt (by norm_num : (1 : ℝ) / 2 < 1)
  refine ⟨compensate hq,fun f => ⟨fun _ hx => compensate_agree hq f (core_one hR hx),
    compensate_gap hq (bump_central _) (fun _ hξ => cutoff_one hK hξ) f,
    fun hf => compensate_central hq (bump_central _) (bump_central _) hf,
    quadratic_bound hK hq hm hb f⟩⟩

end Exterior

end Gsqg.Plane.Frequency
