module

public import Gsqg.Plane.Statement

/-!
# Consequences of a planar Fourier gap

Differentiation in each direction preserves the vanishing neighborhood
of the transform and produces the spatial moments. For compactly
supported data one can integrate the exponential series term by term,
so vanishing near the origin forces the entire datum to be zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped FourierTransform RealInnerProductSpace Topology

namespace Gsqg.Plane.Frequency

variable {K : ℝ}

/-- Local vanishing in the frequency variable used by the Schwartz transform. -/
def Vanishes (f : Data) : Prop :=
  ⇑(𝓕 (complexify f) : SchwartzMap E ℂ) =ᶠ[𝓝 (0 : E)] (fun _ => 0)

theorem vanishes_of_gap (hK : 0 < K) {f : Data} (hf : Gap K f) : Vanishes f := by
  have hp : Continuous (fun ζ : E => ‖(2 * Real.pi) • ζ‖) := by fun_prop
  have h₀ : ‖(2 * Real.pi) • (0 : E)‖ < K := by simpa using hK
  unfold Vanishes
  filter_upwards [(hp.tendsto 0).eventually (gt_mem_nhds h₀)] with ζ hζ
  have h := hf _ (le_of_lt hζ)
  rw [fourier, inv_smul_smul₀ (by positivity)] at h
  exact h

theorem vanishes_integral {f : Data} (hf : Vanishes f) : (∫ x, f x) = 0 := by
  have h : (𝓕 (complexify f)) 0 = 0 := Filter.EventuallyEq.eq_of_nhds hf
  rw [SchwartzMap.fourier_coe, Real.fourier_eq'] at h
  simpa [complexify, integral_complex_ofReal] using h

/-- A directional derivative of a function vanishing near zero also vanishes there. -/
theorem vanishes_mul {f : Data} (hf : Vanishes f) (v : E) :
    ∃ g : Data, (∀ x : E, g x = ⟪x, v⟫ * f x) ∧ Vanishes g := by
  have hv : Function.HasTemperateGrowth (inner ℝ · v) :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  let g := SchwartzMap.smulLeftCLM ℝ (inner ℝ · v) f
  have hg (x : E) : g x = ⟪x, v⟫ * f x := SchwartzMap.smulLeftCLM_apply_apply hv f x
  refine ⟨g, hg, ?_⟩
  have hgc : SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) (complexify f) = complexify g := by
    ext x : 1
    simp [SchwartzMap.smulLeftCLM_apply_apply hv, complexify, hg, Complex.real_smul]
  unfold Vanishes at hf ⊢
  filter_upwards [hf.fderiv (𝕜 := ℝ)] with ζ hζ
  have h := SchwartzMap.lineDerivOp_fourier_eq (complexify f) v
  rw [hgc, FourierTransform.fourier_smul] at h
  have hs := congrArg (fun u : SchwartzMap E ℂ => u ζ) h
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, hζ, fderiv_const_apply, zero_apply,
    smul_apply, smul_eq_mul] at hs
  have hn : -(2 * ↑Real.pi * Complex.I) ≠ 0 := neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  exact (mul_eq_zero.mp hs.symm).resolve_left hn

theorem vanishes_pow {f : Data} (hf : Vanishes f) (v : E) (n : ℕ) :
    ∃ g : Data, (∀ x : E, g x = ⟪x, v⟫ ^ n * f x) ∧ Vanishes g := by
  induction n with
  | zero => exact ⟨f, by simp, hf⟩
  | succ n ih =>
    obtain ⟨g, hg, hv⟩ := ih
    obtain ⟨h, hh, hw⟩ := vanishes_mul hv v
    exact ⟨h, fun x => by rw [hh, hg, pow_succ', mul_assoc], hw⟩

/-- Every mixed moment vanishes, with a separate integrability proof. -/
theorem gap_moments (hK : 0 < K) {f : Data} (hf : Gap K f) (m : ℕ) : Moments m f := by
  intro k _
  obtain ⟨g,hg,hgv⟩ := vanishes_pow (vanishes_of_gap hK hf) (EuclideanSpace.single 1 1) k.2
  obtain ⟨u,hu,huv⟩ := vanishes_pow hgv (EuclideanSpace.single 0 1) k.1
  have he : (fun x => monomial k x * f x) = (u : E → ℝ) := by
    funext x
    simp [hu, hg, EuclideanSpace.inner_single_right, monomial, mul_assoc]
  rw [he]
  exact ⟨u.integrable, vanishes_integral huv⟩

/-- Termwise integration of an exponential on compactly supported data.
Only the values of the phase on the support need a common bound. -/
theorem hasSum_phase {f : Data} (hc : Compact f) {z : E → ℂ} (hz : Continuous z) :
    HasSum (fun n : ℕ => ∫ x, z x ^ n / ↑n.factorial * (f x : ℂ))
      (∫ x, Complex.exp (z x) * (f x : ℂ)) := by
  have hs : IsCompact (tsupport (f : E → ℝ)) := hc
  obtain ⟨C, hC⟩ := (hs.image hz.norm).bddAbove
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  refine hasSum_integral_of_dominated_convergence (μ := volume)
    (F := fun n x => z x ^ n / ↑n.factorial * (f x : ℂ))
    (fun n x => B ^ n / ↑n.factorial * ‖f x‖) ?_ ?_ ?_ ?_ ?_
  · intro n
    exact (show Continuous (fun x => z x ^ n / ↑n.factorial * (f x : ℂ)) from
      ((hz.pow n).div_const _).mul (Complex.continuous_ofReal.comp f.continuous)).aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun x => ?_
    by_cases hx : f x = 0
    · simp [hx]
    have hb : ‖z x‖ ≤ B :=
      (hC ⟨x, subset_tsupport (f : E → ℝ) hx, rfl⟩).trans (le_max_left _ _)
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real]
    gcongr
  · exact Eventually.of_forall fun x => (Real.summable_pow_div_factorial B).mul_right ‖f x‖
  · simp only [tsum_mul_right]
    exact f.integrable.norm.const_mul _
  · refine Eventually.of_forall fun x => ?_
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (z x)).mul_right _

theorem compact_vanishes_transform {f : Data} (hc : Compact f) (hf : Vanishes f) (v : E) :
    (𝓕 (complexify f)) v = 0 := by
  let z := fun x : E => (↑(-2 * Real.pi * ⟪x, v⟫) * Complex.I : ℂ)
  have hz : Continuous z := by unfold z; fun_prop
  have h : ∀ n : ℕ, (∫ x, z x ^ n / ↑n.factorial * (f x : ℂ)) = 0 := by
    intro n
    obtain ⟨g, hg, hgv⟩ := vanishes_pow hf v n
    have he (x : E) : z x ^ n / ↑n.factorial * (f x : ℂ) =
        ((↑(-2 * Real.pi) * Complex.I) ^ n / ↑n.factorial) * (g x : ℂ) := by
      simp only [z, hg, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
      ring
    simp_rw [he]
    rw [integral_const_mul, integral_complex_ofReal, vanishes_integral hgv]
    simp
  have hsum := hasSum_phase hc hz
  simp_rw [h] at hsum
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  simpa [z, complexify] using hsum.unique hasSum_zero

/-- A positive spectral gap rules out nonzero compactly supported data. -/
theorem compact_gap_zero (hK : 0 < K) {f : Data} (hc : Compact f) (hf : Gap K f) : f = 0 := by
  have h : 𝓕 (complexify f) = 0 := by
    ext v : 1
    exact compact_vanishes_transform hc (vanishes_of_gap hK hf) v
  have h' := congrArg (fun g : SchwartzMap E ℂ => 𝓕⁻ g) h
  rw [FourierTransform.fourierInv_fourier_eq, FourierTransform.fourierInv_zero] at h'
  ext x
  have := congrArg (fun g : SchwartzMap E ℂ => g x) h'
  simpa [complexify] using this

/-- Nonnegative Schwartz data with zero mean vanish pointwise. -/
theorem nonneg_mean_zero {f : Data} (hn : ∀ x, 0 ≤ f x) (hz : (∫ x, f x) = 0) : f = 0 := by
  have hae : (f : E → ℝ) =ᵐ[volume] (0 : E → ℝ) :=
    (integral_eq_zero_iff_of_nonneg hn f.integrable).mp hz
  have he := (Continuous.ae_eq_iff_eq volume f.continuous continuous_zero).mp hae
  exact SchwartzMap.ext fun x => congrFun he x

/-- Even the single zero-frequency constraint excludes nonzero nonnegative data. -/
theorem nonneg_gap_zero (hK : 0 ≤ K) {f : Data} (hn : ∀ x, 0 ≤ f x) (hf : Gap K f) :
    f = 0 := by
  have h := hf 0 (by simpa using hK)
  apply nonneg_mean_zero hn
  rw [fourier, smul_zero, SchwartzMap.fourier_coe, Real.fourier_eq'] at h
  simpa [complexify, integral_complex_ofReal] using h

/-- The finite moment condition also includes zero mean. -/
theorem nonneg_moments_zero {m : ℕ} {f : Data} (hn : ∀ x, 0 ≤ f x) (hf : Moments m f) :
    f = 0 := by
  apply nonneg_mean_zero hn
  simpa [monomial] using (hf (0, 0) (by simp)).2


end Gsqg.Plane.Frequency
