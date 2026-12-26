module

public import Gsqg.Plane.Frequency
public import Gsqg.Plane.Sobolev
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Uniform Sobolev estimates for the exterior correction

Write the corrected datum as the high-pass part of f + ρg, where ρ is
the fixed physical window and g is the low frequency correction.
The high-pass map is contractive. On multiplication by ρ, uniform
derivative bounds on g give a bound for every Schwartz seminorm.
The resulting upper bound on the increase of the Sobolev norm is
quadratic in the inner gap radius for L¹-bounded inputs. We also prove
a uniform H² operator bound without assuming an L¹ bound.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ContDiff FourierTransform RealInnerProductSpace

namespace Gsqg.Plane.Frequency

/-- Cost of the spatial window in the Schwartz seminorm indexed by k and n. -/
def clipCost (ρ : Data) (k n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (SchwartzMap.seminorm ℝ k i) ρ

theorem clipCost_nonneg (ρ : Data) (k n : ℕ) : 0 ≤ clipCost ρ k n :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem clip_seminorm (ρ g : Data) {D : ℝ} (hD : 0 ≤ D)
    (hg : ∀ (n : ℕ) (x : E), ‖iteratedFDeriv ℝ n (g : E → ℝ) x‖ ≤ D) (k n : ℕ) :
    SchwartzMap.seminorm ℝ k n (SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) g) ≤
      clipCost ρ k n * D := by
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (mul_nonneg (clipCost_nonneg _ _ _) hD) ?_
  intro x
  have he : (SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) g : E → ℝ) =
      fun y => ρ y • g y := funext (clip_apply ρ g)
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le ρ.smooth' g.smooth' x
    (n := n) (mod_cast le_top)) (by positivity : 0 ≤ ‖x‖ ^ k)).trans ?_
  rw [clipCost, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc, mul_left_comm (‖x‖ ^ k)]
  gcongr
  · exact SchwartzMap.le_seminorm ℝ k i ρ x
  · exact hg _ _

/-- The constant depends only on the fixed physical window and Sobolev order.
The map to the Sobolev realization uses finitely many Schwartz seminorms. -/
theorem clip_sobolev (ρ : Data) (s : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (g : Data) (D : ℝ), 0 ≤ D →
      (∀ (n : ℕ) (x : E), ‖iteratedFDeriv ℝ n (g : E → ℝ) x‖ ≤ D) →
      ‖hsMap s (SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) g)‖ ≤ A * D := by
  let q := (normSeminorm ℝ Spectrum).comp (hsMap s).toLinearMap
  have hq : Continuous q := (hsMap s).continuous.norm
  obtain ⟨I, C, -, hC⟩ :=
    Seminorm.bound_sum_of_continuous (schwartz_withSeminorms ℝ E ℝ) q hq
  let B := ∑ i ∈ I, clipCost ρ i.1 i.2
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => clipCost_nonneg _ _ _
  refine ⟨C * B, by positivity, fun g D hD hg => ?_⟩
  let u := SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) g
  refine (Seminorm.le_def.mp hC u).trans ?_
  rw [smul_apply, NNReal.smul_def, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C.coe_nonneg
  unfold B
  rw [sum_apply, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => clip_seminorm ρ g hD hg i.1 i.2

variable {K : ℝ}

/-- The corrected profile is obtained by a contraction on Sobolev space
after adding only the part of the low frequency feedback under the window. -/
theorem compensate_contracts (hK : 0 < K) {ρ : Data}
    (h : mass (bumpData (cutoff hK)) * mass ρ < 1) (s : ℝ) (f : Data) :
    ‖hsMap s (compensate h f)‖ ≤
      ‖hsMap s (f + SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) (correction h f))‖ := by
  let g := f + SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) (correction h f)
  change ‖hsMap s (g - correction h f)‖ ≤ ‖hsMap s g‖
  have he : correction h f = filter (cutoff hK : E → ℝ) g := correction_eq h f
  rw [he, map_sub]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub (hsMap s g) (hsMap s (filter (cutoff hK : E → ℝ) g)),
    hsMap_represents s g, hsMap_represents s (filter (cutoff hK : E → ℝ) g)] with ζ ha hb hc
  rw [ha, Pi.sub_apply, hb, hc, weighted_filter (cutoff_growth hK) (cutoff hK).neg]
  have heq : weighted s g ζ - cutoff hK ζ • weighted s g ζ = symbol hK ζ • weighted s g ζ := by
    rw [symbol, sub_smul, one_smul]
  rw [heq, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (symbol_bound hK ζ)

/-- Quadratic bound for the feedback under the physical window. -/
theorem clipped_correction_sobolev (ρ : Data) (s : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ K : ℝ, ∀ hK : 0 < K,
      ∀ h : mass (bumpData (cutoff hK)) * mass ρ < 1,
      mass (bumpData (cutoff hK)) * mass ρ ≤ 1 / 2 →
      2 * Real.pi * ‖innerSL ℝ (E := E)‖ * (cutoff hK).rOut ≤ 1 →
      ∀ f : Data, ‖hsMap s (SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) (correction h f))‖ ≤
        A * K ^ 2 * mass f := by
  obtain ⟨B, hB, h⟩ := clip_sobolev ρ s
  refine ⟨2 * B * ((2 * Real.pi)⁻¹ * 2) ^ 2 * volume.real (Metric.ball (0 : E) 1),
    by positivity, fun K hK hu hm hb f => ?_⟩
  refine (h _ _ (mul_nonneg (mass_nonneg _) (mul_nonneg zero_le_two (mass_nonneg f)))
    (narrow_correction hu hm hb f)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bump_mass_le (cutoff hK))
    (mul_nonneg zero_le_two (mass_nonneg f))) hB).trans_eq ?_
  simp only [cutoff]
  ring

/-- An L¹ datum produces a low-pass output of order K in every H^s norm.
The square root of the planar frequency area accounts for this power. -/
theorem low_sobolev (s : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ K : ℝ, ∀ hK : 0 < K, K ≤ 1 → ∀ f : Data,
      ‖hsMap s (filter (cutoff hK : E → ℝ) f)‖ ≤ A * K * mass f := by
  let r := (2 * Real.pi)⁻¹ * 2
  have hr : 0 ≤ r := by unfold r; positivity
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
    (weight_temperate s).1.continuous.continuousOn
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  let V := volume.real (Metric.ball (0 : E) 1)
  have hV : 0 ≤ V := by unfold V; positivity
  refine ⟨r * Real.sqrt V * B, by positivity, fun K hK hK₁ f => ?_⟩
  let m := bumpData (cutoff hK)
  let F := hsMap s (filter (cutoff hK : E → ℝ) f)
  have hF := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have hf := mass_nonneg f
  have hpt : ∀ᵐ ζ : E ∂volume, ‖F ζ‖ ^ 2 ≤ ‖m ζ‖ * (B * mass f) ^ 2 := by
    filter_upwards [hsMap_represents s (filter (cutoff hK : E → ℝ) f)] with ζ hζ
    change ‖(hsMap s _ : Spectrum) ζ‖ ^ 2 ≤ ‖cutoff hK ζ‖ * _
    rw [hζ, weighted_filter (cutoff_growth hK) (cutoff hK).neg, norm_smul]
    by_cases hζr : ζ ∈ Metric.closedBall (0 : E) r
    · have hw : ‖weighted s f ζ‖ ≤ B * mass f := by
        change ‖weight s ζ • (𝓕 (complexify f)) ζ‖ ≤ _
        rw [norm_smul]
        exact mul_le_mul ((hC ζ hζr).trans (le_max_left _ _)) (transform_le_mass f ζ)
          (norm_nonneg _) hB
      rw [mul_pow]
      rw [sq ‖cutoff hK ζ‖]
      exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (by
        rw [Real.norm_of_nonneg (cutoff hK).nonneg]
        exact (cutoff hK).le_one)) (pow_le_pow_left₀ (norm_nonneg _) hw _) (sq_nonneg _)
          (norm_nonneg _)
    · have hle : (cutoff hK).rOut ≤ r := by
        unfold cutoff r
        simp only
        gcongr
        linarith
      rw [(cutoff hK).zero_of_le_dist
        (hle.trans (not_le.mp (mt Metric.mem_closedBall.mpr hζr)).le)]
      simp
  have hsq : ‖F‖ ^ 2 = ∫ ζ, ‖F ζ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
  change ‖F‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hsq]
  refine (integral_mono_ae hF (m.integrable.norm.mul_const _) hpt).trans ?_
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right (bump_mass_le (cutoff hK)) (sq_nonneg _)).trans_eq ?_
  change (cutoff hK).rOut ^ 2 * V * (B * mass f) ^ 2 = _
  rw [mul_pow (r * _ * _ * K), mul_pow (r * _ * B), mul_pow (r * Real.sqrt V),
    mul_pow r, Real.sq_sqrt hV]
  simp only [cutoff, r]
  ring

/-- The norm of the difference is O(K), while the possible increase in
the norm of the initial datum is only O(K²). Both estimates use the
same constant for a given Sobolev order and physical window. -/
theorem compensate_sobolev (ρ : Data) (s : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ K : ℝ, ∀ hK : 0 < K, K ≤ 1 →
      ∀ h : mass (bumpData (cutoff hK)) * mass ρ < 1,
      mass (bumpData (cutoff hK)) * mass ρ ≤ 1 / 2 →
      2 * Real.pi * ‖innerSL ℝ (E := E)‖ * (cutoff hK).rOut ≤ 1 →
      ∀ f : Data, ‖hsMap s (compensate h f)‖ ≤ ‖hsMap s f‖ + A * K ^ 2 * mass f ∧
        ‖hsMap s (compensate h f - f)‖ ≤ A * K * mass f := by
  obtain ⟨B, hB, hclip⟩ := clipped_correction_sobolev ρ s
  obtain ⟨C, hC, hlow⟩ := low_sobolev s
  refine ⟨B + 2 * C, by positivity, fun K hK hK₁ h hm hb f => ?_⟩
  have hf := mass_nonneg f
  have hg := hclip K hK h hm hb f
  constructor
  · refine (compensate_contracts hK h s f).trans ?_
    rw [map_add]
    refine (norm_add_le _ _).trans (add_le_add_right (hg.trans ?_) _)
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have hc : ‖hsMap s (correction h f)‖ ≤ C * K * (2 * mass f) := by
      rw [correction_eq h f]
      refine (hlow K hK hK₁ _).trans (mul_le_mul_of_nonneg_left
        ((correction_mass h f).trans ?_) (by positivity))
      rw [div_le_iff₀ (sub_pos.mpr h)]
      nlinarith [mul_le_mul_of_nonneg_right hm hf]
    let g := SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) (correction h f)
    change ‖hsMap s (f + g - correction h f - f)‖ ≤ _
    rw [sub_right_comm, add_sub_cancel_left, map_sub]
    refine (norm_sub_le _ _).trans ((add_le_add hg hc).trans ?_)
    have hk : K ^ 2 ≤ K := by rw [sq]; exact mul_le_of_le_one_right hK.le hK₁
    refine (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk hB) hf) _).trans_eq ?_
    ring

section PositiveOrders

variable {s : ℝ}

/-- Cauchy–Schwarz on the frequency window replaces the input L¹ norm
by any nonnegative Sobolev norm at a cost of a square root of its area. -/
theorem localized_spectrum_bound (hs : 0 ≤ s) (b : ContDiffBump (0 : E)) (f : Data) :
    (∫ ζ, ‖multiplier (b : E → ℝ) f ζ‖) ≤ Real.sqrt (mass (bumpData b)) * ‖hsMap s f‖ := by
  let m := bumpData b
  let G := 𝓕 (complexify f)
  have ha := (m.memLp 2 (by norm_num) volume).norm
  have hc := (G.memLp 2 (by norm_num) volume).norm
  let a := ha.toLp _
  let c := hc.toLp _
  have haa : ‖a‖ ^ 2 ≤ mass m := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable a)).mp (Lp.memLp a) |>.congr
        (Filter.Eventually.of_forall fun _ => (real_inner_self_eq_norm_sq _).symm)) m.integrable.norm
    filter_upwards [ha.coeFn_toLp] with ζ hζ
    rw [real_inner_self_eq_norm_sq, hζ, Real.norm_of_nonneg (norm_nonneg _), sq]
    apply mul_le_of_le_one_right (norm_nonneg _)
    change ‖b ζ‖ ≤ 1
    rw [Real.norm_of_nonneg b.nonneg]
    exact b.le_one
  have hab : ‖a‖ ≤ Real.sqrt (mass m) := by
    rw [← Real.sqrt_sq (norm_nonneg a)]
    exact Real.sqrt_le_sqrt haa
  have hcc : ‖c‖ ≤ ‖hsMap s f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hc.coeFn_toLp, hsMap_represents s f] with ζ hζ hw
    rw [hζ, hw, Real.norm_of_nonneg (norm_nonneg _)]
    change ‖G ζ‖ ≤ ‖weight s ζ • G ζ‖
    rw [norm_smul, Real.norm_of_nonneg (weight_pos s ζ).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow
      (le_add_of_nonneg_right (sq_nonneg _)) (div_nonneg hs zero_le_two))
  have he : (∫ ζ, ‖multiplier (b : E → ℝ) f ζ‖) = ⟪a, c⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp, hc.coeFn_toLp] with ζ hζ hζ'
    have hb : Function.HasTemperateGrowth (b : E → ℝ) := m.hasTemperateGrowth
    rw [hζ, hζ', multiplier_apply hb, norm_smul, Real.inner_apply]
    rfl
  rw [he]
  refine (le_abs_self _).trans (le_trans ?_ (mul_le_mul hab hcc (norm_nonneg _) (Real.sqrt_nonneg _)))
  exact norm_inner_le_norm (𝕜 := ℝ) a c

/-- A narrow Fourier cutoff controls all unweighted spatial derivatives
by the same Sobolev norm, independently of the order of differentiation. -/
theorem narrow_filter_sobolev (hs : 0 ≤ s) (b : ContDiffBump (0 : E))
    (hb : 2 * Real.pi * ‖innerSL ℝ (E := E)‖ * b.rOut ≤ 1)
    (f : Data) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (filter (b : E → ℝ) f : E → ℝ) x‖ ≤
      Real.sqrt (mass (bumpData b)) * ‖hsMap s f‖ := by
  let F := multiplier (b : E → ℝ) f
  let g := filter (b : E → ℝ) f
  have hg : Function.HasTemperateGrowth (b : E → ℝ) := (bumpData b).hasTemperateGrowth
  have hreal : Complex.ofRealLI ∘ (g : E → ℝ) =
      (𝓕 (F : E → ℂ)) ∘ LinearIsometryEquiv.neg ℝ := by
    change (complexify g : E → ℂ) = _
    rw [filter_inverse hg b.neg, SchwartzMap.fourierInv_coe]
    exact funext (Real.fourierInv_eq_fourier_neg _)
  change ‖iteratedFDeriv ℝ n (g : E → ℝ) x‖ ≤ _
  rw [← Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := (g : E → ℝ))
    (g.smooth'.contDiffAt (x := x)) (i := n) (mod_cast le_top), hreal,
    LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  have ha : AEStronglyMeasurable (F : E → ℂ) volume := F.continuous.aestronglyMeasurable
  rw [Real.iteratedFDeriv_fourier (N := ⊤) (fun k _ => F.integrable_pow_mul volume k) ha le_top]
  refine (Real.norm_fourier_le_integral_norm _ _).trans
    (le_trans ?_ (localized_spectrum_bound hs b f))
  apply integral_mono
    (VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ) (F.integrable_pow_mul volume n) ha).norm
    F.integrable.norm
  intro ζ
  refine (VectorFourier.norm_fourierPowSMulRight_le _ _ ζ n).trans ?_
  rcases le_total ‖ζ‖ b.rOut with hζ|hζ
  · rw [← mul_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity)
      ((mul_le_mul_of_nonneg_left hζ (by positivity)).trans hb))
  · have hzero : F ζ = 0 := by
      unfold F
      rw [multiplier_apply hg, b.zero_of_le_dist (by rwa [dist_zero_right]), zero_smul]
    change _ * ‖F ζ‖ ≤ ‖F ζ‖
    rw [hzero, norm_zero, mul_zero]


/-- At a fixed nonnegative order the feedback can be absorbed directly
in the Sobolev norm, so no separate L¹ bound is needed. -/
theorem narrow_compensate_sobolev (ρ : Data) (hs : 0 ≤ s) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ K : ℝ, ∀ hK : 0 < K, D * K ≤ 1 / 2 →
      ∀ h : mass (bumpData (cutoff hK)) * mass ρ < 1,
      2 * Real.pi * ‖innerSL ℝ (E := E)‖ * (cutoff hK).rOut ≤ 1 →
      ∀ f : Data, ‖hsMap s (compensate h f)‖ ≤ 2 * ‖hsMap s f‖ ∧
        ∀ (n : ℕ) (x : E), ‖iteratedFDeriv ℝ n (correction h f : E → ℝ) x‖ ≤
          2 * Real.sqrt (mass (bumpData (cutoff hK))) * ‖hsMap s f‖ := by
  obtain ⟨A, hA, hclip⟩ := clip_sobolev ρ s
  let r := (2 * Real.pi)⁻¹ * 2
  have hr : 0 ≤ r := by unfold r; positivity
  let V := volume.real (Metric.ball (0 : E) 1)
  have hV : 0 ≤ V := by unfold V; positivity
  refine ⟨A * r * Real.sqrt V, by positivity, fun K hK hsmall h hb f => ?_⟩
  let m := bumpData (cutoff hK)
  have hm : A * Real.sqrt (mass m) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (bump_mass_le (cutoff hK))) hA).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (cutoff hK).rOut_pos.le]
    refine le_trans (le_of_eq ?_) hsmall
    simp only [cutoff, r, V]
    ring
  let g := f + SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) (correction h f)
  have hv (n : ℕ) (x : E) : ‖iteratedFDeriv ℝ n (correction h f : E → ℝ) x‖ ≤
      Real.sqrt (mass m) * ‖hsMap s g‖ := by
    rw [correction_eq h f]
    exact narrow_filter_sobolev hs (cutoff hK) hb g n x
  have hbound : ‖hsMap s g‖ ≤ 2 * ‖hsMap s f‖ := by
    have hv' := hclip _ _ (by positivity) hv
    rw [← mul_assoc] at hv'
    have hhalf := hv'.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
    have hadd : ‖hsMap s g‖ ≤ ‖hsMap s f‖ + 1 / 2 * ‖hsMap s g‖ := by
      calc
        _ = ‖hsMap s f + hsMap s (SchwartzMap.smulLeftCLM ℝ (ρ : E → ℝ) (correction h f))‖ :=
          congrArg norm (map_add _ _ _)
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right hhalf _)
    linarith
  refine ⟨(compensate_contracts hK h s f).trans hbound, fun n x => (hv n x).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)).trans_eq ?_
  change Real.sqrt (mass m) * _ = 2 * Real.sqrt (mass m) * _
  ring

end PositiveOrders

/-- Uniform derivative bounds pass through the complementary physical window. -/
theorem exterior_derivative {m ρ : Data} (h : mass m * mass ρ < 1) (f : Data) {D : ℝ}
    (hg : ∀ (n : ℕ) (x : E), ‖iteratedFDeriv ℝ n (correction h f : E → ℝ) x‖ ≤ D)
    (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n ((compensate h f - f : Data) : E → ℝ) x‖ ≤ exteriorCost ρ n * D := by
  have heq : ((compensate h f - f : Data) : E → ℝ) =
      fun y => (ρ y - 1) • correction h f y := by
    funext y
    change compensate h f y - f y = _
    rw [compensate_apply, smul_eq_mul, add_sub_cancel_left]
  rw [heq]
  have hs' : ContDiff ℝ ∞ (fun y => ρ y - 1) := ρ.smooth'.sub contDiff_const
  refine (norm_iteratedFDeriv_smul_le hs' (correction h f).smooth' x
    (n := n) (mod_cast le_top)).trans ?_
  rw [exteriorCost, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (core_derivative_bound ρ i x) (by positivity))
    (hg _ _) (norm_nonneg _) (by positivity)

/-- Properties of one real continuous linear compensation operator.
The constants C and A are fixed across the range of admissible K. -/
structure ExteriorEstimates (R K : ℝ) (C : ℕ → ℝ) (A : ℝ → ℝ)
    (T : Data →L[ℝ] Data) : Prop where
  agree (f : Data) (x : E) : ‖x‖ ≤ R → T f x = f x
  gap (f : Data) : Gap K (T f)
  parity (f : Data) (p : Bool) : Parity p f → Parity p (T f)
  derivative (f : Data) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n ((T f - f : Data) : E → ℝ) x‖ ≤ C n * K ^ 2 * mass f
  norm (f : Data) (s : ℝ) : ‖hsMap s (T f)‖ ≤ ‖hsMap s f‖ + A s * K ^ 2 * mass f
  error (f : Data) (s : ℝ) : ‖hsMap s (T f - f)‖ ≤ A s * K * mass f
  norm_two (f : Data) : ‖hsMap 2 (T f)‖ ≤ 2 * ‖hsMap 2 f‖
  derivative_two (f : Data) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n ((T f - f : Data) : E → ℝ) x‖ ≤ C n * K * ‖hsMap 2 f‖

/-- The same operator preserves the physical core and gives an exact gap,
uniform derivative estimates and Sobolev control at every real order. -/
theorem exterior_sobolev {R : ℝ} (hR : 0 < R) :
    ∃ (C : ℕ → ℝ) (A : ℝ → ℝ), (∀ n, 0 ≤ C n) ∧ (∀ s, 0 ≤ A s) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, 0 < K → K ≤ δ →
        ∃ T : Data →L[ℝ] Data, ExteriorEstimates R K C A T := by
  let ρ := bumpData (core hR)
  choose A hA hsob using compensate_sobolev ρ
  obtain ⟨D, -, hD⟩ := narrow_compensate_sobolev ρ (show (0 : ℝ) ≤ 2 by norm_num)
  let r := (2 * Real.pi)⁻¹ * 2
  let V := volume.real (Metric.ball (0 : E) 1)
  let C : ℕ → ℝ := fun n => max (2 * exteriorCost ρ n * r ^ 2 * V)
    (2 * exteriorCost ρ n * r * Real.sqrt V)
  have hC : ∀ n, 0 ≤ C n := by
    intro n
    have := exteriorCost_nonneg ρ n
    unfold C r V
    positivity
  let p : ℝ → ℝ := fun k => max
    (2 * Real.pi * ‖innerSL ℝ (E := E)‖ * ((2 * Real.pi)⁻¹ * (2 * k))) (2 * D * k)
  have hp : Continuous p := by unfold p; fun_prop
  have hp0 : p 0 < 1 := by simp [p]
  obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.mp
    ((hp.tendsto 0).eventually (gt_mem_nhds hp0))
  obtain ⟨δ, hδ, hδ'⟩ := small_band ρ
  refine ⟨C, A, hC, hA, min 1 (min δ (d / 2)), lt_min one_pos (lt_min hδ (by positivity)),
    fun K hK hKδ => ?_⟩
  obtain ⟨hK₁, h'⟩ := le_min_iff.mp hKδ
  obtain ⟨hKδ, hKd⟩ := le_min_iff.mp h'
  have hdist : dist K 0 < d := by rw [Real.dist_eq, sub_zero, abs_of_pos hK]; linarith
  have hmax := max_le_iff.mp (show p K ≤ 1 from (h hdist).le)
  have hb : 2 * Real.pi * ‖innerSL ℝ (E := E)‖ * (cutoff hK).rOut ≤ 1 := hmax.1
  have hDK : D * K ≤ 1 / 2 := by linarith [hmax.2]
  have hm := hδ' K hK hKδ
  have hq := hm.trans_lt (by norm_num : (1 : ℝ) / 2 < 1)
  have htwo := hD K hK hDK hq hb
  refine ⟨compensate hq,
    fun f _ hx => compensate_agree hq f (core_one hR hx),
    compensate_gap hq (bump_central _) (fun _ hξ => cutoff_one hK hξ),
    fun _ _ hf hp => compensate_central hq (bump_central _) (bump_central _) (hf hp),
    fun f n x => (quadratic_bound hK hq hm hb f n x).trans ?_,
    fun f s => (hsob s K hK hK₁ hq hm hb f).1,
    fun f s => (hsob s K hK hK₁ hq hm hb f).2,
    fun f => (htwo f).1,
    fun f n x => (exterior_derivative hq f (htwo f).2 n x).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (mass_nonneg _)
  · have hm' : Real.sqrt (mass (bumpData (cutoff hK))) ≤ r * Real.sqrt V * K := by
      refine (Real.sqrt_le_sqrt (bump_mass_le (cutoff hK))).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (cutoff hK).rOut_pos.le]
      simp only [cutoff, r, V]
      ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hK.le) (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm' zero_le_two) (norm_nonneg _))
      (exteriorCost_nonneg _ _)).trans_eq ?_
    ring

/-- One radius threshold works for the entire L¹-bounded trial family.
Taking s = 2 supplies the uniform Sobolev bound used before concentration.
The derivative order and tolerance are chosen before any input datum. -/
theorem uniform_gap_trials {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (s M : ℝ) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, 0 < K → K ≤ δ →
      ∃ T : Data →L[ℝ] Data, ∀ f : Data, mass f ≤ M →
        (∀ x : E, ‖x‖ ≤ R → T f x = f x) ∧ Gap K (T f) ∧
        (∀ p : Bool, Parity p f → Parity p (T f)) ∧
        (∀ i : ℕ, i ≤ n → ∀ x : E, ‖iteratedFDeriv ℝ i ((T f - f : Data) : E → ℝ) x‖ < ε) ∧
        Small s ε (T f - f) ∧ (∀ B : ℝ, Small s B f → Small s (B + ε) (T f)) := by
  obtain ⟨C, A, hC, hA, δ, hδ, h⟩ := exterior_sobolev hR
  let D := ∑ i ∈ Finset.range (n + 1), C i
  have hD : 0 ≤ D := Finset.sum_nonneg (fun i _ => hC i)
  have hAs := hA s
  let p : ℝ → ℝ := fun k => (D + A s) * k * max M 0
  have hp : Continuous p := by unfold p; fun_prop
  have hp0 : p 0 < ε := by simpa [p] using hε
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.mp
    ((hp.tendsto 0).eventually (gt_mem_nhds hp0))
  refine ⟨min 1 (min δ (d / 2)), lt_min one_pos (lt_min hδ (by positivity)),
    fun K hK hKδ => ?_⟩
  obtain ⟨hK₁, h'⟩ := le_min_iff.mp hKδ
  obtain ⟨hKδ, hKd⟩ := le_min_iff.mp h'
  have hk : K ^ 2 ≤ K := by rw [sq]; exact mul_le_of_le_one_right hK.le hK₁
  have hdist : dist K 0 < d := by rw [Real.dist_eq, sub_zero, abs_of_pos hK]; linarith
  have hpK : (D + A s) * K * max M 0 < ε := hd' hdist
  obtain ⟨T, hT⟩ := h K hK hKδ
  refine ⟨T, fun f hf => ⟨hT.agree f, hT.gap f, hT.parity f, ?_, ?_, ?_⟩⟩
  · intro i hi x
    have hfi := mass_nonneg f
    have hci := hC i
    have hiD : C i ≤ D := Finset.single_le_sum (f := C) (fun j _ => hC j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    refine (hT.derivative f i x).trans_lt (lt_of_le_of_lt ?_ hpK)
    exact mul_le_mul (mul_le_mul (hiD.trans (le_add_of_nonneg_right hAs)) hk (sq_nonneg _)
      (by positivity)) (hf.trans (le_max_left _ _)) hfi (by positivity)
  · refine small_iff.mpr ((hT.error f s).trans_lt (lt_of_le_of_lt ?_ hpK))
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) hK.le)
      (hf.trans (le_max_left _ _)) (mass_nonneg _) (by positivity)
  · intro B hB
    refine small_iff.mpr ((hT.norm f s).trans_lt (add_lt_add (small_iff.mp hB) ?_))
    refine lt_of_le_of_lt ?_ hpK
    exact mul_le_mul (mul_le_mul (le_add_of_nonneg_left hD) hk (sq_nonneg _) (by positivity))
      (hf.trans (le_max_left _ _)) (mass_nonneg _) (by positivity)

/-- On H²-bounded trial data, the same transfer and local estimates need
no L¹ bound. The full compensated datum has at most twice the H² norm.
The derivative errors can be prescribed uniformly through any fixed order. -/
theorem uniform_gap_trials_two {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (B : ℝ) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, 0 < K → K ≤ δ →
      ∃ T : Data →L[ℝ] Data, ∀ f : Data, Small 2 B f →
        (∀ x : E, ‖x‖ ≤ R → T f x = f x) ∧ Gap K (T f) ∧
        (∀ p : Bool, Parity p f → Parity p (T f)) ∧ Small 2 (2 * B) (T f) ∧
        ∀ i : ℕ, i ≤ n → ∀ x : E, ‖iteratedFDeriv ℝ i ((T f - f : Data) : E → ℝ) x‖ < ε := by
  obtain ⟨C, _, hC, _, δ, hδ, h⟩ := exterior_sobolev hR
  let D := ∑ i ∈ Finset.range (n + 1), C i
  have hD : 0 ≤ D := Finset.sum_nonneg (fun i _ => hC i)
  let p : ℝ → ℝ := fun k => D * k * B
  have hp : Continuous p := by unfold p; fun_prop
  have hp0 : p 0 < ε := by simpa [p] using hε
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.mp
    ((hp.tendsto 0).eventually (gt_mem_nhds hp0))
  refine ⟨min δ (d / 2), lt_min hδ (by positivity), fun K hK hKδ => ?_⟩
  obtain ⟨hKδ, hKd⟩ := le_min_iff.mp hKδ
  have hdist : dist K 0 < d := by rw [Real.dist_eq, sub_zero, abs_of_pos hK]; linarith
  have hpK : D * K * B < ε := hd' hdist
  obtain ⟨T, hT⟩ := h K hK hKδ
  refine ⟨T, fun f hf => ⟨hT.agree f, hT.gap f, hT.parity f,
    small_iff.mpr ((hT.norm_two f).trans_lt (mul_lt_mul_of_pos_left (small_iff.mp hf)
      (by norm_num))), fun i hi x => ?_⟩⟩
  have hiD : C i ≤ D := Finset.single_le_sum (f := C) (fun j _ => hC j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact (hT.derivative_two f i x).trans_lt ((mul_le_mul (mul_le_mul_of_nonneg_right hiD hK.le)
    (small_iff.mp hf).le (norm_nonneg _) (mul_nonneg hD hK.le)).trans_lt hpK)

end Gsqg.Plane.Frequency
