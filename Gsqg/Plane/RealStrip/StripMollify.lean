module

public import Gsqg.StripMollify

/-!
# Mollification of real slices

Use the same cutoff, mollifier and rescaling as in the ordinary strip.
Only range, regularity and the two vertical margins enter the estimates.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Metric Real Set ContinuousLinearMap
open scoped Convolution ContDiff
namespace Gsqg.Plane.RealStrip.StripMollify

open Gsqg.StripMollify (initial truncate profile window average kernel omega
  window_one window_zero kernel_support kernel_nonneg kernel_mass kernel_support_half
  truncate_continuous derivative_le_twice_gradient fixedBound fixed_bound_of_truncated
  truncate_derivative initial_derivative_norm derivative_conv kernel_smooth truncate_smooth
  uniformBound initial_smooth margins fixedBound_exp initial_sub fixedBound_nonneg)

variable {w R ε : ℝ} {W : Field}

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- The hypotheses on the initial slice from the early interval. The
vertical margins are stronger than (S1) alone. -/
structure Slice (W : Field) : Prop where
  regular : ContDiff ℝ 1 W
  range : ∀ x, W x ∈ Icc (0 : ℝ) 1
  plateau : ∀ x, |x.2| ≤ 17/20 → W x = 1
  vanish : ∀ x, 23/20 ≤ |x.2| → W x = 0

theorem truncate_range (h : Slice W) (R : ℝ) (x : Point) :
    truncate R W x ∈ Icc (0 : ℝ) 1 := by
  have hw : window R x ∈ Icc (0 : ℝ) 1 := ⟨profile.nonneg, profile.le_one⟩
  exact ⟨mul_nonneg hw.1 (h.range x).1,
    (mul_le_of_le_one_left (h.range x).1 hw.2).trans (h.range x).2⟩

theorem truncate_compact (h : Slice W) (hR : 1 ≤ R) : HasCompactSupport (truncate R W) := by
  refine exists_compact_iff_hasCompactSupport.mp
    ⟨closedBall 0 (R + 2), isCompact_closedBall _ _, fun x hx => ?_⟩
  by_cases h₁ : 9/10 * R ≤ |x.1|
  · rw [truncate, window_zero hR h₁, zero_mul]
  by_cases h₂ : 23/20 ≤ |x.2|
  · rw [truncate, h.vanish x h₂, mul_zero]
  exfalso
  apply hx
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (by linarith) (by linarith)

private theorem average_near (h : Slice W) (hε : 0 < ε) {x : Point} {d c : ℝ}
    (hd : 0 ≤ d) (hne : ∀ y ∈ ball x ε, |truncate R W y - c| ≤ d) :
    |average R ε W x - c| ≤ d := by
  simp only [← Real.dist_eq] at hne ⊢
  exact dist_convolution_le hd (kernel_support hε) (kernel_nonneg ε) (kernel_mass hε)
    (truncate_continuous h.regular.continuous R).aestronglyMeasurable hne

theorem initial_range (h : Slice W) (R w : ℝ) (hε : 0 < ε) (z : Point) :
    initial R ε w W z ∈ Icc (0 : ℝ) 1 := by
  have hdist : |average R ε W (w⁻¹ • z) - 1/2| ≤ 1/2 := by
    apply average_near h hε (by norm_num)
    intro y _
    obtain ⟨ha, hb⟩ := truncate_range h R y
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨ha, hb⟩ := abs_le.mp hdist
  unfold initial
  exact ⟨by linarith, by linarith⟩

private theorem perturb {x y : Point} (hy : y ∈ ball x ε) :
    (|y.1| < |x.1| + ε ∧ |x.1| < |y.1| + ε) ∧
    (|y.2| < |x.2| + ε ∧ |x.2| < |y.2| + ε) := by
  rw [mem_ball_iff_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hy
  have h1 := abs_lt.mp ((abs_abs_sub_abs_le_abs_sub y.1 x.1).trans_lt hy.1)
  have h2 := abs_lt.mp ((abs_abs_sub_abs_le_abs_sub y.2 x.2).trans_lt hy.2)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem scale_fst (hw : 0 < w) (z : Point) :
    |(w⁻¹ • z).1| = |z.1| / w := by
  change |w⁻¹ * z.1| = _
  rw [abs_mul, abs_of_pos (inv_pos.mpr hw), div_eq_inv_mul]

private theorem scale_snd (hw : 0 < w) (z : Point) :
    |(w⁻¹ • z).2| = |z.2| / w := by
  change |w⁻¹ * z.2| = _
  rw [abs_mul, abs_of_pos (inv_pos.mpr hw), div_eq_inv_mul]

theorem initial_plateau (h : Slice W) (hR : 1 ≤ R) (hw : 0 < w)
    (hε : 0 < ε) (hs : ε < 1/10) {z : Point}
    (hz : |z.1| ≤ 1/2 * R * w) (hz' : |z.2| ≤ 3/4 * w) : initial R ε w W z = 1 := by
  have hx : |(w⁻¹ • z).1| ≤ 1/2 * R := by rw [scale_fst hw, div_le_iff₀ hw]; exact hz
  have hx' : |(w⁻¹ • z).2| ≤ 3/4 := by rw [scale_snd hw, div_le_iff₀ hw]; exact hz'
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply average_near h hε le_rfl
  intro y hy
  obtain ⟨⟨h1,_⟩, ⟨h2,_⟩⟩ := perturb hy
  rw [truncate, window_one hR (x := y) (by linarith), h.plateau y (by linarith),
    one_mul, sub_self, abs_zero]

theorem initial_vanish (h : Slice W) (hR : 1 ≤ R) (hw : 0 < w)
    (hε : 0 < ε) (hs : ε < 1/10) {z : Point}
    (hz : R * w ≤ |z.1| ∨ 5/4 * w ≤ |z.2|) : initial R ε w W z = 0 := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply average_near h hε le_rfl
  intro y hy
  obtain ⟨⟨_,h1⟩, ⟨_,h2⟩⟩ := perturb hy
  rcases hz with hz | hz
  · have hx : R ≤ |(w⁻¹ • z).1| := by rw [scale_fst hw, le_div_iff₀ hw]; exact hz
    rw [truncate, window_zero hR (x := y) (by linarith), zero_mul, sub_self, abs_zero]
  · have hx : 5/4 ≤ |(w⁻¹ • z).2| := by rw [scale_snd hw, le_div_iff₀ hw]; exact hz
    rw [truncate, h.vanish y (by linarith), mul_zero, sub_self, abs_zero]

theorem initial_compact (h : Slice W) (hR : 1 ≤ R) (hw : 0 < w)
    (hε : 0 < ε) (hs : ε < 1/10) : HasCompactSupport (initial R ε w W) := by
  refine exists_compact_iff_hasCompactSupport.mp
    ⟨closedBall 0 (max (R*w) (5/4*w)), isCompact_closedBall _ _, fun z hz =>
      initial_vanish h hR hw hε hs ?_⟩
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hz
  by_contra! hc
  exact hz (max_le (hc.1.le.trans (le_max_left _ _)) (hc.2.le.trans (le_max_right _ _)))

/-- Using radius ε/2 in the maximum norm exactly compensates for the factor
two in the preceding derivative estimate. -/
theorem initial_gradient_error (h : Slice W) (hR : 1 ≤ R) (hw : 0 < w)
    (hε : 0 < ε) (hs : ε < 1/10) {z : Point} (hz : |z.1| ≤ 1/2 * R * w)
    {K : ℝ} (hK : ∀ x, gradSize W x ≤ K) :
    |initial R ε w W z - W (w⁻¹ • z)| ≤ K * ε := by
  have hx : |(w⁻¹ • z).1| ≤ 1/2 * R := by rw [scale_fst hw, div_le_iff₀ hw]; exact hz
  have hK' : 0 ≤ K := (Real.sqrt_nonneg _).trans (hK 0)
  rw [← Real.dist_eq]
  apply dist_convolution_le (mul_nonneg hK' hε.le) (kernel_support_half hε)
    (kernel_nonneg ε) (kernel_mass hε)
    (truncate_continuous h.regular.continuous R).aestronglyMeasurable
  intro y hy
  have h1 := (perturb hy).1.1
  rw [truncate, window_one hR (x := y) (by linarith), one_mul, dist_eq_norm_sub]
  have hb := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h.regular.differentiable one_ne_zero x)
    (fun x _ => (derivative_le_twice_gradient W x).trans (mul_le_mul_of_nonneg_left (hK x) zero_le_two))
    (mem_univ (w⁻¹ • z)) (mem_univ y)
  apply hb.trans
  exact (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.mp hy).le (by positivity)).trans_eq (by ring)

theorem initial_fixed_bound (h : Slice W) (R : ℝ) (hw : 0 < w) (hε : 0 < ε)
    (k : ℕ) (z : Point) :
    w^k * ‖iteratedFDeriv ℝ k (initial R ε w W) z‖ ≤ fixedBound k ε := by
  have hb (x : Point) : ‖truncate R W x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (truncate_range h R x).1]
    exact (truncate_range h R x).2
  simpa only [one_mul] using fixed_bound_of_truncated h.regular.continuous R hw hε hb k z

/-- Differentiate the truncated slice at orders paid for by the early
bounds. There is no dependence on the support radius or on the mollifier scale. -/
theorem initial_uniform_bound {m : ℕ} (h : Slice W) (hs : ContDiff ℝ m W) (hR : 1 ≤ R)
    (hw : 0 < w) (hε : 0 < ε) {C : ℕ → ℝ}
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i W x‖ ≤ C i)
    (k : ℕ) (hk : k ≤ m) (z : Point) :
    w^k * ‖iteratedFDeriv ℝ k (initial R ε w W) z‖ ≤ uniformBound C k := by
  have hc : ContDiff ℝ k W := hs.of_le (by exact_mod_cast hk)
  have hb := truncate_derivative hc hR (C := C) (fun i hi => hC i (hi.trans hk))
  have hvan := truncate_compact h hR
  rw [initial_derivative_norm hs.continuous R hw hε]
  apply (derivative_conv _ (kernel_smooth ε).continuous k (w⁻¹ • z) hvan
    (truncate_smooth hc R)).trans
  have hi := integrable_of_integral_eq_one (kernel_mass hε)
  refine (integral_mono_of_nonneg
    (ae_of_all _ (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (hi.norm.mul_const (uniformBound C k)) (ae_of_all _ (fun t =>
      mul_le_mul_of_nonneg_left (hb (w⁻¹ • z - t)) (norm_nonneg _)))).trans ?_
  simp only [integral_mul_const, Real.norm_of_nonneg (kernel_nonneg ε _), kernel_mass hε, one_mul]
  exact le_rfl

/-- The spatial conclusions of (S3) on the plane. The finite-order constant
uses only the bounds supplied at orders up to i. The all-orders constant
uses the fixed mollifier and M, independently of the early data. -/
structure S3 (R w M : ℝ) (m : ℕ) (C : ℕ → ℝ) (W q : Field) : Prop where
  smooth : ContDiff ℝ ∞ q
  compact : HasCompactSupport q
  range : ∀ z, q z ∈ Icc (0:ℝ) 1
  vanish : ∀ z, R*w ≤ |z.1| ∨ 5/4*w ≤ |z.2| → q z = 0
  plateau : ∀ z, |z.1| ≤ 1/2*R*w → |z.2| ≤ 3/4*w → q z = 1
  error : ∀ z, |z.1| ≤ 1/2*R*w → |q z - W (w⁻¹ • z)| ≤ exp (-2*M)
  finite_order : ∀ i ≤ m, ∀ z, w^i * ‖iteratedFDeriv ℝ i q z‖ ≤ uniformBound C i
  all_orders : ∀ (i : ℕ) z, w^i * ‖iteratedFDeriv ℝ i q z‖ ≤
    (∫ y, ‖iteratedFDeriv ℝ i omega y‖) * exp (4 * i * M)

theorem initial_s3 {Q CM : ℝ} {m : ℕ} {C : ℕ → ℝ}
    (hR : 1 ≤ R) (hw : 0 < w) (hQ : 1 ≤ Q) (hCM : 1 ≤ CM)
    (h : Slice W) (hd : ∀ x, gradSize W x ≤ Q)
    (hs : ContDiff ℝ m W) (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i W x‖ ≤ C i) :
    S3 R w (Q^CM) m C W (initial R (exp (-4 * Q^CM)) w W) := by
  have he := Real.exp_pos (-4 * Q^CM)
  obtain ⟨hm, herr⟩ := margins hQ hCM
  refine ⟨initial_smooth h.regular.continuous R w he, initial_compact h hR hw he hm,
    initial_range h R w he, fun _ => initial_vanish h hR hw he hm,
    fun _ => initial_plateau h hR hw he hm, fun _ hz => (initial_gradient_error h hR hw he hm hz hd).trans herr,
    initial_uniform_bound h hs hR hw he hC, fun i z => ?_⟩
  rw [← fixedBound_exp]
  exact initial_fixed_bound h R hw he i z

/-- Input for the central-cell comparison in ou:C3. The comparison here
is still between two functions on the plane. -/
theorem S3.center_error {M : ℝ} {m : ℕ} {C : ℕ → ℝ} {q : Field}
    (h : S3 R w M m C W q) (x : Point) (hx : |x.1| ≤ R / 2 * w) :
    |q x - W (w⁻¹ • x)| ≤ exp (-2*M) :=
  h.error x (by rw [show (1:ℝ)/2 * R = R/2 by ring]; exact hx)

/-- A single compact set works for every datum at fixed scales. -/
theorem S3.common_support {M : ℝ} {m : ℕ} {C : ℕ → ℝ} {q : Field}
    (h : S3 R w M m C W q) :
    tsupport q ⊆ closedBall 0 (max (R*w) (5/4*w)) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have hm : ¬ (R*w ≤ |x.1| ∨ 5/4*w ≤ |x.2|) := fun hv => hx (h.vanish x hv)
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  push Not at hm
  exact max_le_max hm.1.le hm.2.le

/-! ## Continuous dependence in (S5) at fixed scale -/

theorem derivative_difference {V : Field} (h : Slice W) (hv : Slice V)
    (hR : 1 ≤ R) (hw : 0 < w) (hε : 0 < ε)
    {d : ℝ} (hd : 0 ≤ d) (he : ∀ x ∈ closedBall (0 : Point) (R+2), dist (W x) (V x) ≤ d)
    (k : ℕ) (z : Point) :
    dist (iteratedFDeriv ℝ k (initial R ε w W) z)
      (iteratedFDeriv ℝ k (initial R ε w V) z) ≤ d * (fixedBound k ε / w ^ k) := by
  have hs {U : Field} (hu : Slice U) : ContDiffAt ℝ k (initial R ε w U) z :=
    ((initial_smooth hu.regular.continuous R w hε).of_le (by simp)).contDiffAt
  rw [dist_eq_norm_sub, ← iteratedFDeriv_sub_apply (hs h) (hs hv),
    initial_sub h.regular.continuous hv.regular.continuous R w hε,
    ← mul_div_assoc, le_div_iff₀ (pow_pos hw k), mul_comm _ (w^k)]
  refine fixed_bound_of_truncated (h.regular.continuous.sub hv.regular.continuous) R hw hε ?_ k z
  intro x
  by_cases hx : x ∈ closedBall (0 : Point) (R+2)
  · have hm : ‖window R x‖ ≤ 1 :=
      (Real.norm_of_nonneg (show 0 ≤ window R x from profile.nonneg)).trans_le profile.le_one
    rw [truncate, Pi.sub_apply, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans (by simpa [dist_eq_norm_sub] using he x hx)
  · have ha : 9/10 * R ≤ |x.1| ∨ 23/20 ≤ |x.2| := by
      rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hx
      by_contra! hc
      exact hx (max_le (by linarith) (by linarith))
    rcases ha with ha | ha
    · simpa only [truncate, window_zero hR ha, zero_mul, norm_zero] using hd
    · simpa only [truncate, Pi.sub_apply, h.vanish x ha, hv.vanish x ha,
        sub_self, mul_zero, norm_zero] using hd

/-- Local uniform convergence suffices because only one compact set is
sampled at fixed scale. Every derivative converges uniformly on the plane. -/
theorem initial_continuous_dependence {ι : Type*} {l : Filter ι} {V : ι → Field}
    (h : Slice W) (hv : ∀ n, Slice (V n)) (hR : 1 ≤ R) (hw : 0 < w)
    (hε : 0 < ε) (hc : TendstoLocallyUniformly V W l) (k : ℕ) :
    TendstoUniformly (fun n => iteratedFDeriv ℝ k (initial R ε w (V n)))
      (iteratedFDeriv ℝ k (initial R ε w W)) l := by
  have hh := tendstoLocallyUniformly_iff_forall_isCompact.mp hc _ (isCompact_closedBall 0 (R+2))
  refine Metric.tendstoUniformly_iff.mpr ?_
  intro δ hδ
  let A := fixedBound k ε / w ^ k
  have hA : 0 ≤ A := div_nonneg (fixedBound_nonneg _ hε) (pow_nonneg hw.le _)
  have ha : 0 < δ / (A + 1) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh _ ha] with n hn z
  exact (derivative_difference h (hv n) hR hw hε ha.le (fun x hx => (hn x hx).le) k z).trans_lt
    ((mul_lt_mul_of_pos_left (lt_add_one A) ha).trans_eq (div_mul_cancel₀ δ (by positivity)))

end Gsqg.Plane.RealStrip.StripMollify
