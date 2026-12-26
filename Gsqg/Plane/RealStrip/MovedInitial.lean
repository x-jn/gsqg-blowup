module

public import Gsqg.Plane.RealStrip.StripMollify
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# The translated initial datum of the real strip

The horizontal cutoff is fixed in the original coordinates. The averaging
disk has radius at most ε/2 in the maximum norm. This leaves room for
translating the actual mollified output while keeping the same support
rectangle, plateau and comparison region.
-/

@[expose] public section
noncomputable section
open MeasureTheory Function Metric Real Set Filter
open scoped Convolution ContDiff Topology
namespace Gsqg.Plane.RealStrip.StripMollify

open Gsqg.StripMollify (initial average kernel kernel_even truncate window profile
  kernel_support_half kernel_mass kernel_nonneg truncate_continuous window_one
  window_zero derivative_le_twice_gradient margins)

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- The cutoff and the mollifier commute with central reflection. -/
theorem initial_reflect (R ε w : ℝ) (W : Field) (z : Point) :
    initial R ε w (fun y => W (-y)) z = initial R ε w W (-z) := by
  simp only [initial, average, convolution_def, smul_neg]
  conv_rhs => rw [← integral_neg_eq_self]
  simp only [kernel_even, ← neg_sub', truncate, window, Prod.fst_neg, mul_neg, profile.neg]

variable {R w ε Q CM : ℝ} {W : Field} {a : Point}

/-- All points used in the average remain strictly within 1/10 of the
original center in each coordinate. The gradient estimate can still use
the sharper ε/2 distance from the translated center. -/
private theorem moved_average (h : Slice W) (hw : 0 < w)
    (hε : 0 < ε) (hs : ε < 1/10) (ha : ‖a‖ ≤ 1/100) (z : Point)
    {d c : ℝ} (hd : 0 ≤ d)
    (ht : ∀ y ∈ ball (w⁻¹ • z + a) (ε / 2),
      |y.1| < |z.1| / w + 1/10 → |z.1| / w < |y.1| + 1/10 →
      |y.2| < |z.2| / w + 1/10 → |z.2| / w < |y.2| + 1/10 →
      |truncate R W y - c| ≤ d) :
    |initial R ε w W (z + w • a) - c| ≤ d := by
  rw [initial, smul_add, inv_smul_smul₀ hw.ne', ← Real.dist_eq]
  apply dist_convolution_le hd (kernel_support_half hε) (kernel_nonneg ε)
    (kernel_mass hε) (truncate_continuous h.regular.continuous R).aestronglyMeasurable
  intro y hy
  have hb : dist y (w⁻¹ • z) < 1/10 := by
    refine (dist_triangle y (w⁻¹ • z + a) (w⁻¹ • z)).trans_lt ?_
    rw [dist_eq_norm_sub (w⁻¹ • z + a), add_sub_cancel_left]
    exact (add_lt_add_of_lt_of_le (mem_ball.mp hy) ha).trans (by linarith)
  rw [dist_eq_norm_sub, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs,
    Real.norm_eq_abs, max_lt_iff] at hb
  have h₁ := abs_lt.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans_lt hb.1)
  have h₂ := abs_lt.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans_lt hb.2)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← div_eq_inv_mul,
    abs_div, abs_of_pos hw] at h₁ h₂
  rw [Real.dist_eq]
  exact ht y hy (by linarith) (by linarith) (by linarith) (by linarith)

theorem moved_vanish (h : Slice W) (hR : 1 ≤ R) (hw : 0 < w)
    (hε : 0 < ε) (hs : ε < 1/10) (ha : ‖a‖ ≤ 1/100) (z : Point)
    (hz : R*w ≤ |z.1| ∨ 5/4*w ≤ |z.2|) :
    initial R ε w W (z + w • a) = 0 := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply moved_average h hw hε hs ha z le_rfl
  intro y _ _ hx _ hy
  rcases hz with hz | hz
  · have hx' := (le_div_iff₀ hw).mpr hz
    rw [truncate, window_zero hR (x := y) (by linarith), zero_mul, sub_self, abs_zero]
  · have hy' := (le_div_iff₀ hw).mpr hz
    rw [truncate, h.vanish y (by linarith), mul_zero, sub_self, abs_zero]

theorem moved_plateau (h : Slice W) (hR : 1 ≤ R) (hw : 0 < w)
    (hε : 0 < ε) (hs : ε < 1/10) (ha : ‖a‖ ≤ 1/100) (z : Point)
    (hz : |z.1| ≤ 1/2*R*w) (hz' : |z.2| ≤ 3/4*w) :
    initial R ε w W (z + w • a) = 1 := by
  have hx := (div_le_iff₀ hw).mpr hz
  have hy := (div_le_iff₀ hw).mpr hz'
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply moved_average h hw hε hs ha z le_rfl
  intro y _ h₁ _ h₂ _
  rw [truncate, window_one hR (x := y) (by linarith), h.plateau y (by linarith),
    one_mul, sub_self, abs_zero]

theorem moved_gradient_error (h : Slice W) (hR : 1 ≤ R) (hw : 0 < w)
    (hε : 0 < ε) (hs : ε < 1/10) (ha : ‖a‖ ≤ 1/100) (z : Point)
    (hz : |z.1| ≤ 1/2*R*w) (hd : ∀ x, gradSize W x ≤ Q) :
    |initial R ε w W (z + w • a) - W (w⁻¹ • z + a)| ≤ Q * ε := by
  have hx := (div_le_iff₀ hw).mpr hz
  have hQ : 0 ≤ Q := (Real.sqrt_nonneg _).trans (hd 0)
  apply moved_average h hw hε hs ha z (mul_nonneg hQ hε.le)
  intro y hy h₁ _ _ _
  rw [truncate, window_one hR (x := y) (by linarith), one_mul, ← Real.norm_eq_abs]
  have hb := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h.regular.differentiable one_ne_zero x)
    (fun x _ => (derivative_le_twice_gradient W x).trans (mul_le_mul_of_nonneg_left (hd x) zero_le_two))
    (mem_univ (w⁻¹ • z + a)) (mem_univ y)
  exact hb.trans ((mul_le_mul_of_nonneg_left (mem_ball_iff_norm.mp hy).le
    (by positivity)).trans_eq (by ring))

/-- Translation by a small strip-coordinate offset preserves every bound
in (S3). The comparison is with the translated initial slice. -/
theorem S3.moved {m : ℕ} {C : ℕ → ℝ}
    (hq : S3 R w (Q^CM) m C W (initial R (exp (-4 * Q^CM)) w W))
    (hR : 1 ≤ R) (hw : 0 < w) (hQ : 1 ≤ Q) (hCM : 1 ≤ CM)
    (h : Slice W) (hd : ∀ x, gradSize W x ≤ Q) (ha : ‖a‖ ≤ 1/100) :
    S3 R w (Q^CM) m C (fun z => W (z + a))
      (fun z => initial R (exp (-4 * Q^CM)) w W (z + w • a)) := by
  have he := Real.exp_pos (-4 * Q^CM)
  obtain ⟨hm, herr⟩ := margins hQ hCM
  refine ⟨hq.smooth.comp (contDiff_id.add contDiff_const),
    hq.compact.comp_homeomorph (Homeomorph.addRight (w • a)),
    fun z => hq.range (z + w • a), moved_vanish h hR hw he hm ha,
    moved_plateau h hR hw he hm ha,
    fun z hz => (moved_gradient_error h hR hw he hm ha z hz hd).trans herr, ?_, ?_⟩
  · intro i hi z
    rw [iteratedFDeriv_comp_add_right]
    exact hq.finite_order i hi _
  · intro i z
    rw [iteratedFDeriv_comp_add_right]
    exact hq.all_orders i _

/-- The symmetric case recovers the original (S3). -/
theorem S3.with_even {M : ℝ} {m : ℕ} {C : ℕ → ℝ} {q : Field}
    (h : S3 R w M m C W q) (he : ∀ z, q (-z) = q z) :
    Gsqg.StripMollify.S3 R w M m C W q :=
  ⟨h.smooth, h.compact, he, h.range, h.vanish, h.plateau, h.error,
    h.finite_order, h.all_orders⟩

/-! ## Joint continuity in the data and the offset -/

/-- Uniform convergence is stable under a moving translation as soon as
the limit function is uniformly continuous. -/
theorem tendstoUniformly_moved {ι E : Type*} [PseudoMetricSpace E] {l : Filter ι}
    {F : ι → Point → E} {f : Point → E} {b : ι → Point}
    (h : TendstoUniformly F f l) (hf : UniformContinuous f) (hb : Tendsto b l (𝓝 a)) :
    TendstoUniformly (fun i z => F i (z + b i)) (fun z => f (z + a)) l := by
  refine Metric.tendstoUniformly_iff.mpr ?_
  intro δ hδ
  obtain ⟨r, hr, hm⟩ := Metric.uniformContinuous_iff.mp hf _ (half_pos hδ)
  filter_upwards [Metric.tendsto_nhds.mp hb _ hr,
    Metric.tendstoUniformly_iff.mp h _ (half_pos hδ)] with i hi hi' z
  have hz : dist (z + a) (z + b i) < r := by rw [dist_add_left, dist_comm]; exact hi
  exact (dist_triangle _ (f (z + b i)) _).trans_lt
    ((add_lt_add (hm hz) (hi' _)).trans_eq (add_halves δ))

/-- Translation preserves convergence of every spatial jet of compact
smooth functions. Only compact support of the limit is needed. -/
theorem tendstoUniformly_moved_jet {ι : Type*} {l : Filter ι} {q : ι → Field}
    {b : ι → Point} {k : ℕ}
    (hs : ContDiff ℝ ∞ W) (hc : HasCompactSupport W)
    (hj : TendstoUniformly (fun i => iteratedFDeriv ℝ k (q i)) (iteratedFDeriv ℝ k W) l)
    (hb : Tendsto b l (𝓝 a)) (w : ℝ) :
    TendstoUniformly (fun i => iteratedFDeriv ℝ k (fun z => q i (z + w • b i)))
      (iteratedFDeriv ℝ k (fun z => W (z + w • a))) l := by
  simp only [iteratedFDeriv_comp_add_right']
  exact tendstoUniformly_moved hj ((hc.iteratedFDeriv k).uniformContinuous_of_continuous
    (hs.continuous_iteratedFDeriv (by simp))) (hb.const_smul w)

/-- Local uniform convergence of the real input slices and convergence
of the offsets give uniform convergence of each translated output jet. -/
theorem moved_continuous_dependence {ι : Type*} {l : Filter ι}
    {V : ι → Field} {b : ι → Point}
    (h : Slice W) (hv : ∀ n, Slice (V n)) (hR : 1 ≤ R) (hw : 0 < w)
    (hε : 0 < ε) (hs : ε < 1/10) (hc : TendstoLocallyUniformly V W l)
    (hb : Tendsto b l (𝓝 a)) (k : ℕ) :
    TendstoUniformly (fun n => iteratedFDeriv ℝ k (fun z =>
      initial R ε w (V n) (z + w • b n)))
      (iteratedFDeriv ℝ k (fun z => initial R ε w W (z + w • a))) l :=
  tendstoUniformly_moved_jet (q := fun n => initial R ε w (V n))
    (Gsqg.StripMollify.initial_smooth h.regular.continuous R w hε)
    (initial_compact h hR hw hε hs) (initial_continuous_dependence h hv hR hw hε hc k) hb w

section
variable {X : Type*} [TopologicalSpace X] {q : X → Field} {b : X → Point}

theorem moved_jets (hs : ∀ x, ContDiff ℝ ∞ (q x)) (hc : ∀ x, HasCompactSupport (q x))
    (hj : ∀ k, Continuous fun x => UniformFun.ofFun (iteratedFDeriv ℝ k (q x)))
    (hb : Continuous b) (w : ℝ) (k : ℕ) :
    Continuous fun x => UniformFun.ofFun (iteratedFDeriv ℝ k (fun z => q x (z + w • b x))) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact UniformFun.tendsto_iff_tendstoUniformly.mpr
    (tendstoUniformly_moved_jet (q := q) (k := k) (hs x) (hc x)
      (UniformFun.tendsto_iff_tendstoUniformly.mp ((hj k).tendsto x)) (hb.tendsto x) w)

theorem moved_value (hs : ∀ x, ContDiff ℝ ∞ (q x)) (hc : ∀ x, HasCompactSupport (q x))
    (hj : ∀ k, Continuous fun x => UniformFun.ofFun (iteratedFDeriv ℝ k (q x)))
    (hb : Continuous b) (w : ℝ) (z : Point) :
    Continuous fun x => q x (z + w • b x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h := (tendstoUniformly_moved_jet (q := q) (k := 0) (hs x) (hc x)
    (UniformFun.tendsto_iff_tendstoUniformly.mp ((hj 0).tendsto x)) (hb.tendsto x) w).tendsto_at z
  have h₁ := ((continuousMultilinearCurryFin0 ℝ Point ℝ).continuous.tendsto
    (iteratedFDeriv ℝ 0 (fun y => q x (y + w • b x)) z)).comp h
  change Tendsto (fun y => q y (z + w • b y)) (𝓝 x) (𝓝 (q x (z + w • b x)))
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using h₁

end

end Gsqg.Plane.RealStrip.StripMollify
