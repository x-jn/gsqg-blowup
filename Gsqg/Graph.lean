module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

/-!
# Estimates for graph functions, §4.7

Here the compact space E is the union of the two closed vertical intervals. A graph
and its vertical derivatives have values in C(E, ℂ). The time evolution at each
point contains a purely imaginary multiple of that same derivative. We allow
absolutely continuous trajectories and an equation valid almost everywhere in
time. In particular no time continuity of the source is needed.
-/

noncomputable section

namespace Gsqg.Graph

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

/-- The rotation term in the graph equation makes no contribution to the radial velocity. -/
theorem rotation_inner (z r : ℂ) (ω : ℝ) :
    ⟪z, -(ω : ℂ) * Complex.I * z + r⟫ = ⟪z, r⟫ := by
  rw [inner_add_right]
  have hc : ⟪z, -(ω : ℂ) * Complex.I * z⟫ = 0 := by
    change ((-(ω : ℂ) * Complex.I * z) * (starRingEnd ℂ) z).re = 0
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hc, zero_add]

/-- A pointwise rate bound including the case where the graph value vanishes. -/
theorem radial_deriv_le {f : ℝ → ℂ} {s ω : ℝ} {r : ℂ}
    (hf : HasDerivAt f (-(ω : ℂ) * Complex.I * f s + r) s)
    (hd : DifferentiableAt ℝ (fun u => ‖f u‖) s) :
    |deriv (fun u => ‖f u‖) s| ≤ ‖r‖ := by
  by_cases hs : f s = 0
  · have hmin : IsLocalMin (fun u => ‖f u‖) s := by
      exact Eventually.of_forall fun u => by simp [hs]
    rw [hmin.deriv_eq_zero, abs_zero]
    exact norm_nonneg _
  have h := hf.norm_sq.unique (hd.hasDerivAt.pow 2)
  rw [rotation_inner] at h
  have hid : ⟪f s, r⟫ = ‖f s‖ * deriv (fun u => ‖f u‖) s := by
    norm_num at h ⊢
    linarith
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hs)
  simpa only [hid, abs_mul, abs_norm] using abs_real_inner_le_norm (f s) r

/-- Absolute variation between the endpoints, valid for either time direction.
The majorant may depend on time but need only be integrable. -/
theorem radial_variation {a b : ℝ} (hab : a ≤ b)
    {f r : ℝ → ℂ} {ω M : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hM : IntervalIntegrable M volume a b)
    (he : ∀ᵐ s, s ∈ Icc a b →
      HasDerivAt f (-(ω s : ℂ) * Complex.I * f s + r s) s ∧ ‖r s‖ ≤ M s) :
    |‖f b‖ - ‖f a‖| ≤ ∫ s in a..b, M s := by
  have hg : AbsolutelyContinuousOnInterval (fun u => ‖f u‖) a b :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hf
  rw [← hg.integral_deriv_eq_sub]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  apply intervalIntegral.integral_mono_ae_restrict hab hg.intervalIntegrable_deriv.abs hM
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [he, hg.ae_differentiableAt] with s hs hd h
  exact (radial_deriv_le (hs h).1 (hd (by rwa [uIcc_of_le hab]))).trans (hs h).2

variable {E : Type*} [TopologicalSpace E] [CompactSpace E] [Nonempty E]

/-- Taking the supremum over the vertical coordinate costs no additional factor. -/
theorem sup_variation {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → C(E, ℂ)} {R : ℝ → E → ℂ} {ω : ℝ → E → ℝ} {M : ℝ → ℝ}
    (hf : ∀ y, AbsolutelyContinuousOnInterval (fun s => F s y) a b)
    (hM : IntervalIntegrable M volume a b)
    (he : ∀ y, ∀ᵐ s, s ∈ Icc a b →
      HasDerivAt (fun t => F t y) (-(ω s y : ℂ) * Complex.I * F s y + R s y) s ∧
      ‖R s y‖ ≤ M s) :
    |‖F b‖ - ‖F a‖| ≤ ∫ s in a..b, M s := by
  have hy (y : E) := radial_variation hab (r := fun t => R t y)
    (ω := fun t => ω t y) (hf y) hM (he y)
  apply abs_sub_le_iff.mpr
  constructor
  · apply sub_le_iff_le_add.mpr
    rw [ContinuousMap.norm_le_of_nonempty]
    intro y
    exact (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (hy y)).1).trans
      (add_le_add le_rfl ((F a).norm_coe_le_norm y))
  · apply sub_le_iff_le_add.mpr
    rw [ContinuousMap.norm_le_of_nonempty]
    intro y
    exact (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (hy y)).2).trans
      (add_le_add le_rfl ((F b).norm_coe_le_norm y))

/-- The differentiated equation of Lemma 4.7 at one order. The term W includes
the convolution and commutators, but excludes the source iκN. Taking W bounded
by Cκ^α times the energy norm gives (4.14). At positive order i use the bound
Cᵢ κ(1+B) times the preceding graph norm. In particular i=1 gives (4.15). -/
theorem order_estimate {a b : ℝ} (hab : a ≤ b)
    {F N : ℝ → C(E, ℂ)} {W : ℝ → E → ℂ} {ω : ℝ → E → ℝ} {κ M : ℝ → ℝ}
    (hf : ∀ y, AbsolutelyContinuousOnInterval (fun s => F s y) a b)
    (hM : IntervalIntegrable (fun t => M t + κ t * ‖N t‖) volume a b)
    (hκ : ∀ t ∈ Icc a b, 0 ≤ κ t)
    (he : ∀ y, ∀ᵐ s, s ∈ Icc a b →
      HasDerivAt (fun t => F t y)
        (-(ω s y : ℂ) * Complex.I * F s y +
          (W s y + Complex.I * (κ s : ℂ) * N s y)) s ∧
      ‖W s y‖ ≤ M s) :
    |‖F b‖ - ‖F a‖| ≤ ∫ t in a..b, M t + κ t * ‖N t‖ := by
  apply sup_variation hab (ω := ω)
    (R := fun s y => W s y + Complex.I * (κ s : ℂ) * N s y) hf hM
  intro y
  filter_upwards [he y] with s hs h
  refine ⟨(hs h).1, (norm_add_le _ _).trans (add_le_add (hs h).2 ?_)⟩
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hκ s h)]
  exact mul_le_mul_of_nonneg_left ((N s).norm_coe_le_norm y) (hκ s h)

/-- Sum norm of the vertical jet through order m, including the function itself.
Here F i t is the i-th derivative at time t, viewed as a function of y. -/
def jetNorm (F : ℕ → ℝ → C(E, ℂ)) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m+1), ‖F i t‖

/-- The zeroth commutator bound has a different frequency scale. -/
def graphCost (low high : ℝ → ℝ) (C : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => low
  | i+1 => fun s => C (i+1) * high s

/-- Sum the differentiated estimates through order m. The positive orders are
1 through m, so at m=0 only the low frequency cost and the source remain. -/
theorem graph_estimate {a b : ℝ} (hab : a ≤ b) (m : ℕ)
    {F N : ℕ → ℝ → C(E, ℂ)} {W : ℕ → ℝ → E → ℂ}
    {ω : ℝ → E → ℝ} {κ low high : ℝ → ℝ} {C : ℕ → ℝ}
    (hf : ∀ i ≤ m, ∀ y, AbsolutelyContinuousOnInterval (fun s => F i s y) a b)
    (hM : ∀ i ≤ m, IntervalIntegrable
      (fun t => graphCost low high C i t + κ t * ‖N i t‖) volume a b)
    (hκ : ∀ t ∈ Icc a b, 0 ≤ κ t)
    (he : ∀ i ≤ m, ∀ y, ∀ᵐ s, s ∈ Icc a b →
      HasDerivAt (fun t => F i t y)
        (-(ω s y : ℂ) * Complex.I * F i s y +
          (W i s y + Complex.I * (κ s : ℂ) * N i s y)) s ∧
      ‖W i s y‖ ≤ graphCost low high C i s) :
    |jetNorm F m b - jetNorm F m a| ≤
      ∫ t in a..b, low t + (∑ i ∈ Finset.range m, C (i+1)) * high t +
        κ t * jetNorm N m t := by
  let H (i : ℕ) (t : ℝ) := graphCost low high C i t + κ t * ‖N i t‖
  have hsum (t : ℝ) :
      low t + (∑ i ∈ Finset.range m, C (i+1)) * high t +
        κ t * jetNorm N m t = ∑ i ∈ Finset.range (m+1), H i t := by
    simp only [H, jetNorm, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_range_succ', Finset.sum_mul, add_comm]
    rfl
  simp_rw [hsum]
  rw [intervalIntegral.integral_finsetSum (f := H)
      (fun i hi => hM i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))]
  unfold jetNorm
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have him := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact order_estimate hab (W := W i) (N := N i) (ω := ω) (hf i him)
    (hM i him) hκ (he i him)

/-- Backward iteration in Lemma 4.7(ii). In this application U is the energy
norm of Y, F i is the graph norm through order i, and R is a common power of Q
dominating the time span, all coefficients through order m, and the propagation
factor of Lemma 4.2(a). The 0-th estimate uses U alone. -/
def backwardCost (U : ℝ → ℝ) (F : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => U
  | i+1 => fun t => U t + F i t

theorem backward_iteration {a b R : ℝ} (m : ℕ)
    {U : ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    (hR : 3 ≤ R) (hT : b - a ≤ R) (hU : ∀ s ∈ Icc a b, 0 ≤ U s)
    (hprop : ∀ s ∈ Icc a b, ∀ t ∈ Icc s b, U t ≤ R * U s)
    (hterm : ∀ i ≤ m, F i b ≤ R * U b)
    (hint : ∀ i ≤ m, ∀ s ∈ Icc a b,
      IntervalIntegrable (fun t => R * backwardCost U F i t) volume s b)
    (hest : ∀ i ≤ m, ∀ s ∈ Icc a b,
      F i s ≤ F i b + ∫ t in s..b, R * backwardCost U F i t)
    (s : ℝ) (hs : s ∈ Icc a b) :
    F m s ≤ R ^ (4*(m+1)) * U s := by
  have h1 : 1 ≤ R := by linarith
  have hr := zero_le_one.trans h1
  suffices aux : ∀ i ≤ m, ∀ u ∈ Icc a b, F i u ≤ R ^ (4*(i+1)) * U u from aux m le_rfl s hs
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro him u hu
    let K := R ^ (4*i)
    have hk : 1 ≤ K := one_le_pow₀ h1
    have hn : 0 ≤ K := zero_le_one.trans hk
    have hUu := hU u hu
    have hc (t : ℝ) (ht : t ∈ Icc u b) :
        backwardCost U F i t ≤ (1+K) * (R * U u) := by
      have ht' : t ∈ Icc a b := ⟨hu.1.trans ht.1, ht.2⟩
      have he := hprop u hu t ht
      apply le_trans _ (mul_le_mul_of_nonneg_left he (show 0 ≤ 1 + K by positivity))
      rw [add_mul, one_mul]
      cases i with
      | zero => exact le_add_of_nonneg_right (mul_nonneg hn (hU t ht'))
      | succ j =>
        exact add_le_add le_rfl
          (ih j (Nat.lt_succ_self _) (Nat.le_of_succ_le him) t ht')
    have htotal : R*R + R * (R * ((1+K) * R)) ≤ R ^ (4*(i+1)) := by
      have hh : R^2 ≤ K * R^3 := by
        calc
          _ ≤ R^3 := pow_le_pow_right₀ h1 (by decide)
          _ ≤ _ := le_mul_of_one_le_left (by positivity) hk
      rw [Nat.mul_add, Nat.mul_one, pow_add]
      change _ ≤ K * R ^ 4
      nlinarith only [hh, mul_le_mul_of_nonneg_right hk (show 0 ≤ R^3 by positivity),
        mul_le_mul_of_nonneg_left hR (show 0 ≤ K * R^3 by positivity)]
    calc
      _ ≤ _ := hest i him u hu
      _ ≤ R * (R * U u) +
          ∫ _t in u..b, R * ((1+K) * (R * U u)) := by
        apply add_le_add
        · exact (hterm i him).trans
            (mul_le_mul_of_nonneg_left (hprop u hu b ⟨hu.2, le_rfl⟩) hr)
        · exact intervalIntegral.integral_mono_on hu.2 (hint i him u hu)
            intervalIntegrable_const (fun t ht => mul_le_mul_of_nonneg_left (hc t ht) hr)
      _ = R * (R * U u) + (b-u) * (R * ((1+K) * (R * U u))) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ R * (R * U u) + R * (R * ((1+K) * (R * U u))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          ((sub_le_sub_left hu.1 b).trans hT) (by positivity))
      _ = (R*R + R * (R * ((1+K) * R))) * U u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htotal hUu

/-- Value of the test function (j+i)/√2 on the positive face in (4.16). -/
def testValue : ℂ := ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩

theorem test_sq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1/2 : ℝ) := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2), one_mul]

theorem test_norm : ‖testValue‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  change Real.sqrt (1 / Real.sqrt 2 * (1 / Real.sqrt 2) +
    1 / Real.sqrt 2 * (1 / Real.sqrt 2)) = 1
  rw [test_sq]
  norm_num

/-- At initial time the real diagonal coefficient A (including U_B and the
same-face convolution) drops out. D is the convolution across the gap. -/
theorem test_growth {κ A D : ℝ} {f : ℝ → ℂ} (h0 : f 0 = testValue)
    (h : HasDerivAt f (Complex.I * (κ : ℂ) *
      (A * testValue + D * (starRingEnd ℂ) testValue)) 0) :
    HasDerivAt (fun t => ‖f t‖) (κ * D) 0 := by
  have hs : ⟪testValue, Complex.I * (κ : ℂ) *
      (A * testValue + D * (starRingEnd ℂ) testValue)⟫ = κ * D := by
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, testValue]
    linear_combination 2 * κ * D * test_sq
  have hd := h.norm_sq.sqrt (by simp [h0, test_norm])
  simp only [h0, hs, test_norm, Real.sqrt_sq (norm_nonneg _), one_pow, Real.sqrt_one] at hd
  convert hd using 1
  ring

/-- If D > C, the loss-free claim without the zeroth term fails on every short
positive time interval. M represents the integrand of that proposed bound at
the fixed frequency, including the evolving norm. -/
theorem test_violation {κ A D C : ℝ} {f : ℝ → ℂ}
    (hκ : 0 < κ) (hD : C < D) (h0 : f 0 = testValue)
    (h : HasDerivAt f (Complex.I * (κ : ℂ) *
      (A * testValue + D * (starRingEnd ℂ) testValue)) 0)
    {M : ℝ → ℝ} (hc : Continuous M) (hM : M 0 = κ * C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 + (∫ s in (0 : ℝ)..t, M s) < ‖f t‖ := by
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hlt : 0 < κ * D - M 0 := by rw [hM]; exact sub_pos.mpr (mul_lt_mul_of_pos_left hD hκ)
  have ht := ((test_growth h0 h).sub hi).tendsto_slope_zero_right.eventually (Ioi_mem_nhds hlt)
  filter_upwards [ht, self_mem_nhdsWithin] with t hgt (hpos : 0 < t)
  simp only [zero_add, Pi.sub_apply, intervalIntegral.integral_same, h0, test_norm,
    sub_zero, smul_eq_mul] at hgt
  have hgt' := pos_of_mul_pos_right hgt (inv_nonneg.mpr hpos.le)
  linarith

/-- The contribution of the opposite face to the test function, for y on
the positive face. The negative sign of p on the opposite face turns the value
(-1+i)/√2 into the conjugate of (1+i)/√2. -/
def crossFace (ε y : ℝ) (φ G : ℝ → ℝ) : ℝ :=
  ∫ t in Icc (1-ε) (1+ε), φ t ^ 2 * G (y+t)

/-- The two conclusions of Lemma 2.1(i,ii) needed here are the value at the
origin and the Hölder estimate. They force the cross-face integral to grow
without bound for every α < 1 as the frequency decreases to zero. -/
theorem crossFace_diverges {ε y α g C : ℝ} {φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hε : ε ≤ 1/4) (hy : y ∈ Icc (1-ε) (1+ε))
    (hφ : Continuous φ) (hmass : ∫ t in Icc (1-ε) (1+ε), φ t ^ 2 = 1)
    (hα : α < 1) (hg : 0 < g) (hC : 0 ≤ C)
    (hcont : ∀ κ > 0, Continuous (G κ))
    (hzero : ∀ κ > 0, G κ 0 = g * κ ^ (α-1))
    (hmod : ∀ κ > 0, ∀ v : ℝ, |G κ 0 - G κ v| ≤ C * |v| ^ (1-α)) :
    Tendsto (fun κ => crossFace ε y φ (G κ)) (𝓝[>] (0:ℝ)) atTop := by
  have ht := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hα)).const_mul_atTop hg
  let K := C * (3 : ℝ) ^ (1-α)
  apply tendsto_atTop.2
  intro L
  filter_upwards [ht.eventually_ge_atTop (L + K), self_mem_nhdsWithin]
    with κ hκ (hp : 0 < κ)
  have hi : Continuous (fun t => φ t ^ 2 * G κ (y+t)) :=
    (hφ.pow 2).mul ((hcont κ hp).comp (continuous_const.add continuous_id))
  calc
    L = ∫ t in Icc (1-ε) (1+ε), φ t ^ 2 * L := by
      rw [integral_mul_const, hmass, one_mul]
    _ ≤ _ := by
      apply setIntegral_mono_on (((hφ.pow 2).mul continuous_const).integrableOn_Icc)
        hi.integrableOn_Icc measurableSet_Icc
      intro t ht'
      have hv : |y+t| ≤ 3 := by
        obtain ⟨hy₁, hy₂⟩ := hy
        obtain ⟨ht₁, ht₂⟩ := ht'
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hl := (le_abs_self _).trans (hmod κ hp (y+t))
      have hl' : G κ 0 - G κ (y+t) ≤ K := hl.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hv (sub_nonneg.mpr hα.le)) hC)
      rw [hzero κ hp] at hl'
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

/-- The low-frequency cost in (4.14). Use the measure on the two faces,
K(y') = Gκ(y-y'), φ the real profile embedded into ℂ and X = jφf.
The L² mass 2 counts both faces. This also verifies absolute integrability
before forming the convolution. -/
theorem zeroth_convolution {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {K φ X : Y → ℂ} {g κ α : ℝ} (hg : 0 ≤ g) (hκ : 0 < κ)
    (hK : AEStronglyMeasurable K μ)
    (hbound : ∀ᵐ y ∂μ, ‖K y‖ ≤ g * κ ^ (α-1))
    (hφ : MemLp φ 2 μ) (hX : MemLp X 2 μ)
    (hmass : ∫ y, ‖φ y‖ ^ 2 ∂μ = 2) :
    Integrable (fun y => K y * φ y * X y) μ ∧
    ‖Complex.I * (κ : ℂ) * (∫ y, K y * φ y * X y ∂μ)‖ ≤
      g * Real.sqrt 2 * κ ^ α * Real.sqrt (∫ y, ‖X y‖ ^ 2 ∂μ) := by
  have hw : Integrable (fun y => g * κ ^ (α-1) * (‖φ y‖ * ‖X y‖)) μ :=
    (hφ.norm.integrable_mul hX.norm).const_mul _
  have hmaj : ∀ᵐ y ∂μ, ‖K y * φ y * X y‖ ≤ g * κ ^ (α-1) * (‖φ y‖ * ‖X y‖) := by
    filter_upwards [hbound] with y hy
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hy (by positivity)
  refine ⟨hw.mono' ((hK.mul hφ.aestronglyMeasurable).mul hX.aestronglyMeasurable) hmaj, ?_⟩
  have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := φ) (g := X)
    Real.HolderConjugate.two_two (by simpa using hφ) (by simpa using hX)
  simp only [Real.rpow_two, hmass, ← Real.sqrt_eq_rpow] at hcs
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hκ]
  calc
    _ ≤ κ * (∫ y, g * κ ^ (α-1) * (‖φ y‖ * ‖X y‖) ∂μ) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hw hmaj) hκ.le
    _ ≤ κ * (g * κ ^ (α-1) * (Real.sqrt 2 * Real.sqrt (∫ y, ‖X y‖ ^ 2 ∂μ))) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by positivity)) hκ.le
    _ = _ := by
      rw [Real.rpow_sub_one hκ.ne']
      field_simp

/-- For positive order i the convolution uses K(y') = Gκ'(y-y') and
D(y') = ∂^(i-1)(pf)(y'). Its L¹ kernel cost is uniform in the frequency. -/
theorem positive_convolution {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {K D : Y → ℂ} {A L κ : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hK : Integrable K μ) (hint : ∫ y, ‖K y‖ ∂μ ≤ L)
    (hD : AEStronglyMeasurable D μ) (hbound : ∀ᵐ y ∂μ, ‖D y‖ ≤ A) :
    Integrable (fun y => K y * D y) μ ∧
    ‖Complex.I * (κ : ℂ) * (∫ y, K y * D y ∂μ)‖ ≤ κ * (L * A) := by
  have hmaj : ∀ᵐ y ∂μ, ‖K y * D y‖ ≤ ‖K y‖ * A := by
    filter_upwards [hbound] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have hw := hK.norm.mul_const A
  refine ⟨hw.mono' (hK.aestronglyMeasurable.mul hD) hmaj, ?_⟩
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hκ]
  apply mul_le_mul_of_nonneg_left _ hκ
  refine (norm_integral_le_of_norm_le hw hmaj).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hint hA

/-- A common integrable majorant for the derivative kernel in Lemma 2.1(ii).
The diameter of the two faces is less than 3. The value at zero is immaterial. -/
theorem kernel_majorant {α : ℝ} (hα : α < 1) :
    IntegrableOn (fun v : ℝ => |v| ^ (-α)) (Icc (-3) 3) := by
  have hp : IntervalIntegrable (fun v : ℝ => |v| ^ (-α)) volume 0 3 := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 3)
      (show -1 < -α by linarith)
    rw [intervalIntegrable_iff, uIoc_of_le (by norm_num : (0:ℝ) ≤ 3)] at h ⊢
    exact h.congr_fun (fun v hv => by rw [abs_of_pos hv.1]) measurableSet_Ioc
  have hn : IntervalIntegrable (fun v : ℝ => |v| ^ (-α)) volume (-3) 0 := by
    rw [IntervalIntegrable.iff_comp_neg]
    simpa only [abs_neg, neg_neg, neg_zero] using hp.symm
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-3:ℝ) ≤ 3)).mp
    (hn.trans hp)

/-- Uniform L¹ bound in the preceding estimate, with the diagonal exception
removed using non-atomicity. It is independent of the frequency. -/
theorem kernel_l1 {α C : ℝ} {K : ℝ → ℂ} (hα : α < 1)
    (hm : AEStronglyMeasurable K (volume.restrict (Icc (-3) 3)))
    (hK : ∀ v : ℝ, v ≠ 0 → ‖K v‖ ≤ C * |v| ^ (-α)) :
    IntegrableOn K (Icc (-3) 3) ∧
    (∫ v in Icc (-3) 3, ‖K v‖) ≤ C * (∫ v in Icc (-3) 3, |v| ^ (-α)) := by
  have hmaj : ∀ᵐ v ∂volume.restrict (Icc (-3 : ℝ) 3), ‖K v‖ ≤ C * |v| ^ (-α) :=
    (Measure.ae_ne _ (0 : ℝ)).mono fun v hv => hK v hv
  have hi : IntegrableOn (fun v : ℝ => C * |v| ^ (-α)) (Icc (-3) 3) :=
    (kernel_majorant hα).const_mul C
  have h := Integrable.mono' hi hm hmaj
  refine ⟨h, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae h.norm hi hmaj

/-- The differentiated drift and the derivatives of pf are both Leibniz
sums. The choice k = n excludes the diagonal drift of order n, while k = n+1
keeps the entire product rule. -/
theorem leibniz_bound (n k : ℕ) (hk : k ≤ n+1)
    {u f : ℕ → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ j < k, ‖u (n-j)‖ ≤ A) (hf : ∀ j < k, ‖f j‖ ≤ B) :
    ‖∑ j ∈ Finset.range k, (n.choose j : ℂ) * u (n-j) * f j‖ ≤ 2^n * A * B := by
  have hw : ∑ j ∈ Finset.range k, (n.choose j : ℝ) ≤ 2^n := by
    have hs : ∑ j ∈ Finset.range k, n.choose j ≤ 2^n := by
      rw [← Nat.sum_range_choose n]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hk)
    exact_mod_cast hs
  calc
    _ ≤ ∑ j ∈ Finset.range k, (n.choose j : ℝ) * A * B := by
      refine norm_sum_le_of_le _ fun j hj => ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hj' := Finset.mem_range.mp hj
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hu j hj') (by positivity))
        (hf j hj') (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw hA) hB

/-- Product bound for the actual vertical derivatives of pf. The hypothesis
on f uses only the derivatives through order n. -/
theorem product_jet (n : ℕ) {p f : ℝ → ℂ} {y A B : ℝ}
    (hp : ContDiffAt ℝ n p y) (hf : ContDiffAt ℝ n f y)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp' : ∀ j ≤ n, ‖iteratedDeriv j p y‖ ≤ A)
    (hf' : ∀ j ≤ n, ‖iteratedDeriv j f y‖ ≤ B) :
    ‖iteratedDeriv n (p * f) y‖ ≤ 2^n * A * B := by
  rw [mul_comm p f, iteratedDeriv_mul hf hp]
  convert leibniz_bound n (n+1) le_rfl (u := fun k => iteratedDeriv k p y)
    (f := fun k => iteratedDeriv k f y) hA hB
    (fun _ _ => hp' _ (Nat.sub_le _ _)) (fun _ hj => hf' _ (Nat.le_of_lt_succ hj)) using 2
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Positive derivative order n. The derivative of order n of f cancels
in the commutator, so only the strict lower jet enters its estimate. -/
theorem drift_commutator (n : ℕ) {U f : ℝ → ℂ} {y A B : ℝ}
    (hU : ContDiffAt ℝ n U y) (hf : ContDiffAt ℝ n f y)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hU' : ∀ j ≤ n, 0 < j → ‖iteratedDeriv j U y‖ ≤ A)
    (hf' : ∀ j < n, ‖iteratedDeriv j f y‖ ≤ B) :
    ‖iteratedDeriv n (U * f) y - U y * iteratedDeriv n f y‖ ≤ 2^n * A * B := by
  rw [mul_comm U f, iteratedDeriv_mul hf hU, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero]
  rw [mul_comm (iteratedDeriv n f y), add_sub_cancel_right]
  convert leibniz_bound n n (Nat.le_succ _) (u := fun k => iteratedDeriv k U y)
    (f := fun k => iteratedDeriv k f y) hA hB
    (fun _ hj => hU' _ (Nat.sub_le _ _) (Nat.sub_pos_of_lt hj)) hf' using 2
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Integration by parts at the singular point in (4.15) and (4.16).
Here D(v) is the preceding derivative of pf evaluated at y−v. Its support
is strictly inside the integration interval. The boundary terms at zero
cancel by continuity, without assuming that the kernel is smooth there. -/
theorem transfer_derivative {G K D V : ℝ → ℂ}
    (hg : Continuous G) (hd : Continuous D) (hv : Continuous V)
    (hK : ∀ v, v ≠ 0 → HasDerivAt G (K v) v)
    (hV : ∀ v, HasDerivAt D (V v) v)
    (hint : IntegrableOn K (Icc (-3) 3))
    (hleft : D (-3) = 0) (hright : D 3 = 0) :
    -(∫ v in (-3 : ℝ)..3, G v * V v) = ∫ v in (-3 : ℝ)..3, K v * D v := by
  have hi : IntervalIntegrable K volume (-3) 3 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-3 : ℝ) ≤ 3)).mpr hint
  obtain ⟨hl, hr⟩ := (IntervalIntegrable.trans_iff
    (show (0:ℝ) ∈ uIcc (-3) 3 by norm_num [uIcc])).mp hi
  have il := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hg.continuousOn hd.continuousOn
    (fun v h => hK v (by norm_num at h; exact h.2.ne))
    (fun v _ => hV v) hl (hv.intervalIntegrable _ _)
  have ir := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hg.continuousOn hd.continuousOn
    (fun v h => hK v (by norm_num at h; exact h.1.ne'))
    (fun v _ => hV v) hr (hv.intervalIntegrable _ _)
  have hgv : Continuous (fun v => G v * V v) := hg.mul hv
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hgv.intervalIntegrable (-3) 0) (hgv.intervalIntegrable 0 3),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hl.mul_continuousOn hd.continuousOn) (hr.mul_continuousOn hd.continuousOn)]
  simp only [il, ir, hleft, hright, mul_zero]
  ring

/-- Combined drift and convolution bound at order n+1. A bounds the positive
derivatives of U_B through order n+1, P bounds the derivatives of p through n
and B is the preceding graph norm. The L¹ kernel bound is provided by kernel_l1. -/
theorem positive_order_cost (n : ℕ) {U f K D : ℝ → ℂ} {y κ A P B L : ℝ}
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hU : ContDiffAt ℝ (n+1 : ℕ) U y) (hf : ContDiffAt ℝ (n+1 : ℕ) f y)
    (hU' : ∀ j ≤ n+1, 0 < j → ‖iteratedDeriv j U y‖ ≤ A)
    (hf' : ∀ j ≤ n, ‖iteratedDeriv j f y‖ ≤ B)
    (hK : IntegrableOn K (Icc (-3) 3))
    (hint : ∫ v in Icc (-3) 3, ‖K v‖ ≤ L)
    (hD : AEStronglyMeasurable D (volume.restrict (Icc (-3) 3)))
    (hD' : ∀ᵐ v ∂volume.restrict (Icc (-3 : ℝ) 3), ‖D v‖ ≤ 2^n * P * B) :
    ‖Complex.I * (κ : ℂ) * ((∫ v in Icc (-3) 3, K v * D v) -
      (iteratedDeriv (n+1) (U * f) y - U y * iteratedDeriv (n+1) f y))‖ ≤
        κ * ((L * 2^n * P + 2^(n+1) * A) * B) := by
  have hc := drift_commutator (n+1) hU hf hA hB hU'
    (fun _ hj => hf' _ (Nat.le_of_lt_succ hj))
  have hk := (positive_convolution hκ (by positivity : 0 ≤ 2^n * P * B)
    hK hint hD hD').2
  rw [mul_sub]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add hk (show _ ≤ κ * (2^(n+1) * A * B) from ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left hc hκ
  · ring

/-- The classical one-dimensional convolution of complex-valued functions. -/
def graphConvolution (G H : ℝ → ℂ) : ℝ → ℂ :=
  fun y => ∫ v, G v * H (y-v)

/-- Derivatives of the zero extension remain supported on the original faces. -/
theorem jet_support (n : ℕ) (H : ℝ → ℂ) :
    tsupport (iteratedDeriv n H) ⊆ tsupport H := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

/-- Differentiation under the integral, first placing every derivative on
the compactly supported function H = pf. No derivative of G is needed yet. -/
theorem convolution_jet (n : ℕ) {G H : ℝ → ℂ}
    (hg : Continuous G) (hs : HasCompactSupport H) (hh : ContDiff ℝ n H) :
    iteratedDeriv n (graphConvolution G H) = graphConvolution G (iteratedDeriv n H) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hh', h1⟩ := contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hh
    rw [iteratedDeriv_succ, ih hh', iteratedDeriv_succ]
    have hc : HasCompactSupport (iteratedDeriv n H) :=
      IsCompact.of_isClosed_subset hs isClosed_closure (jet_support n H)
    ext y
    exact (hc.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
      (hg.locallyIntegrable (μ := volume)) h1 y).deriv

/-- For a positive derivative order the differentiated convolution uses only
the preceding derivative of H. The support restriction corresponds to the
two faces inside [-5/4, 5/4]. The integral is confined to the difference set
inside [-3,3]. -/
theorem differentiated_convolution (n : ℕ) {G H K : ℝ → ℂ} {y : ℝ}
    (hg : Continuous G) (hK : ∀ v, v ≠ 0 → HasDerivAt G (K v) v)
    (hint : IntegrableOn K (Icc (-3) 3))
    (hs : tsupport H ⊆ Icc (-5/4) (5/4)) (hh : ContDiff ℝ (n+1 : ℕ) H)
    (hy : y ∈ Icc (-5/4) (5/4)) :
    iteratedDeriv (n+1) (graphConvolution G H) y =
      ∫ v in Icc (-3) 3, K v * iteratedDeriv n H (y-v) := by
  have hc : HasCompactSupport H := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have hd := (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hh).2
  let D := iteratedDeriv n H
  have hD : Continuous (fun v => D (y-v)) :=
    hd.continuous.comp (continuous_const.sub continuous_id)
  have hV : Continuous (fun v => -deriv D (y-v)) :=
    (hd.continuous_deriv_one.comp (continuous_const.sub continuous_id)).neg
  have hv (v : ℝ) : HasDerivAt (fun w => D (y-w)) (-deriv D (y-v)) v :=
    ((hd.differentiable one_ne_zero (y-v)).hasDerivAt).comp_const_sub y v
  have hz (j : ℕ) (v : ℝ) (hout : v ≤ -3 ∨ 3 ≤ v) : iteratedDeriv j H (y-v) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    obtain ⟨h₁, h₂⟩ := hs (jet_support j H hx)
    obtain ⟨hy₁, hy₂⟩ := hy
    rcases hout with h|h <;> linarith
  have heq := transfer_derivative hg hD hV hK hv hint
    (hz n (-3) (.inl le_rfl)) (hz n 3 (.inr le_rfl))
  simp only [mul_neg, intervalIntegral.integral_neg, neg_neg] at heq
  rw [convolution_jet (n+1) hg hc hh]
  change (∫ v, G v * iteratedDeriv (n+1) H (y-v)) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-3 : ℝ) 3)
    (f := fun v => G v * iteratedDeriv (n+1) H (y-v)) ?_]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num :
          (-3:ℝ) ≤ 3), ← intervalIntegral.integral_of_le (by norm_num : (-3:ℝ) ≤ 3),
        iteratedDeriv_succ]
    exact heq
  · intro v hv'
    rw [hz (n+1) v, mul_zero]
    exact le_or_gt v (-3) |>.imp id fun h => le_of_not_ge (fun h' => hv' ⟨h, h'⟩)

/-- The actual differentiated residual on either face of E in (4.15) and
(4.16). The graph is represented by a differentiable extension on E, while
only its product with p is required to be globally differentiable. In
particular no bound on the extension outside E enters the estimate. -/
theorem graph_forcing_estimate (n : ℕ) {E : Set ℝ} {p U f G K : ℝ → ℂ}
    {y κ α A P M C : ℝ} (hκ : 0 ≤ κ) (hα : α < 1)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hE : E ⊆ Icc (-5/4) (5/4)) (hy : y ∈ E)
    (hU : ContDiffAt ℝ (n+1 : ℕ) U y)
    (hf : ∀ x ∈ E, ContDiffAt ℝ (n+1 : ℕ) f x)
    (hp : ∀ x ∈ E, ContDiffAt ℝ n p x)
    (hpf : ContDiff ℝ (n+1 : ℕ) (p * f)) (hs : tsupport (p * f) ⊆ E)
    (hU' : ∀ j ≤ n+1, 0 < j → ‖iteratedDeriv j U y‖ ≤ A)
    (hf' : ∀ x ∈ E, ∀ j ≤ n, ‖iteratedDeriv j f x‖ ≤ M)
    (hp' : ∀ x ∈ E, ∀ j ≤ n, ‖iteratedDeriv j p x‖ ≤ P)
    (hg : Continuous G) (hK : ∀ v, v ≠ 0 → HasDerivAt G (K v) v)
    (hm : AEStronglyMeasurable K (volume.restrict (Icc (-3) 3)))
    (hK' : ∀ v : ℝ, v ≠ 0 → ‖K v‖ ≤ C * |v| ^ (-α)) :
    ‖Complex.I * (κ : ℂ) * (iteratedDeriv (n+1) (graphConvolution G (p * f)) y -
      (iteratedDeriv (n+1) (U * f) y - U y * iteratedDeriv (n+1) f y))‖ ≤
      κ * ((C * (∫ v in Icc (-3) 3, |v| ^ (-α)) * 2^n * P + 2^(n+1) * A) * M) := by
  obtain ⟨hi, hL⟩ := kernel_l1 hα hm hK'
  rw [differentiated_convolution n hg hK hi (hs.trans hE) hpf (hE hy)]
  refine positive_order_cost n (D := fun v => iteratedDeriv n (p * f) (y-v))
    hκ hA hP hM hU (hf y hy) hU' (hf' y hy) hi hL ?_ ?_
  · have h := (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hpf).2.continuous
    exact (h.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro v
    by_cases hv : y-v ∈ E
    · have hfn : ContDiffAt ℝ n f (y-v) :=
        (hf _ hv).of_le (Nat.cast_le.mpr (Nat.le_succ _))
      exact product_jet n (hp _ hv) hfn hP hM (hp' _ hv) (hf' _ hv)
    · have hz : iteratedDeriv n (p * f) (y-v) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hv (hs (jet_support n _ h))
      rw [hz, norm_zero]
      positivity

set_option maxHeartbeats 600000 in
/-- Necessity of m ≥ 1 in Lemma 4.7 (`ev:graph`) on the graph domain E.
A continuous graph need not have a first derivative at the initial time. -/
theorem continuous_cusp {E : Set ℝ} {ε : ℝ}
    (hε : 0 < ε) (hE : Icc (1-ε) (1+ε) ⊆ E) :
    ContinuousOn (fun y : ℝ => (↑|y-1| : ℂ)) E ∧
      ¬DifferentiableWithinAt ℝ (fun y : ℝ => (↑|y-1| : ℂ)) E 1 := by
  have hN : E ∈ 𝓝 (1:ℝ) := mem_of_superset
    (Icc_mem_nhds (show 1-ε < 1 by linarith) (show 1 < 1+ε by linarith)) hE
  constructor
  · exact (Complex.continuous_ofReal.comp
      (continuous_id.sub (continuous_const (y := (1 : ℝ)))).abs).continuousOn
  intro h
  have hd := Complex.reCLM.differentiableAt.comp 1 (h.differentiableAt hN)
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] at hd
  have ht : DifferentiableAt ℝ (fun y : ℝ => y+1) 0 :=
    differentiableAt_id.add_const 1
  have hd' : DifferentiableAt ℝ (fun y : ℝ => |y-1|) ((fun y : ℝ => y+1) 0) := by
    simpa only [zero_add] using hd
  apply not_differentiableAt_abs_zero
  simpa only [Function.comp_def, add_sub_cancel_right] using hd'.comp 0 ht

/-- Equation (4.14), pointwise bound for the full convolution at a fixed
time. In the graph application p f = φ X with X = jφf. -/
theorem graph_zeroth_estimate {G p φ f X : ℝ → ℂ} {g κ α : ℝ} (y : ℝ)
    (hg : 0 ≤ g) (hκ : 0 < κ) (hG : Continuous G)
    (hbound : ∀ v, ‖G v‖ ≤ g * κ ^ (α-1))
    (hφ : MemLp φ 2 volume) (hX : MemLp X 2 volume)
    (hmass : ∫ z, ‖φ z‖ ^ 2 = 2) (hpf : p * f = φ * X) :
    ‖Complex.I * (κ : ℂ) * graphConvolution G (p * f) y‖ ≤
      g * Real.sqrt 2 * κ ^ α * Real.sqrt (∫ z, ‖X z‖ ^ 2) := by
  have heq : graphConvolution G (p * f) y = ∫ z, G (y-z) * φ z * X z := by
    rw [hpf, graphConvolution, ← integral_sub_left_eq_self _ volume y]
    simp only [sub_sub_self, Pi.mul_apply, mul_assoc]
  rw [heq]
  exact (zeroth_convolution (K := fun z => G (y-z)) hg hκ
    (hG.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (.of_forall fun _ => hbound _) hφ hX hmass).2

end Gsqg.Graph
