module

public import Gsqg.FirstScale
public import Mathlib.Algebra.Order.Floor.Ring
public import Gsqg.SpectralBounds
public import Gsqg.Exceptional
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

/-!
# From the squared unstable eigenvalue to the frequency selectors

The input `q` is the negative of the simple unstable eigenvalue of H on
the open frequency interval, so `q = τ²` there. Its values elsewhere are
irrelevant. We form the clipped rate used in §2.7, justify the interface
to Lemma 2.11, and treat the different tests at the fundamental in §§4–5.
-/

open Set Filter Gsqg.SpectralBounds
open scoped Topology

noncomputable section
namespace Gsqg.Band

variable {α K a A c C m M : ℝ} {q : ℝ → ℝ}

/-- Parameter τ on the unstable band, extended by zero at and above
threshold and at zero frequency. -/
def rate (K : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Ioo 0 K then Real.sqrt (q x) else 0

/-- Physical growth rate σ before rescaling frequencies by λ. -/
def growth (K : ℝ) (q : ℝ → ℝ) (x : ℝ) := x * rate K q x

theorem growth_right {x : ℝ} (h : K ≤ x) : growth K q x = 0 := by
  simp [growth, rate, h.not_gt]

theorem growth_left : growth K q 0 = 0 := by simp [growth]

theorem rate_sq {x : ℝ} (hx : x ∈ Ioo 0 K) (hq : 0 ≤ q x) :
    theta (rate K q) x = q x := by
  simp [theta, rate, hx, Real.sq_sqrt hq]

theorem rate_eqOn (hp : ∀ x ∈ Ioo 0 K, 0 ≤ q x) :
    EqOn (theta (rate K q)) q (Ioo 0 K) := fun x hx => rate_sq hx (hp x hx)

/-- Scalar form of 2.7(i) at zero shear, obtained by multiplying the
estimates in 2.4(v) and 2.5(ii). The shear weight here is written in the
equivalent scale x^(1+α) on the bounded unstable band. -/
theorem combine_estimates {u w : ℝ → ℝ} {b B : ℝ}
    (hK : 0 < K) (ha : 0 < a) (hA : 0 < A) (hb : 0 < b)
    (hc : 0 < c) (hC : 0 < C)
    (hu : ∀ x ∈ Ioo 0 K,
      a * (x ^ (-(1 - α)) * (1 - x / K)) ≤ u x ∧
      u x ≤ A * (x ^ (-(1 - α)) * (1 - x / K)))
    (hw : ∀ x ∈ Ioo 0 K, b * x ^ (1 + α) ≤ w x ∧ w x ≤ B * x ^ (1 + α))
    (hq : ∀ x ∈ Ioo 0 K, c * (u x * w x) ≤ q x ∧ q x ≤ C * (u x * w x)) :
    ∀ x ∈ Ioo 0 K, (c * a * b / K) * x ^ (2 * α) * (K - x) ≤ q x ∧
      q x ≤ (C * A * B / K) * x ^ (2 * α) * (K - x) := by
  intro x hx
  have hx' := hx.1
  have hz : 0 < 1 - x / K := sub_pos.mpr ((div_lt_one hK).mpr hx.2)
  have hu' := hu x hx
  have hw' := hw x hx
  have hq' := hq x hx
  have hr (d e f : ℝ) :
      d * e * f / K * x ^ (2 * α) * (K - x) =
      d * ((e * (x ^ (-(1 - α)) * (1 - x / K))) * (f * x ^ (1 + α))) := by
    rw [show 2 * α = -(1 - α) + (1 + α) by ring, Real.rpow_add hx']
    field_simp
  rw [hr, hr]
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hu'.1 hw'.1 (by positivity) ((by positivity : 0 ≤ a *
        (x ^ (-(1 - α)) * (1 - x / K))).trans hu'.1)) hc.le) hq'.1
  · exact hq'.2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hu'.2 hw'.2 ((by positivity : 0 ≤ b * x ^ (1 + α)).trans hw'.1)
        (by positivity)) hC.le)

/-- The bounds in 2.7(i) imply strict positivity throughout the open band. -/
theorem positive {x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo 0 K)
    (h : a * x ^ (2 * α) * (K - x) ≤ q x) : 0 < q x :=
  (mul_pos (mul_pos ha (Real.rpow_pos_of_pos hx.1 _)) (sub_pos.mpr hx.2)).trans_le h

/-- Turn the open-band estimates into the precise scalar hypotheses in
`SpectralBounds`. This step needs no signed continuation above K. -/
theorem data_of_estimates (hα : 0 < α) (hK : 0 < K) (ha : 0 < a) (hA : 0 < A)
    (hm : 0 < m) (hnear : 3 / 4 * K ≤ c) (hbelow : c < K)
    (hsize : ∀ x ∈ Ioo 0 K, a * x ^ (2 * α) * (K - x) ≤ q x ∧
      q x ≤ A * x ^ (2 * α) * (K - x))
    (han : AnalyticOnNhd ℝ q (Ioo 0 K))
    (hd : ∀ x ∈ Ioo c K, -M ≤ deriv q x ∧ deriv q x ≤ -m) :
    RateData α c K (min a m) (max A M) (rate K q) := by
  have hpos : ∀ x ∈ Ioo 0 K, 0 < q x := fun x hx => positive ha hx (hsize x hx).1
  have heq := rate_eqOn (fun x hx => (hpos x hx).le)
  refine ⟨hα, hK, hnear, hbelow, lt_min ha hm, hA.trans_le (le_max_left ..),
    by simp [rate], by simp [rate], ?_, ?_, ?_, ?_⟩
  · intro x hx
    simpa [rate, hx] using Real.sqrt_pos.2 (hpos x hx)
  · intro x hx
    rw [heq hx]
    have hn := Real.rpow_nonneg hx.1.le (2 * α)
    have hp := sub_nonneg.mpr hx.2.le
    exact ⟨le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left a m) hn) hp) (hsize x hx).1,
      (hsize x hx).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left A M) hn) hp)⟩
  · exact han.differentiableOn.congr heq
  · intro x hx
    have hx' : x ∈ Ioo 0 K := ⟨by linarith [hx.1], hx.2⟩
    have he : theta (rate K q) =ᶠ[𝓝 x] q := heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx')
    rw [he.deriv_eq]
    exact ⟨(neg_le_neg (le_max_right ..)).trans (hd x hx).1,
      (hd x hx).2.trans (neg_le_neg (min_le_right ..))⟩

/-- The clipped rate itself need not be differentiable at K. For a signed
continuation, the lower bound in 2.7(i) forces a strictly negative endpoint
derivative without a transversality assumption. -/
theorem negative_endpoint {g : ℝ → ℝ} (hK : 0 < K) (ha : 0 < a)
    (hl : ∀ x ∈ Ioo 0 K, a * x ^ (2 * α) * (K - x) ≤ q x)
    (hg : DifferentiableAt ℝ g K) (hz : g K = 0) (he : g =ᶠ[𝓝[<] K] q) :
    deriv g K ≤ -(a * K ^ (2 * α)) ∧ deriv g K < 0 := by
  have ht : Tendsto (fun x => -(a * x ^ (2 * α))) (𝓝[<] K) (𝓝 (-(a * K ^ (2 * α)))) :=
    (continuousAt_const.mul (Real.continuousAt_rpow_const K (2 * α)
      (Or.inl hK.ne'))).neg.continuousWithinAt
  suffices h : deriv g K ≤ -(a * K ^ (2 * α)) from
    ⟨h, h.trans_lt (neg_neg_of_pos (mul_pos ha (Real.rpow_pos_of_pos hK _)))⟩
  apply le_of_tendsto_of_tendsto
    (hg.hasDerivAt.tendsto_slope.mono_left (nhdsLT_le_nhdsNE K)) ht
  filter_upwards [Ioo_mem_nhdsLT hK, he] with x hx hxg
  rw [slope_def_field, hz, sub_zero, hxg, div_le_iff_of_neg (sub_neg.mpr hx.2)]
  linarith [hl x hx]

/-- A signed analytic extension supplies the terminal interval for a fixed
profile. Uniformity over profiles uses the quantitative route below. -/
theorem data_of_analytic {g : ℝ → ℝ} (hα : 0 < α) (hK : 0 < K)
    (ha : 0 < a) (hA : 0 < A)
    (hsize : ∀ x ∈ Ioo 0 K, a * x ^ (2 * α) * (K - x) ≤ q x ∧
      q x ≤ A * x ^ (2 * α) * (K - x))
    (han : AnalyticOnNhd ℝ q (Ioo 0 K))
    (hg : AnalyticAt ℝ g K) (hz : g K = 0) (he : g =ᶠ[𝓝[<] K] q) :
    ∃ κ₂ c C, RateData α κ₂ K c C (rate K q) := by
  have hd := (negative_endpoint hK ha (fun x hx => (hsize x hx).1)
    hg.differentiableAt hz he).2
  have hd' : Tendsto (deriv g) (𝓝[<] K) (𝓝 (deriv g K)) :=
    hg.deriv.continuousAt.continuousWithinAt
  have hwindow := (hd'.eventually (Ioo_mem_nhds (show 2 * deriv g K < deriv g K by linarith)
    (show deriv g K < deriv g K / 2 by linarith))).and he
  obtain ⟨r, hr, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hwindow
  let κ₂ := max (3 / 4 * K) r
  have hb : κ₂ < K := max_lt (by linarith) hr
  refine ⟨κ₂, _, _, data_of_estimates hα hK ha hA (m := -(deriv g K / 2))
    (M := -(2 * deriv g K)) (by linarith) (le_max_left ..) hb hsize han ?_⟩
  intro x hx
  have hx' : x ∈ Ioo r K := ⟨(le_max_right _ _).trans_lt hx.1, hx.2⟩
  have hh : g =ᶠ[𝓝 x] q := by
    filter_upwards [isOpen_Ioo.mem_nhds hx'] with z hz'
    exact (hs hz').2
  have hi : deriv g x ∈ Ioo (2 * deriv g K) (deriv g K / 2) := (hs hx').1
  rw [← hh.deriv_eq, neg_neg, neg_neg]
  exact ⟨hi.1.le, hi.2.le⟩

/-- Uniform construction from the two operator equations. Use an interval
where the contribution of ∂K is at most half the lower bound on ∂D,
as in 2.7(iii). No analytic continuation of the eigenvalue is needed. -/
theorem data_of_equations {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S B : ℝ → E →L[ℝ] E} {ξ η : ℝ → E}
    (hα : 0 < α) (hK : 0 < K) (ha : 0 < a) (hA : 0 < A)
    (hm : 0 < m) (hnear : 3 / 4 * K ≤ c) (hbelow : c < K)
    (hsize : ∀ x ∈ Ioo 0 K, a * x ^ (2 * α) * (K - x) ≤ q x ∧
      q x ≤ A * x ^ (2 * α) * (K - x))
    (han : AnalyticOnNhd ℝ q (Ioo 0 K))
    (he : ∀ x ∈ Ioo c K, DifferentiableAt ℝ S x ∧ DifferentiableAt ℝ B x ∧
      DifferentiableAt ℝ ξ x ∧ DifferentiableAt ℝ η x ∧
      (S x).toLinearMap.IsSymmetric ∧ (B x).toLinearMap.IsSymmetric ∧
      S x (η x) = ξ x ∧ B x (ξ x) = -(q x • η x) ∧ inner ℝ (ξ x) (η x) = 1)
    (hb : ∀ x ∈ Ioo c K, ‖deriv S x‖ ≤ M ∧ M * (q x * ‖η x‖ ^ 2) ≤ m / 2 ∧
      m ≤ inner ℝ (ξ x) (deriv B x (ξ x)) ∧ inner ℝ (ξ x) (deriv B x (ξ x)) ≤ M) :
    RateData α c K (min a (m / 2)) (max A (M + m / 2)) (rate K q) := by
  apply data_of_estimates hα hK ha hA (half_pos hm) hnear hbelow hsize han
  intro x hx
  have hx' : x ∈ Ioo 0 K := ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨hs, hB, hξ, hη, ss, sb, _, _, hn⟩ := he x hx
  have hs' : ∀ᶠ y in 𝓝 x, S y (η y) = ξ y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (he y hy).2.2.2.2.2.2.1
  have hB' : ∀ᶠ y in 𝓝 x, B y (ξ y) = -(q y • η y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (he y hy).2.2.2.2.2.2.2.1
  have h := RateData.rate_derivative hs hB hξ hη (han x hx').differentiableAt ss sb hs' hB' hn
  obtain ⟨h₁, h₂, h₃⟩ := hb x hx
  exact RateData.slope_bounds h (positive ha hx' (hsize x hx').1).le h₁ le_rfl h₂ h₃

/-- Upper bound for σ² in 2.7(i). At positive shear the parameter τ can
diverge at zero. The factor x² is essential here. -/
def envelope (α K B A x : ℝ) : ℝ :=
  A * (1 - x / K) * (x ^ (2 + 2 * α) + B * x ^ (1 + α))

variable {B : ℝ}

theorem growth_sq {x : ℝ} (hx : x ∈ Ioo 0 K) (hq : 0 ≤ q x) :
    growth K q x ^ 2 = x ^ 2 * q x := by
  rw [growth, mul_pow, show rate K q x ^ 2 = q x from rate_sq hx hq]

theorem growth_upper {x : ℝ} (hx : x ∈ Ioo 0 K) (hq : 0 ≤ q x)
    (hu : q x ≤ A * (1 - x / K) * (x ^ (2 * α) + B * x ^ (-(1 - α)))) :
    growth K q x ^ 2 ≤ envelope α K B A x := by
  rw [growth_sq hx hq]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg x)).trans_eq ?_
  have h₁ : x ^ (2 + 2 * α) = x ^ 2 * x ^ (2 * α) := by
    rw [Real.rpow_add hx.1, Real.rpow_two]
  have h₂ : x ^ (1 + α) = x ^ 2 * x ^ (-(1 - α)) := by
    rw [show 1 + α = 2 + -(1 - α) by ring, Real.rpow_add hx.1, Real.rpow_two]
  rw [envelope, h₁, h₂]
  ring

theorem growth_sq_analytic (hp : ∀ x ∈ Ioo 0 K, 0 ≤ q x)
    (han : AnalyticOnNhd ℝ q (Ioo 0 K)) :
    AnalyticOnNhd ℝ (fun x => growth K q x ^ 2) (Ioo 0 K) := by
  intro x hx
  have h : AnalyticAt ℝ (fun y : ℝ => y ^ 2 * q y) x :=
    (analyticAt_id.pow 2).mul (han x hx)
  apply h.congr
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (growth_sq hy (hp y hy)).symm

/-- A common squeeze at the two endpoints, valid even for B > 0. -/
theorem growth_sq_continuous (hα : 0 < α) (hK : 0 < K)
    (hp : ∀ x ∈ Ioo 0 K, 0 ≤ q x)
    (han : AnalyticOnNhd ℝ q (Ioo 0 K))
    (hu : ∀ x ∈ Ioo 0 K, q x ≤ A * (1 - x / K) * (x ^ (2 * α) + B * x ^ (-(1 - α)))) :
    ContinuousOn (fun x => growth K q x ^ 2) (Icc 0 K) := by
  have h₁ : 0 < 2 + 2 * α := by positivity
  have h₂ : 0 < 1 + α := by positivity
  have hc : Continuous (envelope α K B A) :=
    (continuous_const.mul (continuous_const.sub (continuous_id.div_const K))).mul
      ((Real.continuous_rpow_const h₁.le).add (continuous_const.mul
        (Real.continuous_rpow_const h₂.le)))
  have hend : ∀ x, x = 0 ∨ x = K →
      growth K q x ^ 2 = 0 ∧ envelope α K B A x = 0 := by
    rintro x (rfl | rfl)
    · simp [growth_left, envelope, Real.zero_rpow h₁.ne', Real.zero_rpow h₂.ne']
    · simp [growth_right (le_refl x), envelope, hK.ne']
  have hb : ∀ y ∈ Icc 0 K, growth K q y ^ 2 ≤ envelope α K B A y := by
    intro y hy
    by_cases he : y = 0 ∨ y = K
    · rw [(hend y he).1, (hend y he).2]
    push Not at he
    have hi : y ∈ Ioo 0 K := ⟨lt_of_le_of_ne hy.1 he.1.symm, lt_of_le_of_ne hy.2 he.2⟩
    exact growth_upper hi (hp y hi) (hu y hi)
  intro x hx
  by_cases he : x = 0 ∨ x = K
  · change Tendsto (fun y => growth K q y ^ 2) (𝓝[Icc 0 K] x) (𝓝 (growth K q x ^ 2))
    have ht : Tendsto (envelope α K B A) (𝓝[Icc 0 K] x) (𝓝 (envelope α K B A x)) :=
      hc.continuousWithinAt
    rw [(hend x he).2] at ht
    rw [(hend x he).1]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun _ => sq_nonneg _) (eventually_mem_nhdsWithin.mono hb)
  push Not at he
  exact (growth_sq_analytic hp han x
    ⟨lt_of_le_of_ne hx.1 he.1.symm, lt_of_le_of_ne hx.2 he.2⟩).continuousAt.continuousWithinAt

section Select

variable {κ₂ μ : ℝ} {τ : ℝ → ℝ} (D : RateData α κ₂ K c C τ)
include D

/-- Proposition 4.6 Step 1. The displacement error is compared with the
*lower* bound on the frequency gap. -/
theorem below_early_threshold {learly κe : ℝ} (hp : 0 < μ)
    (hb : μ ≤ muBound κ₂ K c)
    (hshift : learly - D.frequency μ + (K - κe) < μ ^ 2 / C) :
    learly < κe := by
  have hgap := (D.frequency_bounds hp hb).2.2.2.1
  linarith

/-- Positive final shear moves the fundamental strictly below h. The
derivative in this test is with respect to shear at *fixed* λ_f. -/
theorem fundamental_strict {Q : ℝ → ℝ → ℝ} {κf : ℝ} (hp : 0 < μ)
    (hb : μ ≤ muBound κ₂ K c) (hB : 0 < B) (hf : D.frequency μ < κf)
    (hz : Q 0 (D.frequency μ) = theta τ (D.frequency μ))
    (hc : ContinuousOn (fun t => Q t (D.frequency μ)) (Icc 0 B))
    (hd : ∀ t ∈ Ioo 0 B, deriv (fun s => Q s (D.frequency μ)) t < 0) :
    growth κf (Q B) (D.frequency μ) < D.frequency μ * μ := by
  obtain ⟨hm, ht⟩ := D.selected hp hb
  have hpos := D.near_pos.trans_le hm.1
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc 0 B) hc
    (by rw [interior_Icc]; exact hd)
  have hdrop : Q B (D.frequency μ) < Q 0 (D.frequency μ) :=
    hanti (left_mem_Icc.mpr hB.le) (right_mem_Icc.mpr hB.le) hB
  rw [hz, theta, ht] at hdrop
  rw [growth, rate, ite_eq_left (show D.frequency μ ∈ Ioo 0 κf from ⟨hpos, hf⟩)]
  exact mul_lt_mul_of_pos_left ((Real.sqrt_lt' hp).mpr hdrop) hpos

/-- The preceding estimates now supply all geometric and regularity
requirements of the exceptional-set argument of Lemma 4.8(i). -/
theorem exceptional_data {Q : ℝ → ℝ → ℝ} {κf κe learly k₁ : ℝ}
    (hp : 0 < μ) (hb : μ ≤ muBound κ₂ K c) (hB : 0 < B) (hk : k₁ < 1)
    (hle : D.frequency μ ≤ learly) (he : κe ≤ κf) (hf : κf ≤ K)
    (hshift : learly - D.frequency μ + (K - κe) < μ ^ 2 / C)
    (hz : Q 0 (D.frequency μ) = theta τ (D.frequency μ))
    (hc : ContinuousOn (fun t => Q t (D.frequency μ)) (Icc 0 B))
    (hd : ∀ t ∈ Ioo 0 B, deriv (fun s => Q s (D.frequency μ)) t < 0)
    (hpos : ∀ x ∈ Ioo 0 κf, 0 ≤ Q B x)
    (han : AnalyticOnNhd ℝ (Q B) (Ioo 0 κf))
    (hu : ∀ x ∈ Ioo 0 κf, Q B x ≤ A * (1 - x / κf) * (x ^ (2 * α) + B * x ^ (-(1 - α)))) :
    Exceptional.Spectral
      (Exceptional.frozen (growth κf (Q B)) k₁ μ (D.frequency μ) learly κe)
      (κf / D.frequency μ) := by
  have hcross := below_early_threshold D hp hb hshift
  have hlf := hle.trans_lt (hcross.trans_le he)
  have hr := D.frequency_bounds hp hb
  have hκ := (hr.1.trans_le hr.2.1).trans hlf
  exact Exceptional.spectral_of_frozen hk hp hκ hf (he.trans hf) hr.2.1 hle
    (fundamental_strict D hp hb hB hlf hz hc hd) hcross growth_left
    (fun _ h => growth_right h)
    (growth_sq_continuous D.alpha_pos hκ hpos han hu) (growth_sq_analytic hpos han)

omit D in
/-- The small-time displacement is negligible compared to μ². The lower
cutoff is independent of the strip once the constants are fixed. -/
theorem shift_scale (hC : 0 < C) (hM : 0 ≤ M) :
    ∀ᶠ L : ℝ in atTop, (1 + M) * Real.exp (Real.log L ^ 2) ^ (-(1 / 2) : ℝ)
      < ((L ^ 40)⁻¹) ^ 2 / C := by
  filter_upwards [eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually
    (eventually_gt_atTop 162), Real.tendsto_log_atTop.eventually
    (eventually_gt_atTop (Real.log (1 + M) + Real.log C))] with L hL hL' hL''
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (Real.exp_pos _),
    Real.log_exp, Real.log_div (by positivity) hC.ne', Real.log_pow,
    Real.log_inv, Real.log_pow]
  push_cast
  nlinarith

theorem large_scale_shift {κe learly Be L : ℝ}
    (hM : 0 ≤ M) (hb : 0 ≤ Be)
    (hnear : |learly - D.frequency μ| + Be ≤ Real.exp (Real.log L ^ 2) ^ (-(1 / 2) : ℝ))
    (hκ : K - κe ≤ M * Be)
    (hsmall : (1 + M) * Real.exp (Real.log L ^ 2) ^ (-(1 / 2) : ℝ) < μ ^ 2 / C) :
    learly - D.frequency μ + (K - κe) < μ ^ 2 / C := by
  have hB := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hnear
  linarith [le_abs_self (learly - D.frequency μ), mul_le_mul_of_nonneg_left hB hM]

end Select

/-- Section 5.12 uses a two-sided lattice. Absolute value here implements
conjugation of the negative modes. Zero is an atom set apart from both
nonzero evolution problems. -/
inductive FirstBranch
  | zeroOutput
  | split
  | forward
deriving DecidableEq

def firstBranch (σ : ℝ → ℝ) (lam μ k : ℝ) : FirstBranch :=
  if k = 0 then .zeroOutput else if lam * μ < σ (lam * |k|) then .split else .forward

theorem first_zero (σ : ℝ → ℝ) (lam μ : ℝ) :
    firstBranch σ lam μ 0 = .zeroOutput := by simp [firstBranch]

theorem first_split {σ : ℝ → ℝ} {lam μ k : ℝ} :
    firstBranch σ lam μ k = .split ↔ k ≠ 0 ∧ lam * μ < σ (lam * |k|) := by
  by_cases h : k = 0 <;> simp [firstBranch, h]

section First

variable {κ₂ μ : ℝ} (D : RateData α κ₂ K c C (rate K q))
include D

/-- Exact resonance at the first integer frequency is a forward case. -/
theorem fundamental_equal (hp : 0 < μ) (hb : μ ≤ muBound κ₂ K c) :
    growth K q (D.frequency μ) = D.frequency μ * μ ∧
    firstBranch (growth K q) (D.frequency μ) μ 1 = .forward := by
  have h : growth K q (D.frequency μ) = D.frequency μ * μ := by
    rw [growth, (D.selected hp hb).2]
  exact ⟨h, by simp [firstBranch, h]⟩

/-- The gap in the real resolvent test 2.12(iii), for the same h as the
selector. It does not extend to arbitrary fractional spatial harmonics. -/
theorem harmonic_gap {n : ℕ} (hn : 2 ≤ n)
    (hp : 0 < μ) (hb : μ ≤ muBound κ₂ K c) :
    0 < (n : ℝ) * (3 / 4 * K * μ) / 2 ∧
    (n : ℝ) * (3 / 4 * K * μ) / 2 ≤
      (n : ℝ) * (D.frequency μ * μ) - growth K q (D.frequency μ) := by
  have h₁ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h₂, h₃, _⟩ := D.frequency_bounds hp hb
  have h₄ := mul_le_mul_of_nonneg_right h₃ hp.le
  have h₅ := mul_pos h₂ hp
  rw [(fundamental_equal D hp hb).1]
  exact ⟨by positivity, by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) h₅.le]⟩

/-- No integer harmonic is split. The higher ones are outside the unstable
band. The only zero output among integers is the actual zero mode. -/
theorem integer_branch (hp : 0 < μ) (hb : μ ≤ muBound κ₂ K c) (n : ℤ) :
    firstBranch (growth K q) (D.frequency μ) μ (n : ℝ) =
      if n = 0 then .zeroOutput else .forward := by
  by_cases hn : n = 0
  · simp [hn, first_zero]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [ite_eq_right hn, firstBranch, ite_eq_right hn']
  rcases lt_trichotomy (|n| : ℤ) 1 with h | h | h
  · have hnpos := abs_pos.mpr hn
    omega
  · have habs : |(n : ℝ)| = 1 := by exact_mod_cast h
    simp [habs, (fundamental_equal D hp hb).1]
  · have h₂ : (2 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast (show (2 : ℤ) ≤ |n| by omega)
    obtain ⟨hlo, hl, _⟩ := D.frequency_bounds hp hb
    have hf := hlo.trans_le hl
    have hu : K ≤ D.frequency μ * |(n : ℝ)| := by
      linarith [mul_le_mul_of_nonneg_left h₂ hf.le]
    rw [growth_right hu, ite_eq_right (not_lt.mpr (mul_pos hf hp).le)]

/-- A frequency r in physical units at which the rate is exactly 2h.
Unlike the harmonics in 2.12, this frequency is just *below* λ_f.
The two bounds on λ_f − r follow from secants on the high branch. -/
theorem double_resonance (hp : 0 < μ) (hb : μ ≤ muBound κ₂ K c)
    (hsmall : 16 * μ ^ 2 ≤ c * (K - κ₂)) :
    ∃ r ∈ Ioo κ₂ (D.frequency μ),
      3 * μ ^ 2 / C ≤ D.frequency μ - r ∧ D.frequency μ - r ≤ 8 * μ ^ 2 / c ∧
      growth K q r = 2 * (D.frequency μ * μ) := by
  let f := D.frequency μ
  let d := 8 * μ ^ 2 / c
  have hc := D.c_pos
  have hμ := sq_pos_of_pos hp
  have hd : 0 < d := by unfold d; positivity
  have hdc : c * d = 8 * μ ^ 2 := by unfold d; field_simp
  have hr := D.frequency_bounds hp hb
  have hf : 0 < f := hr.1.trans_le hr.2.1
  have hfK : f < K := hr.2.2.1
  have hθ : theta (rate K q) f = μ ^ 2 := by rw [theta, (D.selected hp hb).2]
  have hx : κ₂ < f - d := by
    have hgap : (K - f) * c ≤ μ ^ 2 := (le_div_iff₀ hc).mp hr.2.2.2.2.1
    apply (mul_lt_mul_iff_right₀ hc).mp
    linarith
  have hx' : f - d < f := sub_lt_self _ hd
  have hxd : 3 / 4 * f ≤ f - d := by linarith [D.near]
  have hlower : 9 * μ ^ 2 ≤ theta (rate K q) (f - d) := by
    have h := (D.drop_bounds hx.le hx' hfK.le).1
    linarith
  let F := fun x => x ^ 2 * theta (rate K q) x
  have hF : ContinuousOn F (Icc (f - d) f) :=
    (continuousOn_id.pow 2).mul
      (D.continuous.mono (Icc_subset_Icc (D.near_pos.trans hx).le hfK.le))
  have hlo : (2 * (f * μ)) ^ 2 < F (f - d) := by
    have hz : 0 < 3 / 4 * f := by positivity
    have hsq := pow_le_pow_left₀ hz.le hxd 2
    have hprod := mul_le_mul hsq hlower (by positivity) (sq_nonneg _)
    unfold F
    nlinarith [mul_pos (sq_pos_of_pos hf) hμ]
  have hhi : F f < (2 * (f * μ)) ^ 2 := by
    unfold F
    rw [hθ]
    nlinarith [mul_pos (sq_pos_of_pos hf) hμ]
  obtain ⟨r, hmem, he⟩ := intermediate_value_Ioo' hx'.le hF
    (show (2 * (f * μ)) ^ 2 ∈ Ioo (F f) (F (f - d)) from ⟨hhi, hlo⟩)
  have hrκ := hx.trans hmem.1
  have hrpos := D.near_pos.trans hrκ
  have hτ := D.positive r ⟨hrpos, hmem.2.trans hfK⟩
  have hres : growth K q r = 2 * (f * μ) := by
    refine (sq_eq_sq₀ (mul_pos hrpos hτ).le (by positivity)).mp ?_
    rw [mul_pow]
    exact he
  have hsq : 4 * μ ^ 2 ≤ theta (rate K q) r := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hf)).mp
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrpos.le hmem.2.le 2)
      (show 0 ≤ theta (rate K q) r from sq_nonneg _)
    unfold F at he
    linarith
  refine ⟨r, ⟨hrκ, hmem.2⟩, (div_le_iff₀ D.C_pos).mpr ?_, ?_, hres⟩
  · linarith [(D.drop_bounds hrκ.le hmem.2 hfK.le).2]
  · change f - r ≤ d
    linarith [hmem.1]

/-- On the segment between a double resonance and the selected frequency,
the growth rate is Lipschitz with constant of order 1/μ. -/
theorem near_double {r s : ℝ} (hp : 0 < μ) (hb : μ ≤ muBound κ₂ K c)
    (hr : κ₂ < r) (hrs : r ≤ s) (hs : s < D.frequency μ)
    (he : growth K q r = 2 * (D.frequency μ * μ)) :
    |growth K q s - growth K q r| ≤ (4 + C * K) * (s - r) / μ := by
  have h₀ := D.critical_pos
  have hC := D.C_pos
  have hm : μ ≤ 1 := hb.trans (min_le_left ..)
  have hμ : μ ^ 2 ≤ 1 := by nlinarith
  obtain ⟨hf, hτ⟩ := D.selected hp hb
  have hsK := hs.trans hf.2
  have hr₀ := D.near_pos.trans hr
  have hs₀ := hr₀.trans_le hrs
  have ht := D.positive r ⟨hr₀, hrs.trans_lt hsK⟩
  have ht' := D.positive s ⟨hs₀, hsK⟩
  have hθ := D.anti.antitoneOn
  have htμ : μ ≤ rate K q s := by
    have h := hθ (show s ∈ Icc κ₂ K from ⟨hr.le.trans hrs, hsK.le⟩) (Ico_subset_Icc_self hf) hs.le
    rw [theta, theta, hτ] at h
    exact (sq_le_sq₀ hp.le ht'.le).mp h
  have hts : rate K q s ≤ rate K q r := by
    apply (sq_le_sq₀ ht'.le ht.le).mp
    exact hθ ⟨hr.le, (hrs.trans_lt hsK).le⟩ ⟨hr.le.trans hrs, hsK.le⟩ hrs
  have htr : rate K q r ≤ 4 * μ := by
    apply (mul_le_mul_iff_right₀ hr₀).mp
    unfold growth at he
    have hh : 2 * D.frequency μ ≤ 4 * r := by linarith [D.near, hf.2]
    linarith [mul_le_mul_of_nonneg_right hh hp.le]
  have hd : theta (rate K q) r - theta (rate K q) s ≤ C * (s - r) := by
    rcases hrs.eq_or_lt with heq | hlt
    · simp [heq]
    exact (D.drop_bounds hr.le hlt hsK.le).2
  have hdiff : μ * (rate K q r - rate K q s) ≤ C * (s - r) := by
    unfold theta at hd
    nlinarith [mul_nonneg (sub_nonneg.mpr hts)
      (show 0 ≤ rate K q r + rate K q s - μ by linarith)]
  have hx := sub_nonneg.mpr hrs
  rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, abs_le]
  unfold growth
  constructor
  · have hfirst : r * rate K q r - s * rate K q s ≤ K * (rate K q r - rate K q s) := by
      linarith [mul_le_mul_of_nonneg_right (hrs.trans hsK.le) (sub_nonneg.mpr hts),
        mul_le_mul_of_nonneg_right hrs ht'.le]
    linarith [mul_le_mul_of_nonneg_right hfirst hp.le,
      mul_le_mul_of_nonneg_left hdiff h₀.le]
  · have hfirst : s * rate K q s - r * rate K q r ≤ (s - r) * (4 * μ) := by
      linarith [mul_le_mul_of_nonneg_left htr hx, mul_le_mul_of_nonneg_left hts hs₀.le]
    linarith [mul_le_mul_of_nonneg_right hfirst hp.le,
      mul_le_mul_of_nonneg_left hμ hx, mul_nonneg (mul_pos hC h₀).le hx]

/-- The fractional lattice of the first strip has a mode close to the
resonance. This is the counterexample in §5.12, Step 2. -/
theorem fractional_resonance {N : ℕ} (hN : 0 < N) (hp : 0 < μ)
    (hb : μ ≤ muBound κ₂ K c) (hsmall : 16 * μ ^ 2 ≤ c * (K - κ₂))
    (hmesh : K / N < 3 * μ ^ 2 / C) :
    ∃ n : ℤ, (n : ℝ) / N ∈ Ioo (0 : ℝ) 1 ∧
      |growth K q (D.frequency μ * ((n : ℝ) / N)) - 2 * (D.frequency μ * μ)| ≤
        (4 + C * K) * K / ((N : ℝ) * μ) := by
  obtain ⟨r, hr, hgap, _, he⟩ := double_resonance D hp hb hsmall
  have hf := D.frequency_bounds hp hb
  have hf₀ := hf.1.trans_le hf.2.1
  have hr₀ := D.near_pos.trans hr.1
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  let n := ⌈r * N / D.frequency μ⌉
  let s := D.frequency μ * ((n : ℝ) / N)
  have h₁ : r ≤ s := by
    have h := (div_le_iff₀ hf₀).mp (show r * N / D.frequency μ ≤ (n : ℝ) from Int.le_ceil _)
    unfold s
    rw [← mul_div_assoc, le_div_iff₀ hN₀]
    linarith
  have h₂ : s - r ≤ K / N := by
    have h := (lt_div_iff₀ hf₀).mp
      (show (n : ℝ) - 1 < r * N / D.frequency μ from sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _))
    unfold s
    rw [← mul_div_assoc, div_sub' hN₀.ne', div_le_div_iff_of_pos_right hN₀]
    linarith [hf.2.2.1]
  have hs : s < D.frequency μ := by linarith
  have hk : (n : ℝ) / N ∈ Ioo (0 : ℝ) 1 := by
    have hlow := hr₀.trans_le h₁
    exact ⟨pos_of_mul_pos_right hlow hf₀.le, (mul_lt_iff_lt_one_right hf₀).mp hs⟩
  refine ⟨n, hk, ?_⟩
  rw [← he]
  refine (near_double D hp hb hr.1 h₁ hs he).trans ?_
  have hK := D.critical_pos
  have hC := D.C_pos
  calc
    _ ≤ (4 + C * K) * (K / N) / μ := by gcongr
    _ = _ := by ring

end First

/-- An inverse on an eigendirection must pay the reciprocal of the
mismatch. In particular the conclusion applies to a complex graph space
viewed as a real normed space. -/
theorem inverse_cost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T R : E →L[ℝ] E} {v : E} {σ h L b : ℝ}
    (hv : v ≠ 0) (hT : T v = σ • v)
    (hR : R ((2 * h) • v - T v) = v)
    (hL : 0 < L) (hb : 0 < b) (herr : |σ - 2 * h| ≤ L / b) :
    b / L ≤ ‖R‖ := by
  have hest := R.le_opNorm ((2 * h) • v - T v)
  rw [hR, hT, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm, ← mul_assoc] at hest
  have h₀ : 1 ≤ ‖R‖ * |σ - 2 * h| := by
    exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp (by simpa using hest)
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left herr (norm_nonneg R))
  rw [← mul_div_assoc, le_div_iff₀ hb, one_mul] at h₁
  exact (div_le_iff₀ hL).mpr h₁

/-- The mesh is finer than required for any fixed multiple of μ³. This uses
the actual choice of N in Section 5.12. -/
theorem grid_scale (ha : 0 < α) (ha' : α < 1) (P : ℝ) :
    ∀ᶠ L : ℝ in atTop, P < (FirstScale.waveCount α L : ℝ) * ((L ^ 40)⁻¹) ^ 3 := by
  filter_upwards [eventually_gt_atTop P, eventually_ge_atTop 1] with L hP hL
  have hL₀ := zero_lt_one.trans_le hL
  rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
  have h₁ : (121 : ℝ) ≤ 200 / α := by rw [le_div_iff₀ ha]; linarith
  calc
    _ < L * (L ^ 40) ^ 3 := mul_lt_mul_of_pos_right hP (by positivity)
    _ = L ^ (121 : ℕ) := by ring
    _ = L ^ (121 : ℝ) := by norm_cast
    _ ≤ L ^ (200 / α) := Real.rpow_le_rpow_of_exponent_le hL h₁
    _ ≤ _ := Nat.le_ceil _

/-- At the actual first-strip scales, for every proposed bound P μ⁻² there
is a nonzero fractional lattice mode with mismatch smaller than μ²/P.
The mode uses the strict split. -/
theorem fractional_test {κ₂ P : ℝ} (D : RateData α κ₂ K c C (rate K q))
    (ha : α < 1) (hP : 0 < P) :
    ∀ᶠ L : ℝ in atTop,
      let μ := (L ^ 40)⁻¹
      let N := FirstScale.waveCount α L
      ∃ n : ℤ, (n : ℝ) / N ∈ Ioo (0 : ℝ) 1 ∧
        firstBranch (growth K q) (D.frequency μ) μ ((n : ℝ) / N) = .split ∧
        |growth K q (D.frequency μ * ((n : ℝ) / N)) - 2 * (D.frequency μ * μ)| < μ ^ 2 / P := by
  have hK := D.critical_pos
  have hC := D.C_pos
  have hc := D.c_pos
  have ht : Tendsto (fun L : ℝ => (L ^ 40)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num : (40 : ℕ) ≠ 0)).inv_tendsto_atTop
  have ht₂ : Tendsto (fun L : ℝ => 16 * ((L ^ 40)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (ht.pow 2).const_mul 16
  filter_upwards [eventually_ge_atTop 2, ht.eventually (gt_mem_nhds D.muBound_pos),
    ht.eventually (gt_mem_nhds (show 0 < 3 / 4 * K * P by positivity)),
    ht₂.eventually (gt_mem_nhds (mul_pos hc (sub_pos.mpr D.below))),
    grid_scale D.alpha_pos ha (K * C),
    grid_scale D.alpha_pos ha ((4 + C * K) * K * P)] with L hL hb hsmall hgap h₁ h₂
  let μ := (L ^ 40)⁻¹
  let N := FirstScale.waveCount α L
  have hL₀ : 0 < L := by linarith
  have hp : 0 < μ := by unfold μ; positivity
  have hN : 0 < (N : ℝ) :=
    hL₀.trans_le (FirstScale.waveCount_bounds D.alpha_pos ha hL).2.1
  have hm : μ ≤ 1 := hb.le.trans (min_le_left ..)
  have h₃ : μ ^ 3 ≤ μ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg μ)]
  have hmesh : K / (N : ℝ) < 3 * μ ^ 2 / C := by
    rw [div_lt_div_iff₀ hN hC]
    change K * C < (N : ℝ) * μ ^ 3 at h₁
    linarith [mul_le_mul_of_nonneg_left h₃ hN.le, mul_pos hN (sq_pos_of_pos hp)]
  obtain ⟨n, hn, he⟩ := fractional_resonance D (by exact_mod_cast hN : 0 < N)
    hp hb.le hgap.le hmesh
  have he' : |growth K q (D.frequency μ * ((n : ℝ) / N)) - 2 * (D.frequency μ * μ)| <
      μ ^ 2 / P := by
    refine he.trans_lt ?_
    rw [div_lt_div_iff₀ (mul_pos hN hp) hP]
    change (4 + C * K) * K * P < (N : ℝ) * μ ^ 3 at h₂
    linarith
  refine ⟨n, hn, first_split.mpr ⟨hn.1.ne', ?_⟩, he'⟩
  rw [abs_of_pos hn.1]
  have hlam := (D.frequency_bounds hp hb.le).2.1
  have htol : μ ^ 2 / P < D.frequency μ * μ := by
    rw [div_lt_iff₀ hP]
    change μ < 3 / 4 * K * P at hsmall
    linarith [mul_lt_mul_of_pos_right
      (hsmall.trans_le (mul_le_mul_of_nonneg_right hlam hP.le)) hp]
  linarith [(abs_lt.mp he').1]

/-- The grid obstruction as an operator inequality. For the specified
mode an inverse, if defined, costs more than P μ⁻². -/
theorem no_uniform_grid_resolvent {κ₂ P : ℝ}
    (D : RateData α κ₂ K c C (rate K q)) (ha : α < 1) (hP : 0 < P)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ᶠ L : ℝ in atTop,
      let μ := (L ^ 40)⁻¹
      let N := FirstScale.waveCount α L
      ∃ n : ℤ, (n : ℝ) / N ∈ Ioo (0 : ℝ) 1 ∧
        ∀ (T R : E →L[ℝ] E) (v : E), v ≠ 0 →
          T v = growth K q (D.frequency μ * ((n : ℝ) / N)) • v →
          R ((2 * (D.frequency μ * μ)) • v - T v) = v →
          P / μ ^ 2 < ‖R‖ := by
  filter_upwards [eventually_gt_atTop 0, fractional_test D ha
    (show 0 < P + 1 by positivity)] with L hL htest
  obtain ⟨n, hn, _, he⟩ := htest
  refine ⟨n, hn, ?_⟩
  intro T R v hv hT hR
  have hp : 0 < ((L ^ 40)⁻¹) ^ 2 := by positivity
  exact (div_lt_div_of_pos_right (show P < P + 1 by linarith) hp).trans_le
    (inverse_cost hv hT hR hp (by positivity) he.le)

end Gsqg.Band
