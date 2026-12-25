module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure of absolute convergence for three continuous inputs

For the cubic term in (3.19)–(3.20) (`nl:Dn`, `nl:Dnx`), the variables of integration
are the horizontal displacement `r` and the second vertical coordinate `y'`.
We use a one-sided subcone with `r / 4 < a - y' < r / 2`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Gsqg.Cusp

noncomputable section

/-- A lower bound on a cone of width proportional to r forces logarithmic divergence. -/
theorem not_integrable_cone (F : ℝ × ℝ → ℝ) {a ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (h : ∀ r ∈ Ioo 0 ε, ∀ y ∈ Ioo (a - r / 2) (a - r / 4), C / r ^ 2 ≤ |F (r, y)|) :
    ¬ Integrable F (volume.prod volume) := by
  intro hF
  have hinv : IntegrableOn (fun r : ℝ => r ^ (-1 : ℝ)) (Ioo 0 ε) := by
    refine (hF.integral_norm_prod_left.const_mul (4 / C)).integrableOn.mono' ?_ ?_
    · simp only [Real.rpow_neg_one]
      exact measurable_id.inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hF.prod_right_ae]
      with r hr hslice
    have hr0 := hr.1
    have hlen : a - r / 2 ≤ a - r / 4 := by linarith
    have hconst := setIntegral_ge_of_const_le_real (μ := volume)
      (f := fun y : ℝ => ‖F (r, y)‖) measurableSet_Ioo
      (by simp [Real.volume_Ioo]) (fun y hy => by simpa using h r hr y hy)
      hslice.norm.integrableOn
    rw [Real.volume_real_Ioo_of_le hlen] at hconst
    rw [Real.rpow_neg_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0)]
    calc
      r⁻¹ = (4 / C) * (C / r ^ 2 * (a - r / 4 - (a - r / 2))) := by field_simp; ring
      _ ≤ (4 / C) * ∫ y, ‖F (r, y)‖ :=
        mul_le_mul_of_nonneg_left
          (hconst.trans (setIntegral_le_integral hslice.norm
            (ae_of_all _ (fun _ => norm_nonneg _)))) (by positivity)
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hε).mp hinv)

/-- A measurable minorant shows that even the lower integral is infinite.
No measurability of the test integrand is needed. -/
theorem cone_lintegral_eq_top (F : ℝ × ℝ → ℝ) {a ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (h : ∀ r ∈ Ioo 0 ε, ∀ y ∈ Ioo (a - r / 2) (a - r / 4), C / r ^ 2 ≤ |F (r, y)|) :
    (∫⁻ z, ‖F z‖ₑ ∂volume.prod volume) = ∞ := by
  let S := {z : ℝ × ℝ | z.1 ∈ Ioo 0 ε ∧ z.2 ∈ Ioo (a - z.1 / 2) (a - z.1 / 4)}
  have hS : MeasurableSet S :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurableSet_lt (measurable_const.sub (measurable_fst.div_const 2))
        measurable_snd).inter (measurableSet_lt measurable_snd
        (measurable_const.sub (measurable_fst.div_const 4))))
  let g := S.indicator (fun z : ℝ × ℝ => C / z.1 ^ 2)
  have hg : Measurable g :=
    (measurable_const.div (measurable_fst.pow_const (2 : ℕ))).indicator hS
  by_contra hfin
  have hF : HasFiniteIntegral F (volume.prod volume) :=
    hasFiniteIntegral_iff_eNorm.mpr (lt_top_iff_ne_top.mpr hfin)
  refine not_integrable_cone g (a := a) hε hC ?_ ⟨hg.aestronglyMeasurable, hF.mono ?_⟩
  · intro r hr y hy
    rw [show g (r,y) = C / r ^ 2 from indicator_of_mem (show (r, y) ∈ S from ⟨hr, hy⟩) _]
    exact le_abs_self _
  · filter_upwards with z
    by_cases hz : z ∈ S
    · rw [show g z = C / z.1 ^ 2 from indicator_of_mem hz _,
          Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
      exact h z.1 hz.1 z.2 hz.2
    · rw [show g z = 0 from indicator_of_notMem hz _, norm_zero]
      exact norm_nonneg _

/-- The uncut kernel as a function of its vertical argument. -/
def kernel (c α r v : ℝ) := c * (r ^ 2 + v ^ 2) ^ (-α / 2)

theorem kernel_deriv {r : ℝ} (hr : 0 < r) (c α v : ℝ) :
    deriv (kernel c α r) v =
      c * (2 * v * (-α / 2) * (r ^ 2 + v ^ 2) ^ (-α / 2 - 1)) := by
  have h : HasDerivAt (fun x : ℝ => r ^ 2 + x ^ 2) (2 * v) v := by
    simpa using ((hasDerivAt_id' v).pow 2).const_add (r ^ 2)
  exact ((h.rpow_const (p := -α / 2) (Or.inl (by dsimp; positivity))).const_mul c).deriv

/-- Vertical Hessian with the normalization and sign of §3. -/
theorem kernel_deriv_deriv {r : ℝ} (hr : 0 < r) (c α v : ℝ) :
    deriv (deriv (kernel c α r)) v =
      c * α * ((1 + α) * v ^ 2 - r ^ 2) / (r ^ 2 + v ^ 2) ^ (2 + α / 2) := by
  have hx : 0 < r ^ 2 + v ^ 2 := by positivity
  have h : HasDerivAt (fun x : ℝ => r ^ 2 + x ^ 2) (2 * v) v := by
    simpa using ((hasDerivAt_id' v).pow 2).const_add (r ^ 2)
  have h₁ := (((hasDerivAt_id' v).const_mul 2).mul_const (-α / 2))
  have h₂ := h.rpow_const (p := -α / 2 - 1) (Or.inl hx.ne')
  rw [show deriv (kernel c α r) = _ from funext (kernel_deriv hr c α)]
  refine ((h₁.mul h₂).const_mul c).deriv.trans ?_
  rw [show -α / 2 - 1 - 1 = -(2 + α / 2) by ring, Real.rpow_neg hx.le,
    show -α / 2 - 1 = -(2 + α / 2) + 1 by ring, Real.rpow_add_one hx.ne',
    Real.rpow_neg hx.le]
  field_simp
  ring

/-- The cut-off Hessian agrees with the homogeneous one on the small cone. -/
def cutKernel (ρ : ℝ → ℝ) (c α r v : ℝ) :=
  ρ (r / 8) * ρ (v / 8) * kernel c α r v

theorem cutKernel_deriv_deriv {ρ : ℝ → ℝ} (hρ : ∀ t : ℝ, |t| ≤ 1 / 2 → ρ t = 1)
    {r v : ℝ} (hr : 0 < r) (hr' : r < 4) (hv : |v| < 4) (c α : ℝ) :
    deriv (deriv (cutKernel ρ c α r)) v =
      c * α * ((1 + α) * v ^ 2 - r ^ 2) / (r ^ 2 + v ^ 2) ^ (2 + α / 2) := by
  have heq : cutKernel ρ c α r =ᶠ[𝓝 v] kernel c α r := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hv)] with x hx
    have h₁ := hρ (r / 8) (by rw [abs_of_pos (by positivity)]; linarith)
    have h₂ := hρ (x / 8) (by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith)
    simp [cutKernel, h₁, h₂]
  exact heq.deriv.deriv_eq.trans (kernel_deriv_deriv hr c α v)

/-- The power in the denominator on the chosen subcone. -/
lemma cone_power {α r v : ℝ} (hα : 0 < α) (hα' : α < 1) (hr : 0 < r)
    (hlo : r / 4 < v) (hhi : v < r / 2) :
    (r ^ 2 + v ^ 2) ^ (2 + α / 2) ≤ 32 * r ^ 4 * v ^ α := by
  have hv : 0 < v := by linarith
  have h₁ : r ^ 2 + v ^ 2 ≤ 2 * r ^ 2 := by nlinarith [(sq_lt_sq₀ hv.le hr.le).2 (by linarith)]
  have h₂ : r ^ 2 + v ^ 2 ≤ (8 * v) ^ 2 := by
    nlinarith [(sq_lt_sq₀ hr.le (show 0 ≤ 4*v by positivity)).2 (by linarith)]
  have h₃ : (8 : ℝ) ^ α ≤ 8 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (8 : ℝ)) hα'.le
  have h₄ : (r ^ 2 + v ^ 2) ^ (α / 2) ≤ 8 * v ^ α := by
    calc
      _ ≤ ((8 * v) ^ 2) ^ (α / 2) := Real.rpow_le_rpow (by positivity) h₂ (by positivity)
      _ = (8 * v) ^ α := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num
        congr 1; ring
      _ ≤ _ := by rw [Real.mul_rpow (by norm_num) hv.le]; gcongr
  rw [Real.rpow_add (by positivity), Real.rpow_two]
  calc
    _ ≤ (2 * r ^ 2) ^ 2 * (8 * v ^ α) := by gcongr
    _ = _ := by ring

/-- The singularity remaining after multiplication by the cubic cusp. -/
theorem cone_hessian {α c r v : ℝ} (hα : 0 < α) (hα' : α < 1) (hc : 0 < c)
    (hr : 0 < r) (hlo : r / 4 < v) (hhi : v < r / 2) :
    c * α / (64 * r ^ 2) ≤
      |c * α * ((1 + α) * v ^ 2 - r ^ 2) / (r ^ 2 + v ^ 2) ^ (2 + α / 2)| * v ^ α := by
  have hv : 0 < v := by linarith
  have hnum : r ^ 2 / 2 ≤ |(1 + α) * v ^ 2 - r ^ 2| := by
    refine le_trans ?_ (neg_le_abs _)
    nlinarith [mul_le_mul_of_nonneg_right hα'.le (sq_nonneg v),
      (sq_lt_sq₀ hv.le (show 0 ≤ r / 2 by positivity)).2 hhi]
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < c * α),
      abs_of_pos (by positivity : 0 < (r ^ 2 + v ^ 2) ^ (2 + α / 2))]
  calc
    _ = c * α * (r ^ 2 / 2) / (32 * r ^ 4 * v ^ α) * v ^ α := by field_simp; ring
    _ ≤ _ := by
      have := cone_power hα hα' hr hlo hhi
      gcongr

/-- The odd vertical test profile. Its value at 0 is immaterial on the two strips. -/
def cusp (α a y : ℝ) := Real.sign y * abs (|y| - a) ^ (α / 3)

lemma cusp_odd (α a y : ℝ) : cusp α a (-y) = -cusp α a y := by
  simp [cusp, Real.sign_neg]

lemma cusp_continuousOn {E : Set ℝ} (hE : 0 ∉ E) {α : ℝ} (hα : 0 < α) (a : ℝ) :
    ContinuousOn (cusp α a) E := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  have hsign : ContinuousAt Real.sign y := by
    have hy0 : y ≠ 0 := fun he => hE (he ▸ hy)
    rcases lt_or_gt_of_ne hy0 with h | h
    · exact (continuousAt_const (y := (-1 : ℝ))).congr
        ((gt_mem_nhds h).mono (fun _ hz => (Real.sign_of_neg hz).symm))
    · exact (continuousAt_const (y := (1 : ℝ))).congr
        ((lt_mem_nhds h).mono (fun _ hz => (Real.sign_of_pos hz).symm))
  exact hsign.mul ((continuous_abs.continuousAt.sub continuousAt_const).abs.rpow_const
    (Or.inr (by positivity)))

/-- At x=0, a horizontal modulation m contributes its displaced value cubed. -/
lemma cusp_diff_cube {α a y : ℝ} (hα : 0 < α) (ha : 0 < a) (hy : 0 < y) (hya : y < a)
    (u w : ℝ) :
    |(u * cusp α a a - w * cusp α a y) ^ 3| = |w| ^ 3 * (a - y) ^ α := by
  have h0 : cusp α a a = 0 := by
    simp [cusp, abs_of_pos ha, Real.zero_rpow (show α / 3 ≠ 0 by positivity)]
  have h1 : cusp α a y = (a - y) ^ (α / 3) := by
    rw [cusp, Real.sign_of_pos hy, abs_of_pos hy, one_mul, abs_sub_comm,
        abs_of_pos (sub_pos.mpr hya)]
  rw [h0, h1, mul_zero, zero_sub, abs_pow, abs_neg, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hya) _), mul_pow,
      ← Real.rpow_mul_natCast (sub_nonneg.mpr hya.le)]
  norm_num

/-- The cubic physical-space integrand including its prefactor at `(0,a)`. -/
def cubic (p ρ m : ℝ → ℝ) (α c a lam : ℝ) (z : ℝ × ℝ) : ℝ :=
  -(1 / 6 : ℝ) * p z.2 * deriv (deriv (cutKernel ρ c α z.1)) (a - z.2) *
    (m 0 * cusp α a a - m (-lam * z.1) * cusp α a z.2) ^ 3

theorem cubic_cone_bound {p ρ m : ℝ → ℝ} {α c a lam r y P : ℝ}
    (hρ : ∀ t : ℝ, |t| ≤ 1 / 2 → ρ t = 1) (hα : 0 < α) (hα' : α < 1)
    (hc : 0 < c) (ha : 0 < a) (hr : 0 < r) (hr' : r < 4)
    (hy : 0 < y) (hlo : r / 4 < a - y) (hhi : a - y < r / 2)
    (_hP : 0 < P) (hp : P ≤ p y) (hm : 1 / 2 ≤ m (-lam * r)) :
    (P * c * α / 3072) / r ^ 2 ≤ |cubic p ρ m α c a lam (r, y)| := by
  have hv : 0 < a - y := by linarith
  have hv' : |a - y| < 4 := by rw [abs_of_pos hv]; linarith
  have hp' : P ≤ |p y| := hp.trans (le_abs_self _)
  have hm' : 1 / 2 ≤ |m (-lam * r)| := hm.trans (le_abs_self _)
  dsimp only [cubic]
  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6),
    cutKernel_deriv_deriv hρ hr hr' hv', cusp_diff_cube hα ha hy (sub_pos.mp hv)]
  have hh := cone_hessian hα hα' hc hr hlo hhi
  calc
    _ = (1 / 6) * P * (1 / 2) ^ 3 * (c * α / (64 * r ^ 2)) := by ring
    _ ≤ (1 / 6) * |p y| * |m (-lam * r)| ^ 3 *
        (|c * α * ((1 + α) * (a - y) ^ 2 - r ^ 2) /
          (r ^ 2 + (a - y) ^ 2) ^ (2 + α / 2)| * (a - y) ^ α) := by gcongr
    _ = _ := by ring

/-- Actual nonintegrability on the product of the horizontal line and the vertical
strip. Only local conditions on the coefficient and the modulation are used. -/
theorem cubic_lintegral_eq_top {p ρ m : ℝ → ℝ} {E : Set ℝ} {α c a : ℝ} (lam : ℝ)
    (hE : MeasurableSet E) (haE : a ∈ interior E)
    (hρ : ∀ t : ℝ, |t| ≤ 1 / 2 → ρ t = 1) (hα : 0 < α) (hα' : α < 1)
    (hc : 0 < c) (ha : 0 < a) (hp : ContinuousAt p a) (hp' : 0 < p a)
    (hm : ContinuousAt m 0) (hm' : m 0 = 1) :
    (∫⁻ z, ‖cubic p ρ m α c a lam z‖ₑ ∂volume.prod (volume.restrict E)) = ∞ := by
  have hwindow : ∀ᶠ y in 𝓝 a, y ∈ E ∧ 0 < y ∧ p a / 2 < p y := by
    exact (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp haE)).and
      ((eventually_gt_nhds ha).and (hp.eventually (eventually_gt_nhds (half_lt_self hp'))))
  have hmod : ∀ᶠ r : ℝ in 𝓝 0, r < 4 ∧ 1 / 2 < m (-lam * r) := by
    have hm₀ : ContinuousAt (fun r : ℝ => m (-lam * r)) 0 :=
      hm.comp_of_eq (continuousAt_const.mul continuousAt_id) (mul_zero _)
    exact (eventually_lt_nhds (by norm_num : (0 : ℝ) < 4)).and
      (hm₀.eventually (eventually_gt_nhds (by simp [hm']; norm_num)))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hwindow
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp hmod
  have hi : (∫⁻ z, ‖(univ ×ˢ E).indicator (cubic p ρ m α c a lam) z‖ₑ
      ∂volume.prod volume) = ∫⁻ z, ‖cubic p ρ m α c a lam z‖ₑ
      ∂volume.prod (volume.restrict E) := by
    simp_rw [eNorm_indicator_eq_indicator_eNorm]
    rw [lintegral_indicator (MeasurableSet.univ.prod hE), ← Measure.prod_restrict,
        Measure.restrict_univ]
  rw [← hi]
  refine cone_lintegral_eq_top _ (a := a) (lt_min hδ hε)
    (C := p a / 2 * c * α / 3072) (by positivity) ?_
  intro r hr y hy
  obtain ⟨hr0, hr'⟩ := hr
  obtain ⟨hrδ, hrε⟩ := lt_min_iff.mp hr'
  obtain ⟨hylo, hyhi⟩ := hy
  obtain ⟨hyE, hy0, hyp⟩ := hδ' (y := y) (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith)
  obtain ⟨hr4, hrm⟩ := hε' (y := r) (by
    rwa [Real.dist_eq, sub_zero, abs_of_pos hr0])
  rw [Set.indicator_of_mem (show (r, y) ∈ univ ×ˢ E from ⟨mem_univ r, hyE⟩)]
  exact cubic_cone_bound hρ hα hα' hc ha hr0 hr4 hy0 (by linarith) (by linarith)
    (half_pos hp') hyp.le hrm.le

/-- Two cusp tests. The first uses the constant mode and the second only the modes ±1. -/
theorem two_tests {p ρ : ℝ → ℝ} {E : Set ℝ} {α c a : ℝ} (lam : ℝ)
    (hE : MeasurableSet E) (haE : a ∈ interior E)
    (hρ : ∀ t : ℝ, |t| ≤ 1 / 2 → ρ t = 1) (hα : 0 < α) (hα' : α < 1)
    (hc : 0 < c) (ha : 0 < a) (hp : ContinuousAt p a) (hp' : 0 < p a) :
    ((∫⁻ z, ‖cubic p ρ (fun _ => 1) α c a lam z‖ₑ ∂volume.prod (volume.restrict E)) = ∞) ∧
    ((∫⁻ z, ‖cubic p ρ Real.cos α c a lam z‖ₑ ∂volume.prod (volume.restrict E)) = ∞) :=
  ⟨cubic_lintegral_eq_top lam hE haE hρ hα hα' hc ha hp hp' continuousAt_const rfl,
    cubic_lintegral_eq_top lam hE haE hρ hα hα' hc ha hp hp'
      Real.continuous_cos.continuousAt Real.cos_zero⟩

/-- A profile with the normalization of §3.1 admits an interior test point.
Only positivity of the integral, continuity, and the support matter here. -/
theorem exists_test_point {E : Set ℝ} {p : ℝ → ℝ} {ε : ℝ} (hε : ε < 1)
    (hp : Continuous p) (hvan : ∀ y ∉ E, p y = 0)
    (hmass : ∫ y in Icc (1 - ε) (1 + ε), p y = 1) :
    ∃ a ∈ interior E, 0 < a ∧ 0 < p a := by
  obtain ⟨a, ha, hpa⟩ : ∃ a ∈ Icc (1 - ε) (1 + ε), 0 < p a := by
    by_contra! h
    have := setIntegral_nonpos (μ := volume) measurableSet_Icc h
    linarith
  refine ⟨a, mem_interior_iff_mem_nhds.mpr ?_, by linarith [ha.1], hpa⟩
  have h : ∀ᶠ y in 𝓝 a, 0 < p y := hp.continuousAt.eventually (eventually_gt_nhds hpa)
  exact h.mono (fun y hy => by
    by_contra hnot
    exact hy.ne' (hvan y hnot))

section Frequencies

variable {E : Set ℝ} [CompactSpace E] {μ : Measure ℝ}

/-- The two atomic coefficients of a cosine modulation. When n=0 they add up to
the entire profile at zero. In particular this formula uses no Lebesgue density. -/
def pair (f : C(E, ℂ)) (n : ℝ) : ℝ → C(E, ℂ) :=
  ({n} : Set ℝ).indicator (fun _ => (2 : ℂ)⁻¹ • f) +
  ({-n} : Set ℝ).indicator (fun _ => (2 : ℂ)⁻¹ • f)

omit [CompactSpace E] in
theorem pair_support (f : C(E, ℂ)) {n k : ℝ} (h₁ : k ≠ n) (h₂ : k ≠ -n) :
    pair f n k = 0 := by
  simp [pair, h₁, h₂]

theorem pair_integrable (f : C(E, ℂ)) {n : ℝ} (h₁ : μ {n} = 1) (h₂ : μ {-n} = 1) :
    Integrable (pair f n) μ := by
  have h {k : ℝ} (hk : μ {k} = 1) :
      Integrable (({k} : Set ℝ).indicator (fun _ => (2 : ℂ)⁻¹ • f)) μ :=
    (integrableOn_const (by simp [hk])).integrable_indicator (measurableSet_singleton k)
  exact (h h₁).add (h h₂)

omit [CompactSpace E] in
/-- Inversion in the horizontal variable against any measure with unit masses
at ±n. Taking the mixed measure of §3.1 gives precisely the two test inputs. -/
theorem pair_inversion (f : C(E, ℂ)) {n : ℝ} (h₁ : μ {n} = 1) (h₂ : μ {-n} = 1)
    (x : ℝ) (y : E) :
    (∫ k, Complex.exp ((k : ℂ) * x * Complex.I) * pair f n k y ∂μ) =
      (Real.cos (n * x) : ℂ) * f y := by
  let phase := fun k : ℝ => Complex.exp ((k : ℂ) * x * Complex.I)
  let term := fun u : ℝ => ({u} : Set ℝ).indicator (fun _ => phase u * ((2 : ℂ)⁻¹ * f y))
  have it {u : ℝ} (hu : μ {u} = 1) : Integrable (term u) μ :=
    (integrableOn_const (by simp [hu])).integrable_indicator (measurableSet_singleton u)
  have ev {u : ℝ} (hu : μ {u} = 1) : (∫ k, term u k ∂μ) = phase u * ((2 : ℂ)⁻¹ * f y) := by
    unfold term
    rw [integral_indicator (measurableSet_singleton _), integral_singleton]
    simp [measureReal_def, hu]
  have e : (fun k : ℝ => phase k * pair f n k y) = term n + term (-n) := by
    funext k
    have aux (u : ℝ) :
        phase k * (({u} : Set ℝ).indicator (fun _ => (2 : ℂ)⁻¹ • f) k) y = term u k := by
      by_cases h : k = u
      · subst k
        simp [term]
      · simp [term, h]
    simp only [pair, Pi.add_apply, add_apply, mul_add, aux]
  change (∫ k, phase k * pair f n k y ∂μ) = _
  rw [e, integral_add' (it h₁) (it h₂), ev h₁, ev h₂, Complex.ofReal_cos, Complex.cos]
  simp only [phase, Complex.ofReal_mul, Complex.ofReal_neg, neg_mul]
  ring

/-- For any horizontal cosine pair of unit-mass atoms the input belongs to
the class of continuous coefficients, but its cubic absolute integral is infinite.
Set n=0 for the constant mode and n=1 for the nonzero-frequency test.
The mixed measure satisfies the atomic premise by `Gsqg.Mixed.mixed_singleton`. -/
theorem exists_cubic_counterexample {p ρ : ℝ → ℝ} {α c ε n : ℝ} (lam : ℝ)
    (hE : MeasurableSet E) (hzero : 0 ∉ E)
    (h₁ : μ {n} = 1) (h₂ : μ {-n} = 1)
    (hρ : ∀ t : ℝ, |t| ≤ 1 / 2 → ρ t = 1) (hα : 0 < α) (hα' : α < 1)
    (hc : 0 < c) (hε : ε < 1) (hp : Continuous p) (hvan : ∀ y ∉ E, p y = 0)
    (hmass : ∫ y in Icc (1 - ε) (1 + ε), p y = 1) :
    ∃ a ∈ interior E, 0 < a ∧ 0 < p a ∧
      ∃ F : ℝ → C(E, ℂ), Integrable F μ ∧
        (∀ k : ℝ, k ≠ n → k ≠ -n → F k = 0) ∧
        (∀ (x : ℝ) (y : E), (∫ k, Complex.exp ((k : ℂ) * x * Complex.I) * F k y ∂μ) =
          (Real.cos (n * x) : ℂ) * cusp α a y) ∧
        (∫⁻ z, ‖cubic p ρ (fun x => Real.cos (n * x)) α c a lam z‖ₑ
          ∂volume.prod (volume.restrict E)) = ∞ := by
  obtain ⟨a, haE, ha, hp'⟩ := exists_test_point hε hp hvan hmass
  let f : C(E, ℂ) := ⟨fun y => cusp α a y,
    Complex.continuous_ofReal.comp (cusp_continuousOn hzero hα a).domRestrict⟩
  refine ⟨a, haE, ha, hp', pair f n, pair_integrable f h₁ h₂,
    fun _ => pair_support f, pair_inversion f h₁ h₂, ?_⟩
  exact cubic_lintegral_eq_top lam hE haE hρ hα hα' hc ha hp.continuousAt hp'
    (Real.continuous_cos.comp ((continuous_const (y := n)).mul continuous_id)).continuousAt
    (by simp)

end Frequencies

end

end Gsqg.Cusp
