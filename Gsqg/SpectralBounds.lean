module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Choice of the frequency on the upper branch (Lemma 2.11, `fr:lambda`)

The selection theorem uses the scalar content of Lemmas 2.5 and 2.7 at zero
shear. It assumes no continuity or differentiability at the endpoints. We
extend the rate by zero at the left endpoint only for choosing the other
root. All frequency bounds are in terms of the given constants, without a
uniformity claim in the exponent. The quartic expansion is proved both
from a signed continuation and directly from the critical spectral gap,
the local equations and the normalized eigenvector estimate of 2.6(iv).
The Hilbert space estimate and the derivative identity are proved below.
-/

open Set Filter Asymptotics
open scoped Topology

noncomputable section
namespace Gsqg.SpectralBounds

/-- The square of the positive growth parameter at zero shear. -/
def theta (τ : ℝ → ℝ) (x : ℝ) := τ x ^ 2

/-- Scalar input from `fr:spec`(i) and `fr:rate`(i)–(iii).
The constants bounding the size and derivative may be taken equal by taking
the smaller lower bound and the larger upper bound. -/
structure RateData (α κ₂ κ₀ c C : ℝ) (τ : ℝ → ℝ) : Prop where
  alpha_pos : 0 < α
  critical_pos : 0 < κ₀
  near : 3 / 4 * κ₀ ≤ κ₂
  below : κ₂ < κ₀
  c_pos : 0 < c
  C_pos : 0 < C
  left : τ 0 = 0
  right : τ κ₀ = 0
  positive : ∀ x ∈ Ioo 0 κ₀, 0 < τ x
  size : ∀ x ∈ Ioo 0 κ₀,
    c * x ^ (2 * α) * (κ₀ - x) ≤ theta τ x ∧ theta τ x ≤ C * x ^ (2 * α) * (κ₀ - x)
  smooth : DifferentiableOn ℝ (theta τ) (Ioo 0 κ₀)
  slope : ∀ x ∈ Ioo κ₂ κ₀, -C ≤ deriv (theta τ) x ∧ deriv (theta τ) x ≤ -c

/-- A scale chosen independently of the value of the profile at the lower
endpoint of the upper branch. -/
def muBound (κ₂ κ₀ c : ℝ) : ℝ := min 1 (Real.sqrt (c * (κ₀ - κ₂) / 2))

variable {α κ₂ κ₀ c C : ℝ} {τ : ℝ → ℝ}

namespace RateData

variable (D : RateData α κ₂ κ₀ c C τ)
include D

theorem near_pos : 0 < κ₂ := by linarith [D.near, D.critical_pos]

theorem muBound_pos : 0 < muBound κ₂ κ₀ c :=
  lt_min zero_lt_one (Real.sqrt_pos.2 (half_pos (mul_pos D.c_pos (sub_pos.2 D.below))))

/-- Both endpoint continuities follow by squeezing against the same upper bound. -/
theorem continuous : ContinuousOn (theta τ) (Icc 0 κ₀) := by
  have ha := D.alpha_pos
  let M := fun x : ℝ => C * x ^ (2 * α) * (κ₀ - x)
  have hM : Continuous M :=
    (continuous_const.mul (Real.continuous_rpow_const (by positivity : 0 ≤ 2 * α))).mul
      (continuous_const.sub continuous_id)
  have hend : ∀ x, x = 0 ∨ x = κ₀ → theta τ x = 0 ∧ M x = 0 := by
    rintro x (rfl | rfl) <;>
      simp [theta, M, D.left, D.right, Real.zero_rpow (by positivity : 2 * α ≠ 0)]
  have hub : ∀ y ∈ Icc 0 κ₀, theta τ y ≤ M y := by
    intro y hy
    by_cases he : y = 0 ∨ y = κ₀
    · rw [(hend y he).1, (hend y he).2]
    · push Not at he
      exact (D.size y ⟨lt_of_le_of_ne hy.1 he.1.symm, lt_of_le_of_ne hy.2 he.2⟩).2
  intro x hx
  by_cases he : x = 0 ∨ x = κ₀
  · change Tendsto (theta τ) (𝓝[Icc 0 κ₀] x) (𝓝 (theta τ x))
    have hu : Tendsto M (𝓝[Icc 0 κ₀] x) (𝓝 (M x)) := hM.continuousWithinAt
    rw [(hend x he).2] at hu
    rw [(hend x he).1]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (.of_forall fun _ => sq_nonneg _) (eventually_mem_nhdsWithin.mono hub)
  · push Not at he
    have hmem : x ∈ Ioo 0 κ₀ := ⟨lt_of_le_of_ne hx.1 he.1.symm, lt_of_le_of_ne hx.2 he.2⟩
    exact ((D.smooth x hmem).differentiableAt (isOpen_Ioo.mem_nhds hmem)).continuousAt.continuousWithinAt

/-- A secant at interior points or up to the threshold needs no derivative
at the threshold itself. -/
theorem secant {x y : ℝ} (hx : κ₂ ≤ x) (hxy : x < y) (hy : y ≤ κ₀) :
    ∃ z ∈ Ioo x y, deriv (theta τ) z * (y - x) = theta τ y - theta τ x := by
  have hx₀ := D.near_pos.le.trans hx
  obtain ⟨z, hz, h⟩ := exists_deriv_eq_slope (theta τ) hxy
    (D.continuous.mono (Icc_subset_Icc hx₀ hy))
    (D.smooth.mono (Ioo_subset_Ioo hx₀ hy))
  exact ⟨z, hz, (eq_div_iff (sub_pos.2 hxy).ne').mp h⟩

theorem drop_bounds {x y : ℝ} (hx : κ₂ ≤ x) (hxy : x < y) (hy : y ≤ κ₀) :
    c * (y - x) ≤ theta τ x - theta τ y ∧ theta τ x - theta τ y ≤ C * (y - x) := by
  obtain ⟨z, hz, h⟩ := D.secant hx hxy hy
  have hs := D.slope z ⟨hx.trans_lt hz.1, hz.2.trans_le hy⟩
  have hp := sub_nonneg.mpr hxy.le
  constructor
  · linarith [mul_le_mul_of_nonneg_right hs.2 hp]
  · linarith [mul_le_mul_of_nonneg_right hs.1 hp]

theorem endpoint_bounds {x : ℝ} (hx : x ∈ Ico κ₂ κ₀) :
    c * (κ₀ - x) ≤ theta τ x ∧ theta τ x ≤ C * (κ₀ - x) := by
  simpa [show theta τ κ₀ = 0 by simp [theta, D.right]] using
    D.drop_bounds hx.1 hx.2 le_rfl

theorem anti : StrictAntiOn (theta τ) (Icc κ₂ κ₀) := by
  intro x hx y hy hxy
  have h := (D.drop_bounds hx.1 hxy hy.2).1
  exact sub_pos.mp ((mul_pos D.c_pos (sub_pos.mpr hxy)).trans_le h)

theorem below_peak {μ : ℝ} (hp : 0 < μ) (hb : μ ≤ muBound κ₂ κ₀ c) :
    μ ^ 2 < theta τ κ₂ := by
  have h := pow_le_pow_left₀ hp.le (le_min_iff.mp hb).2 2
  have hpos := mul_pos D.c_pos (sub_pos.mpr D.below)
  rw [Real.sq_sqrt (half_pos hpos).le] at h
  exact h.trans_lt ((half_lt_self hpos).trans_le (D.endpoint_bounds ⟨le_rfl, D.below⟩).1)

theorem root_of_sq {x μ : ℝ} (hx : x ∈ Ioo 0 κ₀) (hp : 0 < μ)
    (he : theta τ x = μ ^ 2) : τ x = μ := by
  exact (sq_eq_sq₀ (D.positive x hx).le hp.le).mp he

/-- Unique upper root. There is no assertion of global uniqueness. -/
theorem high_root {μ : ℝ} (hp : 0 < μ) (hb : μ ≤ muBound κ₂ κ₀ c) :
    ∃! lam, lam ∈ Ico κ₂ κ₀ ∧ τ lam = μ := by
  have hv : μ ^ 2 ∈ Ioo (theta τ κ₀) (theta τ κ₂) :=
    ⟨by simpa [theta, D.right] using pow_pos hp 2, D.below_peak hp hb⟩
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo' D.below.le
    (D.continuous.mono (Icc_subset_Icc D.near_pos.le le_rfl)) hv
  refine ⟨x, ⟨⟨hx.1.le, hx.2⟩, D.root_of_sq ⟨D.near_pos.trans hx.1, hx.2⟩ hp he⟩, ?_⟩
  rintro y ⟨hy, hτ⟩
  apply D.anti.injOn (Ico_subset_Icc_self hy) (Ioo_subset_Icc_self hx)
  rw [he, theta, hτ]

/-- Existence of at least one lower root by the second application of IVT. -/
theorem low_root {μ : ℝ} (hp : 0 < μ) (hb : μ ≤ muBound κ₂ κ₀ c) :
    ∃ x ∈ Ioo 0 κ₂, τ x = μ := by
  have hv : μ ^ 2 ∈ Ioo (theta τ 0) (theta τ κ₂) :=
    ⟨by simpa [theta, D.left] using pow_pos hp 2, D.below_peak hp hb⟩
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo D.near_pos.le
    (D.continuous.mono (Icc_subset_Icc le_rfl D.below.le)) hv
  exact ⟨x, hx, D.root_of_sq ⟨hx.1, hx.2.trans D.below⟩ hp he⟩

/-- The exact gap estimates in 2.11, with explicit constants. -/
theorem gap {x μ : ℝ} (hx : x ∈ Ico κ₂ κ₀) (he : τ x = μ) :
    μ ^ 2 / C ≤ κ₀ - x ∧ κ₀ - x ≤ μ ^ 2 / c := by
  have h := D.endpoint_bounds hx
  rw [theta, he] at h
  exact ⟨(div_le_iff₀ D.C_pos).2 (by simpa [mul_comm] using h.2),
    (le_div_iff₀ D.c_pos).2 (by simpa [mul_comm] using h.1)⟩

/-- The frequency selected throughout Sections 3–6. Its value outside the admitted
small positive interval is immaterial. -/
def frequency (μ : ℝ) : ℝ := by
  classical
  exact if h : 0 < μ ∧ μ ≤ muBound κ₂ κ₀ c then
    Classical.choose (D.high_root h.1 h.2).exists
  else κ₀

theorem selected {μ : ℝ} (hp : 0 < μ) (hb : μ ≤ muBound κ₂ κ₀ c) :
    D.frequency μ ∈ Ico κ₂ κ₀ ∧ τ (D.frequency μ) = μ := by
  rw [frequency, dite_eq_left (And.intro hp hb)]
  exact Classical.choose_spec (D.high_root hp hb).exists

/-- Explicit constants for the bounds in Section 6, keeping the same
frequency in the growth rate and the quadratic gap. -/
theorem frequency_bounds {μ : ℝ} (hp : 0 < μ) (hb : μ ≤ muBound κ₂ κ₀ c) :
    0 < 3 / 4 * κ₀ ∧ 3 / 4 * κ₀ ≤ D.frequency μ ∧ D.frequency μ < κ₀ ∧
    μ ^ 2 / C ≤ κ₀ - D.frequency μ ∧ κ₀ - D.frequency μ ≤ μ ^ 2 / c ∧
    D.frequency μ * τ (D.frequency μ) = D.frequency μ * μ := by
  obtain ⟨hx, he⟩ := D.selected hp hb
  exact ⟨by linarith [D.critical_pos], D.near.trans hx.1, hx.2,
    (D.gap hx he).1, (D.gap hx he).2, congrArg _ he⟩

/-- The high branch excludes any additional roots in its interval. -/
theorem other_root_low {μ x : ℝ} (hp : 0 < μ) (hb : μ ≤ muBound κ₂ κ₀ c)
    (hx : x ∈ Ioo 0 κ₀) (he : τ x = μ) (hne : x ≠ D.frequency μ) : x ∈ Ioo 0 κ₂ := by
  refine ⟨hx.1, lt_of_not_ge fun h => hne ?_⟩
  exact (D.high_root hp hb).unique ⟨⟨h, hx.2⟩, he⟩ (D.selected hp hb)

omit D in
/-- Explicit factors for the power law of the other roots. -/
private theorem power_scale {μ B : ℝ} (ha : 0 < α) (hp : 0 < μ) (hB : 0 < B) :
    (μ ^ 2 / B) ^ (2 * α)⁻¹ = μ ^ (1 / α) / B ^ (2 * α)⁻¹ := by
  rw [Real.div_rpow (sq_nonneg μ) hB.le, ← Real.rpow_two μ, ← Real.rpow_mul hp.le]
  congr 2
  field_simp

theorem other_root_bounds {μ x : ℝ} (hp : 0 < μ) (hb : μ ≤ muBound κ₂ κ₀ c)
    (hx : x ∈ Ioo 0 κ₀) (he : τ x = μ) (hne : x ≠ D.frequency μ) :
    μ ^ (1 / α) / (C * κ₀) ^ (2 * α)⁻¹ ≤ x ∧
    x ≤ μ ^ (1 / α) / (c * (κ₀ - κ₂)) ^ (2 * α)⁻¹ := by
  have hlo := D.other_root_low hp hb hx he hne
  have hs := D.size x hx
  rw [theta, he] at hs
  have hA := mul_pos D.C_pos D.critical_pos
  have hB := mul_pos D.c_pos (sub_pos.mpr D.below)
  have hα := D.alpha_pos
  have hα₂ : 0 < 2 * α := by positivity
  have hxpow := Real.rpow_nonneg hx.1.le (2 * α)
  rw [← power_scale hα hp hA, ← power_scale hα hp hB,
    Real.rpow_inv_le_iff_of_pos (div_nonneg (sq_nonneg μ) hA.le) hx.1.le hα₂,
    Real.le_rpow_inv_iff_of_pos hx.1.le (div_nonneg (sq_nonneg μ) hB.le) hα₂,
    div_le_iff₀ hA, le_div_iff₀ hB]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (sub_le_self κ₀ hx.1.le) (mul_nonneg D.C_pos.le hxpow)]
  · linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hlo.2.le κ₀)
      (mul_nonneg D.c_pos.le hxpow)]

/-- `fr:lambda`, selection and uniform bounds. Here `lo` and `hi` are the
bounds on κ₀ in 2.4(iv). The width r = κ₀ - κ₂, c, C, lo and hi need only be
uniform for the chosen exponent, as in the parameter order in §6. -/
theorem select_band {lo hi : ℝ} (hlo : 0 < lo) (hl : lo ≤ κ₀) (hu : κ₀ ≤ hi) :
    muBound κ₂ κ₀ c ∈ Ioc 0 1 ∧
    ∀ μ ∈ Ioc 0 (muBound κ₂ κ₀ c),
      let f := D.frequency μ
      0 < 3 / 4 * lo ∧ 3 / 4 * lo ≤ f ∧ f ≤ hi ∧
      (∃! x, x ∈ Ico κ₂ κ₀ ∧ τ x = μ) ∧
      f ∈ Ico κ₂ κ₀ ∧ τ f = μ ∧ f * τ f = f * μ ∧
      μ ^ 2 / C ≤ κ₀ - f ∧ κ₀ - f ≤ μ ^ 2 / c ∧
      (∃ x ∈ Ioo 0 κ₂, τ x = μ) ∧
      ∀ x ∈ Ioo 0 κ₀, τ x = μ → x ≠ f →
        μ ^ (1 / α) / (C * hi) ^ (2 * α)⁻¹ ≤ x ∧
        x ≤ μ ^ (1 / α) / (c * (κ₀ - κ₂)) ^ (2 * α)⁻¹ := by
  refine ⟨⟨D.muBound_pos, min_le_left ..⟩, ?_⟩
  rintro μ ⟨hp, hb⟩
  obtain ⟨_, h₁, h₂, h₃, h₄, h₅⟩ := D.frequency_bounds hp hb
  obtain ⟨hf, ht⟩ := D.selected hp hb
  refine ⟨by positivity, by linarith, h₂.le.trans hu, D.high_root hp hb,
    hf, ht, h₅, h₃, h₄, D.low_root hp hb, ?_⟩
  intro x hx he hne
  obtain ⟨hx₁, hx₂⟩ := D.other_root_bounds hp hb hx he hne
  have hc := D.C_pos
  have hk := D.critical_pos
  have ha := D.alpha_pos
  refine ⟨le_trans ?_ hx₁, hx₂⟩
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hu hc.le) (by positivity))

omit D in
/-- The rate is artificially zero above the threshold. Its nontrivial left
derivative comes from the signed continuation, the negative of the lowest
eigenvalue. Only equality on a left neighborhood is needed. -/
private theorem deriv_agrees {g : ℝ → ℝ} (h : g =ᶠ[𝓝[<] κ₀] theta τ) :
    deriv g =ᶠ[𝓝[<] κ₀] deriv (theta τ) := by
  obtain ⟨a, ha, he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsLT ha] with z hz
  have hlocal : g =ᶠ[𝓝 z] theta τ :=
    mem_of_superset (isOpen_Ioo.mem_nhds hz) he
  exact hlocal.deriv_eq

theorem sharp_slope {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g κ₀)
    (he : g =ᶠ[𝓝[<] κ₀] theta τ) :
    -deriv g κ₀ ∈ Icc c C ∧
    Tendsto (fun x => -deriv (theta τ) x) (𝓝[<] κ₀) (𝓝 (-deriv g κ₀)) := by
  have hgd : ContDiffAt ℝ 1 (deriv g) κ₀ := hg.derivWithin (by norm_num)
  have ht : Tendsto (deriv (theta τ)) (𝓝[<] κ₀) (𝓝 (deriv g κ₀)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds hgd.continuousAt).congr' (deriv_agrees he)
  refine ⟨isClosed_Icc.mem_of_tendsto ht.neg ?_, ht.neg⟩
  filter_upwards [Ioo_mem_nhdsLT D.below] with x hx
  constructor <;> linarith [(D.slope x hx).1, (D.slope x hx).2]

/-- Quantitative estimate at a single root. An intermediate point from the
mean value theorem suffices, so no right derivative of the clipped rate is used. -/
private theorem expansion_error {μ d L a : ℝ} (hp : 0 < μ) (hb : μ ≤ muBound κ₂ κ₀ c)
    (hd : 0 < d) (hL : 0 < L) (ha : a < D.frequency μ)
    (hr : ∀ z ∈ Ioo a κ₀, |deriv (theta τ) z + d| ≤ L * |z - κ₀|) :
    |D.frequency μ - (κ₀ - μ ^ 2 / d)| ≤ L / (d * c ^ 2) * μ ^ 4 := by
  obtain ⟨hx, hτ⟩ := D.selected hp hb
  obtain ⟨z, hz, he⟩ := D.secant hx.1 hx.2 le_rfl
  rw [theta, D.right, theta, hτ] at he
  have heq :
      D.frequency μ - (κ₀ - μ ^ 2 / d) =
      -(deriv (theta τ) z + d) * (κ₀ - D.frequency μ) / d := by
    field_simp
    linarith
  have hgap := (D.gap hx hτ).2
  have hr' := hr z ⟨ha.trans hz.1, hz.2⟩
  rw [abs_of_neg (sub_neg.mpr hz.2)] at hr'
  have hh := sub_pos.mpr hx.2
  rw [heq, abs_div, abs_mul, abs_neg, abs_of_pos hh, abs_of_pos hd]
  have hpart : |deriv (theta τ) z + d| ≤ L * (μ ^ 2 / c) :=
    hr'.trans (mul_le_mul_of_nonneg_left (by linarith [hz.1]) hL.le)
  calc
    _ ≤ (L * (μ ^ 2 / c)) * (μ ^ 2 / c) / d := by
      have hc := D.c_pos
      exact div_le_div_of_nonneg_right
        (mul_le_mul hpart hgap hh.le (by positivity)) hd.le
    _ = _ := by ring

/-- A linear remainder in the derivative of the rate, from the left, suffices for
the full expansion. -/
theorem expansion_of_slope {d : ℝ} (hder :
    (fun x => deriv (theta τ) x - d) =O[𝓝[<] κ₀] (fun x => x - κ₀)) :
    -d ∈ Icc c C ∧ Tendsto (fun x => -deriv (theta τ) x) (𝓝[<] κ₀) (𝓝 (-d)) ∧
    (fun μ => D.frequency μ - (κ₀ - μ ^ 2 / (-d))) =O[𝓝[>] (0 : ℝ)] (fun μ => μ ^ 4) := by
  have hid : Tendsto (fun x => x - κ₀) (𝓝[<] κ₀) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => x) (𝓝[<] κ₀) (𝓝 κ₀)).sub_const κ₀)
  have hlim : Tendsto (deriv (theta τ)) (𝓝[<] κ₀) (𝓝 d) := by
    simpa using (hder.trans_tendsto hid).add_const d
  have hd : -d ∈ Icc c C := by
    refine isClosed_Icc.mem_of_tendsto hlim.neg ?_
    filter_upwards [Ioo_mem_nhdsLT D.below] with x hx
    constructor <;> linarith [(D.slope x hx).1, (D.slope x hx).2]
  refine ⟨hd, hlim.neg, ?_⟩
  obtain ⟨L, hL, hM⟩ := Asymptotics.isBigO_iff'.mp hder
  have hl : ∀ᶠ z in 𝓝[<] κ₀, |deriv (theta τ) z + -d| ≤ L * |z - κ₀| := by
    simpa [Real.norm_eq_abs, sub_eq_add_neg] using hM
  obtain ⟨a, ha, hr⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hl
  have hsmall : Tendsto (fun μ : ℝ => μ ^ 2 / c) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).pow 2).div_const c)
  refine Asymptotics.IsBigO.of_bound (L / ((-d) * c ^ 2)) ?_
  filter_upwards [Ioo_mem_nhdsGT D.muBound_pos,
    hsmall.eventually (gt_mem_nhds (sub_pos.mpr ha))] with μ hμ hgap
  have hx := (D.frequency_bounds hμ.1 hμ.2.le).2.2.2.2.1
  have hlow : a < D.frequency μ := by
    change μ ^ 2 / c < κ₀ - a at hgap
    linarith
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ μ ^ 4 from by positivity)] using
    D.expansion_error hμ.1 hμ.2.le (D.c_pos.trans_le hd.1) hL hlow (fun _ hz => hr hz)

/-- Continuation by a local signed extension.
The direct argument in `expansion_from_profile` avoids this extra input. -/
theorem expansion {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g κ₀)
    (he : g =ᶠ[𝓝[<] κ₀] theta τ) :
    ∃ d ∈ Icc c C, Tendsto (fun x => -deriv (theta τ) x) (𝓝[<] κ₀) (𝓝 d) ∧
    (fun μ => D.frequency μ - (κ₀ - μ ^ 2 / d)) =O[𝓝[>] (0 : ℝ)] (fun μ => μ ^ 4) := by
  refine ⟨-deriv g κ₀, D.expansion_of_slope ?_⟩
  have hgd : ContDiffAt ℝ 1 (deriv g) κ₀ := hg.derivWithin (by norm_num)
  have hh := (hgd.differentiableAt one_ne_zero).hasDerivAt.isBigO_sub.mono
    (nhdsWithin_le_nhds : 𝓝[<] κ₀ ≤ 𝓝 κ₀)
  exact hh.congr' ((deriv_agrees he).mono fun x hx => by simp [hx]) .rfl

/-- One lower cutoff for all strips. Every choice of `L` beyond it uses the
same branch and the same pair of bounds in Section 6. -/
theorem scaled_frequency :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧
      let μ := (L ^ 40)⁻¹
      τ (D.frequency μ) = μ ∧ 3 / 4 * κ₀ ≤ D.frequency μ ∧ D.frequency μ < κ₀ ∧
      (3 / 4 * κ₀) * μ ≤ D.frequency μ * μ ∧ D.frequency μ * μ ≤ κ₀ * μ := by
  have ht : Tendsto (fun L : ℝ => (L ^ 40)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num : (40 : ℕ) ≠ 0)).inv_tendsto_atTop
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (gt_mem_nhds D.muBound_pos)]
    with L hL hμ
  have hp : 0 < (L ^ 40)⁻¹ := by positivity
  obtain ⟨_, hlo, hhi, _⟩ := D.frequency_bounds hp hμ.le
  exact ⟨hL, (D.selected hp hμ.le).2, hlo, hhi, mul_le_mul_of_nonneg_right hlo hp.le,
    mul_le_mul_of_nonneg_right hhi.le hp.le⟩

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The differentiated Rayleigh quotient, in independent arguments frequency,
squared rate and normalized eigenvector. Here R = K⁻¹ and A, B are the derivatives
of K and D respectively. -/
def quotient (R A B : ℝ → E →L[ℝ] E) (p : ℝ × ℝ × E) : ℝ :=
  (p.2.1 * inner ℝ (R p.1 p.2.2) (A p.1 (R p.1 p.2.2)) -
    inner ℝ p.2.2 (B p.1 p.2.2)) / inner ℝ p.2.2 (R p.1 p.2.2)

omit D in
private theorem quotient_diff {R A B : ℝ → E →L[ℝ] E} {v : E}
    (hR : DifferentiableAt ℝ R κ₀) (hA : DifferentiableAt ℝ A κ₀)
    (hB : DifferentiableAt ℝ B κ₀) (hv : inner ℝ v (R κ₀ v) ≠ 0) :
    DifferentiableAt ℝ (quotient R A B) (κ₀, 0, v) := by
  let p := (κ₀, (0 : ℝ), v)
  have hp : DifferentiableAt ℝ (fun q : ℝ × ℝ × E => q.1) p := differentiableAt_fst
  have hq : DifferentiableAt ℝ (fun q : ℝ × ℝ × E => q.2.1) p :=
    differentiableAt_snd.fst
  have hu : DifferentiableAt ℝ (fun q : ℝ × ℝ × E => q.2.2) p :=
    differentiableAt_snd.snd
  have hr := (hR.comp p hp).clm_apply hu
  unfold quotient
  simp only [div_eq_mul_inv]
  exact ((hq.mul (hr.inner ℝ ((hA.comp p hp).clm_apply hr))).sub
    (hu.inner ℝ ((hB.comp p hp).clm_apply hu))).mul ((hu.inner ℝ hr).inv (by exact hv))

omit D in
private theorem quotient_eq (R A B : ℝ → E →L[ℝ] E) (x t : ℝ) (ξ η : E)
    (hη : R x ξ = η) (hn : inner ℝ ξ η = 1) (hx : ‖ξ‖ ≠ 0) :
    quotient R A B (x, t, ‖ξ‖⁻¹ • ξ) =
      t * inner ℝ η (A x η) - inner ℝ ξ (B x ξ) := by
  simp only [quotient, map_smul, hη, inner_smul_left, inner_smul_right, hn,
    conj_trivial]
  field_simp

omit [InnerProductSpace ℝ E] in
/-- Near the threshold the wave profile in Lemma 2.6(iv) and the squared rate
are both within O(κ₀ − κ) of their endpoint values. No derivative of the profile
at the threshold is needed. -/
private theorem profile_control {P : ℝ → E} {v : E}
    (hP : (fun x => P x - v) =O[𝓝[<] κ₀] (fun x => x - κ₀)) :
    (fun x => (x, theta τ x, P x) - (κ₀, 0, v)) =O[𝓝[<] κ₀] (fun x => x - κ₀) := by
  have ht : (fun x => theta τ x - 0) =O[𝓝[<] κ₀] (fun x => x - κ₀) := by
    apply IsBigO.of_bound C
    filter_upwards [Ioo_mem_nhdsLT D.below] with x hx
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
      (show 0 ≤ theta τ x from sq_nonneg _), abs_of_neg (sub_neg.mpr hx.2), neg_sub]
    exact (D.endpoint_bounds ⟨hx.1.le, hx.2⟩).2
  exact (isBigO_refl (fun x => x - κ₀) _).prod_left (ht.prod_left hP)

/-- Operator-based form of the expansion. The hypotheses are precisely local
smoothness of the inverse and the two operator derivatives, strict positivity
of the inverse on the critical vector, the normalized profile estimate of
2.6(iv), and the normalization and derivative identities of 2.5(iii) and 2.7(ii).
This route does not require perturbation theory at the spectral threshold. -/
theorem expansion_from_profile {R A B : ℝ → E →L[ℝ] E} {v : E} {ξ η : ℝ → E}
    (hR : DifferentiableAt ℝ R κ₀) (hA : DifferentiableAt ℝ A κ₀)
    (hB : DifferentiableAt ℝ B κ₀) (hv : 0 < inner ℝ v (R κ₀ v))
    (hP : (fun x => ‖ξ x‖⁻¹ • ξ x - v) =O[𝓝[<] κ₀] (fun x => x - κ₀))
    (hid : ∀ᶠ x in 𝓝[<] κ₀, R x (ξ x) = η x ∧ inner ℝ (ξ x) (η x) = 1 ∧
      deriv (theta τ) x = theta τ x * inner ℝ (η x) (A x (η x)) -
        inner ℝ (ξ x) (B x (ξ x))) :
    ∃ d ∈ Icc c C, Tendsto (fun x => -deriv (theta τ) x) (𝓝[<] κ₀) (𝓝 d) ∧
    (fun μ => D.frequency μ - (κ₀ - μ ^ 2 / d)) =O[𝓝[>] (0 : ℝ)] (fun μ => μ ^ 4) := by
  let p := (κ₀, (0 : ℝ), v)
  let U := fun x => (x, theta τ x, ‖ξ x‖⁻¹ • ξ x)
  have hU : (fun x => U x - p) =O[𝓝[<] κ₀] (fun x => x - κ₀) :=
    D.profile_control (P := fun x => ‖ξ x‖⁻¹ • ξ x) hP
  have ht : Tendsto (fun x => x - κ₀) (𝓝[<] κ₀) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => x) (𝓝[<] κ₀) (𝓝 κ₀)).sub_const κ₀)
  have hUt : Tendsto U (𝓝[<] κ₀) (𝓝 p) := by
    simpa using (hU.trans_tendsto ht).add_const p
  have hq := ((quotient_diff hR hA hB hv.ne').isBigO_sub.comp_tendsto hUt).trans hU
  refine ⟨-quotient R A B p, D.expansion_of_slope (hq.congr' ?_ .rfl)⟩
  filter_upwards [hid] with x hx
  obtain ⟨hr, hn, hd⟩ := hx
  have hξ : ‖ξ x‖ ≠ 0 := by
    intro h
    simp [norm_eq_zero.mp h] at hn
  exact congrArg (fun t => t - quotient R A B p)
    ((quotient_eq R A B x (theta τ x) (ξ x) (η x) hr hn hξ).trans hd.symm)

omit D in
/-- Lemma 2.7(ii), in either of the two parameters. Differentiate the two
equations in 2.5(iii) before testing against the eigenvectors. The only
normalization used is their pairing at the given point. -/
theorem rate_derivative {K B : ℝ → E →L[ℝ] E} {ξ η : ℝ → E} {t : ℝ → ℝ} {x : ℝ}
    (hK : DifferentiableAt ℝ K x) (hB : DifferentiableAt ℝ B x)
    (hξ : DifferentiableAt ℝ ξ x) (hη : DifferentiableAt ℝ η x)
    (ht : DifferentiableAt ℝ t x)
    (sK : (K x).toLinearMap.IsSymmetric) (sB : (B x).toLinearMap.IsSymmetric)
    (h1 : ∀ᶠ y in 𝓝 x, K y (η y) = ξ y)
    (h2 : ∀ᶠ y in 𝓝 x, B y (ξ y) = -(t y • η y))
    (hn : inner ℝ (ξ x) (η x) = 1) :
    deriv t x = t x * inner ℝ (η x) (deriv K x (η x)) -
      inner ℝ (ξ x) (deriv B x (ξ x)) := by
  have k0 := h1.self_of_nhds
  have b0 := h2.self_of_nhds
  have k := (hK.hasDerivAt.clm_apply hη.hasDerivAt).unique
    (hξ.hasDerivAt.congr_of_eventuallyEq h1)
  have b := (hB.hasDerivAt.clm_apply hξ.hasDerivAt).unique
    ((ht.hasDerivAt.smul hη.hasDerivAt).neg.congr_of_eventuallyEq h2)
  have k' := congrArg (inner ℝ (η x)) k
  have b' := congrArg (inner ℝ (ξ x)) b
  rw [inner_add_right, ← sK.apply_clm, k0] at k'
  rw [inner_add_right, ← sB.apply_clm, b0] at b'
  simp only [inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right,
    inner_add_right, hn, conj_trivial, mul_one] at b'
  linarith [congrArg (fun u : ℝ => t x * u) k']

omit D in
/-- In the critical interval the contribution from the derivative of K
is controlled by the distance to the endpoint. This is the final estimate
of 2.7(iii) once the positive quadratic form has been estimated. -/
theorem slope_bounds {K' B' : E →L[ℝ] E} {ξ η : E} {t d m M δ : ℝ}
    (hid : d = t * inner ℝ η (K' η) - inner ℝ ξ (B' ξ))
    (ht : 0 ≤ t) (hK : ‖K'‖ ≤ M) (hη : t * ‖η‖ ^ 2 ≤ δ)
    (hcrit : M * δ ≤ m / 2)
    (hB : m ≤ inner ℝ ξ (B' ξ) ∧ inner ℝ ξ (B' ξ) ≤ M) :
    -(M + m / 2) ≤ d ∧ d ≤ -(m / 2) := by
  have hM := (norm_nonneg K').trans hK
  have hsmall : |t * inner ℝ η (K' η)| ≤ m / 2 := by
    rw [abs_mul, abs_of_nonneg ht]
    calc
      _ ≤ t * (‖η‖ * ‖K' η‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) ht
      _ ≤ t * (‖η‖ * (M * ‖η‖)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((K'.le_opNorm η).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg η)))
          (norm_nonneg η)) ht
      _ = M * (t * ‖η‖ ^ 2) := by ring
      _ ≤ M * δ := mul_le_mul_of_nonneg_left hη hM
      _ ≤ _ := hcrit
  constructor <;> linarith [(abs_le.mp hsmall).1, (abs_le.mp hsmall).2, hB.1, hB.2]

variable [CompleteSpace E]

omit D in
/-- The lower form estimate in 2.3 implies the invertibility required here,
even when the operator is not compact. -/
theorem unit_of_coercive {K : E →L[ℝ] E} {b : ℝ} (hb : 0 < b)
    (hK : ∀ u, b * ‖u‖ ^ 2 ≤ inner ℝ (K u) u) : IsUnit K := by
  let F : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp K
  have hF : IsCoercive F := by
    refine ⟨b, hb, fun u => ?_⟩
    change b * ‖u‖ * ‖u‖ ≤ inner ℝ (K u) u
    simpa only [sq, mul_assoc] using hK u
  have heq : (K : E → E) = hF.continuousLinearEquivOfBilin := by
    funext u
    exact hF.unique_continuousLinearEquivOfBilin (fun _ => rfl)
  rw [ContinuousLinearMap.isUnit_iff_bijective, heq]
  exact hF.continuousLinearEquivOfBilin.bijective

/-- A route to the expansion from the local equations alone. Here B denotes
the operator D of §2, and K is coercive at κ₀. No smooth extension of the
eigenvalue, inverse, eigenvectors, or normalization is assumed. The smoothness
of the operators K and B at the positive threshold is the kernel regularity
input from §2. -/
theorem expansion_from_equations {K B : ℝ → E →L[ℝ] E} {v : E} {ξ η : ℝ → E}
    {b : ℝ} (hb : 0 < b) (hco : ∀ u, b * ‖u‖ ^ 2 ≤ inner ℝ (K κ₀ u) u)
    (hK : ContDiffAt ℝ 2 K κ₀) (hB : ContDiffAt ℝ 2 B κ₀)
    (hv : v ≠ 0)
    (hP : (fun x => ‖ξ x‖⁻¹ • ξ x - v) =O[𝓝[<] κ₀] (fun x => x - κ₀))
    (heig : ∀ x ∈ Ioo κ₂ κ₀,
      DifferentiableAt ℝ ξ x ∧ DifferentiableAt ℝ η x ∧
      (K x).toLinearMap.IsSymmetric ∧ (B x).toLinearMap.IsSymmetric ∧
      K x (η x) = ξ x ∧ B x (ξ x) = -(theta τ x • η x) ∧
      inner ℝ (ξ x) (η x) = 1) :
    ∃ d ∈ Icc c C, Tendsto (fun x => -deriv (theta τ) x) (𝓝[<] κ₀) (𝓝 d) ∧
    (fun μ => D.frequency μ - (κ₀ - μ ^ 2 / d)) =O[𝓝[>] (0 : ℝ)] (fun μ => μ ^ 4) := by
  let R := fun x => Ring.inverse (K x)
  have hu := unit_of_coercive hb hco
  have hR : DifferentiableAt ℝ R κ₀ :=
    (hK.differentiableAt (by norm_num)).inverse hu
  have hKR : K κ₀ (R κ₀ v) = v := by
    change (K κ₀ * Ring.inverse (K κ₀)) v = v
    rw [Ring.mul_inverse_cancel _ hu]
    rfl
  have hvR : 0 < inner ℝ v (R κ₀ v) := by
    have hne : R κ₀ v ≠ 0 := fun h => hv (by simpa [h] using hKR.symm)
    have hv' := norm_pos_iff.mpr hne
    have h := hco (R κ₀ v)
    rw [hKR] at h
    exact (mul_pos hb (pow_pos hv' 2)).trans_le h
  have hA : ContDiffAt ℝ 1 (deriv K) κ₀ := hK.derivWithin (by norm_num)
  have hB' : ContDiffAt ℝ 1 (deriv B) κ₀ := hB.derivWithin (by norm_num)
  refine D.expansion_from_profile hR (hA.differentiableAt one_ne_zero)
    (hB'.differentiableAt one_ne_zero) hvR hP (η := η) ?_
  have hunit : ∀ᶠ x in 𝓝 κ₀, IsUnit (K x) :=
    hK.continuousAt.eventually (Units.isOpen.eventually_mem hu)
  filter_upwards [Ioo_mem_nhdsLT D.below, hunit.filter_mono nhdsWithin_le_nhds,
    (hK.eventually (by simp)).filter_mono nhdsWithin_le_nhds,
    (hB.eventually (by simp)).filter_mono nhdsWithin_le_nhds] with x hx hux hk hd
  obtain ⟨hξ, hη, sk, sb, h1, _, hn⟩ := heig x hx
  have ht := (D.smooth x ⟨D.near_pos.trans hx.1, hx.2⟩).differentiableAt
    (isOpen_Ioo.mem_nhds ⟨D.near_pos.trans hx.1, hx.2⟩)
  refine ⟨?_, hn, rate_derivative (hk.differentiableAt (by norm_num))
    (hd.differentiableAt (by norm_num)) hξ hη ht sk sb ?_ ?_ hn⟩
  · rw [← h1]
    change (Ring.inverse (K x) * K x) (η x) = η x
    rw [Ring.inverse_mul_cancel _ hux]
    rfl
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (heig y hy).2.2.2.2.1
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (heig y hy).2.2.2.2.2.1

omit [CompleteSpace E] D in
/-- Coercivity controls the inverse on the range. -/
private theorem vector_lower_bound {u w : E} {b : ℝ} (hb : 0 < b)
    (hu : b * ‖u‖ ^ 2 ≤ inner ℝ w u) : ‖u‖ ≤ ‖w‖ / b := by
  by_cases h : u = 0
  · simpa [h] using div_nonneg (norm_nonneg w) hb.le
  rw [le_div_iff₀ hb]
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr h)).mp
  linarith [hu.trans (real_inner_le_norm w u)]

omit [CompleteSpace E] D in
/-- The Hilbert space step of 2.6(iv). Orthogonally project a unit vector onto
the kernel line. The sign choice rules out the antipodal limit. -/
theorem profile_error {B : E →L[ℝ] E} {P v : E} {g : ℝ}
    (hg : 0 < g) (hv : ‖v‖ = 1) (hp : ‖P‖ = 1) (hh : 0 ≤ inner ℝ v P)
    (hn : B v = 0)
    (hgap : ∀ u, inner ℝ v u = 0 → g * ‖u‖ ^ 2 ≤ inner ℝ (B u) u) :
    ‖P - v‖ ≤ 2 * (‖B P‖ / g) := by
  let a := inner ℝ v P
  let q := P - a • v
  have ho : inner ℝ v q = 0 := by
    simp [q, inner_sub_right, inner_smul_right, hv, a]
  have hq := vector_lower_bound hg (hgap q ho)
  rw [show B q = B P by simp [q, hn]] at hq
  have hα : ‖a • v‖ = a := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg hh]
  have ha : |a - 1| ≤ ‖q‖ := by
    simpa only [hα, hp] using abs_norm_sub_norm_le (a • v) P |>.trans_eq (norm_sub_rev _ _)
  calc
    ‖P - v‖ = ‖q + (a - 1) • v‖ := by rw [sub_smul, one_smul, show q = P - a • v from rfl,
      sub_add_sub_cancel]
    _ ≤ ‖q‖ + ‖(a - 1) • v‖ := norm_add_le ..
    _ ≤ _ := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]; linarith

omit [CompleteSpace E] in
/-- The profile error is first order in the distance to the critical frequency
by the critical spectral gap, differentiability of B, and coercivity of K. -/
theorem profile_asymptotic {K B : ℝ → E →L[ℝ] E} {v : E} {ξ η : ℝ → E}
    {b g : ℝ} (hb : 0 < b) (hg : 0 < g)
    (hB : DifferentiableAt ℝ B κ₀) (hv : ‖v‖ = 1) (hn : B κ₀ v = 0)
    (hgap : ∀ u, inner ℝ v u = 0 → g * ‖u‖ ^ 2 ≤ inner ℝ (B κ₀ u) u)
    (heig : ∀ x ∈ Ioo κ₂ κ₀,
      (∀ u, b * ‖u‖ ^ 2 ≤ inner ℝ (K x u) u) ∧
      K x (η x) = ξ x ∧ B x (ξ x) = -(theta τ x • η x) ∧
      0 < inner ℝ v (ξ x)) :
    (fun x => ‖ξ x‖⁻¹ • ξ x - v) =O[𝓝[<] κ₀] (fun x => x - κ₀) := by
  obtain ⟨L, _, hL⟩ := Asymptotics.isBigO_iff'.mp hB.isBigO_sub
  apply IsBigO.of_bound (2 * ((L + C / b) / g))
  filter_upwards [Ioo_mem_nhdsLT D.below, hL.filter_mono nhdsWithin_le_nhds] with x hx hLx
  obtain ⟨hco, hk, he, hvx⟩ := heig x hx
  have hξ : ξ x ≠ 0 := by intro h; simp [h] at hvx
  have hp := norm_pos_iff.mpr hξ
  let P := ‖ξ x‖⁻¹ • ξ x
  have hP : ‖P‖ = 1 := by simp [P, norm_smul, hp.ne']
  have hvP : 0 ≤ inner ℝ v P := by
    rw [show P = ‖ξ x‖⁻¹ • ξ x from rfl, inner_smul_right]
    exact (mul_pos (inv_pos.mpr hp) hvx).le
  have hη := vector_lower_bound hb (hco (η x))
  rw [hk] at hη
  have hθ : 0 ≤ theta τ x := sq_nonneg _
  have hB₁ : ‖B x P‖ ≤ C / b * ‖x - κ₀‖ := by
    rw [show P = ‖ξ x‖⁻¹ • ξ x from rfl, map_smul, he, norm_smul, norm_neg, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_pos.mpr hp).le,
      abs_of_nonneg hθ, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hx.2), neg_sub]
    calc
      _ ≤ ‖ξ x‖⁻¹ * (theta τ x * (‖ξ x‖ / b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη hθ) (by positivity)
      _ = theta τ x / b := by field_simp
      _ ≤ C * (κ₀ - x) / b :=
        div_le_div_of_nonneg_right (D.endpoint_bounds ⟨hx.1.le, hx.2⟩).2 hb.le
      _ = _ := by ring
  have hB₀ : ‖B κ₀ P‖ ≤ (L + C / b) * ‖x - κ₀‖ := by
    have hs := (B x - B κ₀).le_opNorm P
    change ‖B x P - B κ₀ P‖ ≤ ‖B x - B κ₀‖ * ‖P‖ at hs
    rw [hP, mul_one, norm_sub_rev] at hs
    rw [add_mul]
    exact (norm_le_norm_sub_add (B κ₀ P) (B x P)).trans (add_le_add (hs.trans hLx) hB₁)
  refine (profile_error hg hv hP hvP hn hgap).trans ?_
  calc
    _ ≤ 2 * ((L + C / b) * ‖x - κ₀‖ / g) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hB₀ hg.le) (by norm_num)
    _ = _ := by ring

/-- Full operator route to the expansion in 2.11. The gap on the orthogonal
complement of the critical null vector comes from 2.4(iii). The inputs away
from the critical frequency concern only the unstable side. In particular
the normalized eigenvector estimate and all endpoint limits are conclusions
of the argument. -/
theorem expansion_of_gap {K B : ℝ → E →L[ℝ] E} {v : E} {ξ η : ℝ → E}
    {b g : ℝ} (hb : 0 < b) (hg : 0 < g)
    (hco : ∀ x ∈ Ioc κ₂ κ₀, ∀ u, b * ‖u‖ ^ 2 ≤ inner ℝ (K x u) u)
    (hK : ContDiffAt ℝ 2 K κ₀) (hB : ContDiffAt ℝ 2 B κ₀)
    (hv : ‖v‖ = 1) (hn : B κ₀ v = 0)
    (hgap : ∀ u, inner ℝ v u = 0 → g * ‖u‖ ^ 2 ≤ inner ℝ (B κ₀ u) u)
    (heig : ∀ x ∈ Ioo κ₂ κ₀,
      DifferentiableAt ℝ ξ x ∧ DifferentiableAt ℝ η x ∧
      (K x).toLinearMap.IsSymmetric ∧ (B x).toLinearMap.IsSymmetric ∧
      K x (η x) = ξ x ∧ B x (ξ x) = -(theta τ x • η x) ∧
      inner ℝ (ξ x) (η x) = 1 ∧ 0 < inner ℝ v (ξ x)) :
    ∃ d ∈ Icc c C, Tendsto (fun x => -deriv (theta τ) x) (𝓝[<] κ₀) (𝓝 d) ∧
    (fun μ => D.frequency μ - (κ₀ - μ ^ 2 / d)) =O[𝓝[>] (0 : ℝ)] (fun μ => μ ^ 4) := by
  have hv' : v ≠ 0 := by intro h; simp [h] at hv
  refine D.expansion_from_equations (ξ := ξ) (η := η) hb (hco κ₀ ⟨D.below, le_rfl⟩)
    hK hB hv' (D.profile_asymptotic (K := K) (η := η) hb hg
      (hB.differentiableAt (by norm_num)) hv hn hgap ?_) ?_
  · intro x hx
    obtain ⟨_, _, _, _, hk, hBξ, _, hp⟩ := heig x hx
    exact ⟨hco x (Ioo_subset_Ioc_self hx), hk, hBξ, hp⟩
  · intro x hx
    obtain ⟨hξ, hη, sk, sb, hk, hBξ, hξη, _⟩ := heig x hx
    exact ⟨hξ, hη, sk, sb, hk, hBξ, hξη⟩

end Operators
end RateData
end Gsqg.SpectralBounds
