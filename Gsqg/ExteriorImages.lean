module

public import Gsqg.ExteriorGaussian
public import Gsqg.ExteriorLattice
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

/-!
# Vertical translates of the nonzero horizontal Fourier coefficients

Proposition 5.13, Step 3. The Gaussian source density from Lemma 5.4(c)
is translated by every vertical period P n. The physical grid condition
|κ| P ≥ 2π supplies the summable majorant. The argument uses only
|κ| P ≥ 1 and P ≥ 16. This module does not assign the horizontal zero
coefficient by taking a limit of the nonzero ones.
-/

noncomputable section
open Filter Set Real MeasureTheory Metric
open scoped Topology
namespace Gsqg.ExteriorImages

open ExteriorGaussian

variable {P d α ξ t : ℝ} {z : ℂ} {p : Point} {n : ℤ}

/-- Vertical Gaussian translates have positive real quadratic part
throughout the same complex neighbourhood as the central term. -/
theorem translated_square (hd : 16 ≤ |d|) (hz : z ∈ region) (hp : p ∈ slab) :
    (d/2)^2 ≤ ((z + d - (p.2:ℂ))^2).re := by
  let v := z - (p.2:ℂ)
  have hr : |v.re| ≤ 2 := (Complex.abs_re_le_norm _).trans (separated hz hp).2
  have hi : |v.im| ≤ 2 := (Complex.abs_im_le_norm _).trans (separated hz hp).2
  have h : |d|-2 ≤ |v.re+d| := by
    linarith [abs_sub_abs_le_abs_sub d (-v.re),show |d- -v.re| = |v.re+d| by
      rw [sub_neg_eq_add,add_comm],abs_neg v.re]
  have hr' := pow_le_pow_left₀ (by linarith : 0 ≤ |d|-2) h 2
  have hi' := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hi' hr'
  rw [show z + d - (p.2:ℂ) = v + d by unfold v; abel]
  simp only [pow_two,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,add_zero]
  nlinarith only [hr',hi',sq_abs d,
    mul_nonneg (by linarith : 0 ≤ |d|-16) (abs_nonneg d),hd]

theorem translated_phase (hd : 16 ≤ |d|) (hz : z ∈ region) (hp : p ∈ slab) (ht : 0 < t)
    (ξ : ℝ) :
    (phase ξ (z+d) (t,p)).re ≤ -(ξ^2/8/t) + -(|ξ| * |d|)/4 + -(t/20) := by
  simp only [phase,Complex.sub_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,zero_mul,mul_zero,Complex.ofReal_im,sub_zero]
  have h₁ := mul_le_mul_of_nonneg_left (translated_square hd hz hp) ht.le
  have h₂ : |ξ| * |d| / 4 ≤ ξ^2/8/t + t*d^2/8 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ ht]
    have hs := sq_nonneg (|ξ|-t*|d|)
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at hs
    linarith only [hs]
  have hd' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) hd 2
  rw [sq_abs] at hd'
  have h₃ := mul_le_mul_of_nonneg_left hd' ht.le
  rw [show ξ^2/(4*t) = 2*(ξ^2/8/t) by field_simp; ring]
  linarith

def shift (P : ℝ) (n : ℤ) : ℝ := P * n
def decay (n : ℤ) := exp (-|(n:ℝ)|/8)

theorem decay_pos (n : ℤ) : 0 < decay n := exp_pos _

theorem summable_decay : Summable decay := by
  have h : Summable fun n : ℕ => exp (-(n:ℝ)/8) := by
    apply (summable_geometric_of_lt_one (exp_pos (-(1:ℝ)/8)).le
      (exp_lt_one_iff.mpr (by norm_num))).congr
    intro m
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  exact Summable.of_nat_of_neg
    (by simpa [decay,abs_of_nonneg] using h)
    (by simpa [decay,abs_of_nonneg] using h)

theorem shift_lower (hP : 16 ≤ P) (hn : n ≠ 0) : 16 ≤ |shift P n| := by
  have hp : 0 < P := by linarith
  rw [shift, abs_mul,abs_of_pos hp]
  exact hP.trans (le_mul_of_one_le_right hp.le (by exact_mod_cast Int.one_le_abs hn))

/-- The same uniform estimate covers n = 0 with decay factor one. -/
theorem phase_bound_all (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P) (hz : z ∈ region)
    (hp : p ∈ slab) (ht : 0 < t) (n : ℤ) :
    (phase ξ (z + (shift P n:ℝ)) (t,p)).re ≤
      -(ξ^2/8/t) + -|ξ|/8 + -(t/20) + -|(n:ℝ)|/8 := by
  by_cases hn : n = 0
  · simpa [hn,shift] using phase_bound ξ hz hp ht
  have h₀ := shift_lower hP hn
  have h := translated_phase h₀ hz hp ht ξ
  have hp' : 0 < P := by linarith
  have h₁ : |(n:ℝ)| ≤ |ξ| * |shift P n| := by
    rw [shift,abs_mul,abs_of_pos hp',← mul_assoc]
    exact le_mul_of_one_le_left (abs_nonneg _) hk
  have h₂ := le_mul_of_one_le_right (abs_nonneg ξ) (by linarith : 1 ≤ |shift P n|)
  linarith

def row (α ξ P : ℝ) (θ : Source) (n : ℤ) (z : ℂ) :=
  density α ξ θ (z + (shift P n:ℝ))

def series (α ξ P : ℝ) (θ : Source) (z : ℂ) := ∑' n : ℤ, row α ξ P θ n z

theorem kernel_bound_all (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P) (hz : z ∈ region) (hp : p ∈ slab)
    (ht : 0 < t) (α : ℝ) (n : ℤ) :
    ‖kernel α ξ (z+(shift P n:ℝ)) (t,p)‖ ≤
      major α (ξ^2/8) t * exp (-|ξ|/8) * exp (-(t/20)) * decay n := by
  rw [kernel,norm_smul,Complex.norm_exp,Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  have h := Real.exp_le_exp.mpr (phase_bound_all hP hk hz hp ht n)
  rw [Real.exp_add,Real.exp_add,Real.exp_add] at h
  exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht.le ((α-3)/2))).trans_eq
    (by unfold major decay; ring)

theorem xi_ne (hk : 1 ≤ |ξ| * P) : ξ ≠ 0 := by
  rintro rfl
  norm_num at hk

theorem sample_bound_all (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P) (hz : z ∈ region)
    (α : ℝ) (θ : Source) (n : ℤ) :
    ∀ᵐ w ∂measure, ‖sample α ξ θ (z + (shift P n:ℝ)) w‖ ≤ weight α ξ θ w * decay n := by
  filter_upwards [ae_pos,ae_slab] with w ht hp
  have h := kernel_bound_all hP hk hz hp ht α n
  have h1 : exp (-(w.1/20)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hd := decay_pos n
  rw [sample,norm_smul]
  calc
    _ ≤ ‖θ w.2‖ * (major α (ξ^2/8) w.1 * exp (-|ξ|/8) * 1 * decay n) := by
      refine mul_le_mul_of_nonneg_left (h.trans ?_) (norm_nonneg _)
      unfold major
      gcongr
    _ = _ := by unfold weight; ring

theorem sample_integrable_all (ha : α < 1) (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P)
    (hz : z ∈ region) (θ : Source) (n : ℤ) :
    Integrable (sample α ξ θ (z + (shift P n:ℝ))) measure :=
  ((weight_integrable ha (xi_ne hk) θ).mul_const _).mono'
    (sample_measurable _ _ _ _).aestronglyMeasurable (sample_bound_all hP hk hz α θ n)

theorem row_bound (ha : α < 1) (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P)
    (θ : Source) (n : ℤ) (z : ℂ) (hz : z ∈ region) :
    ‖row α ξ P θ n z‖ ≤ envelope α ξ * ‖θ‖ * decay n := by
  refine (norm_integral_le_of_norm_le ((weight_integrable ha (xi_ne hk) θ).mul_const _)
    (sample_bound_all hP hk hz α θ n)).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (weight_mass ha (xi_ne hk) θ) (decay_pos n).le

theorem vertical_bound_all (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P)
    (α : ℝ) (θ : Source) (n : ℤ) :
    ∀ᵐ w ∂measure, ∀ z ∈ region, ‖vertical α ξ θ (z + (shift P n:ℝ)) w‖ ≤
      (40 * (2+|shift P n|) * decay n) * weight α ξ θ w := by
  filter_upwards [ae_pos,ae_slab] with w ht hp
  intro z hz
  have h := kernel_bound_all hP hk hz hp ht α n
  have hmajor : 0 ≤ major α (ξ^2/8) w.1 * exp (-|ξ|/8) := by unfold major; positivity
  have hd := decay_pos n
  have h2 : ‖z + (shift P n:ℝ) - (w.2.2:ℂ)‖ ≤ 2 + |shift P n| := by
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add (separated hz hp).2 (by simp))
  have he : exp (-(w.1/20)) * w.1 ≤ 20 := by
    rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
    linarith [Real.add_one_le_exp (w.1/20)]
  rw [vertical,norm_mul,sample,norm_smul,norm_mul,norm_mul,norm_neg,Complex.norm_two,
    Complex.norm_real,Real.norm_of_nonneg ht.le]
  calc
    _ ≤ ‖θ w.2‖ * (major α (ξ^2/8) w.1 * exp (-|ξ|/8) * exp (-(w.1/20)) * decay n) *
        (2*w.1*(2+|shift P n|)) := by gcongr
    _ = (2 * (2+|shift P n|) * decay n * (major α (ξ^2/8) w.1 * exp (-|ξ|/8)) *
          ‖θ w.2‖) * (exp (-(w.1/20)) * w.1) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by unfold weight; ring)


theorem row_holomorphic (ha : α < 1) (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P)
    (θ : Source) (n : ℤ) : DifferentiableOn ℂ (row α ξ P θ n) region := by
  intro z hz
  have hm : Measurable (vertical α ξ θ (z+(shift P n:ℝ))) := by
    have h := sample_measurable α ξ θ (z+(shift P n:ℝ))
    unfold vertical
    fun_prop
  have hd (w : ℝ × Point) (y : ℂ) :
      HasDerivAt (fun x => sample α ξ θ (x+(shift P n:ℝ)) w)
        (vertical α ξ θ (y+(shift P n:ℝ)) w) y := by
    simpa [Function.comp_def] using (sample_deriv α ξ θ (y+(shift P n:ℝ)) w).comp y
      ((hasDerivAt_id' y).add_const (shift P n:ℂ))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y => sample α ξ θ (y+(shift P n:ℝ)))
    (F' := fun y => vertical α ξ θ (y+(shift P n:ℝ)))
    (open_region.mem_nhds hz)
    (Eventually.of_forall fun _ => (sample_measurable _ _ _ _).aestronglyMeasurable)
    (sample_integrable_all ha hP hk hz θ n) hm.aestronglyMeasurable
    (vertical_bound_all hP hk α θ n) ((weight_integrable ha (xi_ne hk) θ).const_mul _)
    (ae_of_all _ fun w y _ => hd w y)).2
  exact h.differentiableAt.differentiableWithinAt

theorem series_holomorphic (ha : α < 1) (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P)
    (θ : Source) : DifferentiableOn ℂ (series α ξ P θ) region :=
  Complex.differentiableOn_tsum_of_summable_norm
    (summable_decay.mul_left (envelope α ξ * ‖θ‖))
    (row_holomorphic ha hP hk θ) open_region (row_bound ha hP hk θ)

theorem series_bound (ha : α < 1) (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P)
    (θ : Source) (hz : z ∈ region) : ‖series α ξ P θ z‖ ≤
      (envelope α ξ * ‖θ‖) * ∑' n, decay n :=
  tsum_of_norm_bounded (summable_decay.hasSum.mul_left _) (fun n => row_bound ha hP hk θ n z hz)

theorem series_sub (ha : α < 1) (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P)
    (θ ψ : Source) (hz : z ∈ region) :
    series α ξ P θ z - series α ξ P ψ z = series α ξ P (θ-ψ) z := by
  have hs (q : Source) : Summable (fun n => row α ξ P q n z) :=
    (summable_decay.mul_left (envelope α ξ * ‖q‖)).of_norm_bounded
      (fun n => row_bound ha hP hk q n z hz)
  unfold series
  rw [← (hs θ).tsum_sub (hs ψ)]
  apply tsum_congr
  intro n
  unfold row density
  rw [← integral_sub (sample_integrable_all ha hP hk hz θ n)
    (sample_integrable_all ha hP hk hz ψ n)]
  apply integral_congr_ae
  have he : ∀ᵐ w ∂measure, (θ-ψ) w.2 = θ w.2 - ψ w.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (Lp.coeFn_sub θ ψ))
  filter_upwards [he] with w hw
  simp only [sample,hw,sub_smul]

variable {δ : ℝ}

/-- The plane density is normalized for dκ. Fourier series on a
period of length P replace this by the spacing 2π/P. -/
def coefficient (α δ P ξ : ℝ) (θ : Source) (z : ℂ) : ℂ :=
  ((δ^(-α) * (2*π/P) * normalization α : ℝ) : ℂ) * series α ξ P θ z

def constant (α : ℝ) (i : ℕ) :=
  i.factorial * (20:ℝ)^i * (2*π) * |normalization α| * cost α * ∑' n, decay n

theorem constant_nonneg (ha : α < 1) (i : ℕ) : 0 ≤ constant α i := by
  have ht : 0 ≤ ∑' n, decay n := tsum_nonneg fun n => (decay_pos n).le
  have hp : 0 < (1-α)/2 := by linarith
  unfold constant cost
  positivity

theorem holomorphic (ha : α < 1) (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P)
    (δ : ℝ) (θ : Source) : DifferentiableOn ℂ (coefficient α δ P ξ θ) region :=
  (series_holomorphic ha hP hk θ).const_mul _

theorem coefficient_bound (ha : α < 1) (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P)
    (hδ : 0 < δ) (θ : Source) (hz : z ∈ region) :
    ‖coefficient α δ P ξ θ z‖ ≤ δ^(-α) * (2*π/P) * |normalization α| *
      ((envelope α ξ * ‖θ‖) * ∑' n, decay n) := by
  have hp : 0 < P := by linarith
  rw [coefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by positivity : 0 < δ^(-α) * (2*π/P))]
  exact mul_le_mul_of_nonneg_left (series_bound ha hP hk θ hz) (by positivity)

theorem derivative_bound (ha : α < 1) (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P)
    (hδ : 0 < δ) (θ : Source) (hz : z ∈ centres) (i : ℕ) :
    ‖iteratedDeriv i (coefficient α δ P ξ θ) z‖ ≤
      constant α i * δ^(-α) * (‖θ‖/P) * |ξ|^(α-1) * exp (-|ξ|/8) := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i
    (by norm_num : (0:ℝ) < 1/20)
    ((holomorphic ha hP hk δ θ).diffContOnCl_ball (closedBall_region hz))
    (fun _ hw => coefficient_bound ha hP hk hδ θ (closedBall_region hz (sphere_subset_closedBall hw)))
  refine h.trans_eq ?_
  rw [div_pow,one_pow,div_div_eq_mul_div,div_one]
  unfold constant envelope
  ring

/-- The very same majorant applies to data differences. -/
theorem difference_bound (ha : α < 1) (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P)
    (hδ : 0 < δ) (θ ψ : Source) (hz : z ∈ centres) (i : ℕ) :
    ‖iteratedDeriv i (coefficient α δ P ξ θ) z - iteratedDeriv i (coefficient α δ P ξ ψ) z‖ ≤
      constant α i * δ^(-α) * (‖θ-ψ‖/P) * |ξ|^(α-1) * exp (-|ξ|/8) := by
  have hr := open_region.mem_nhds (closedBall_region hz (mem_closedBall_self (by norm_num)))
  have h₁ := (holomorphic ha hP hk δ θ).analyticAt hr
  have h₂ := (holomorphic ha hP hk δ ψ).analyticAt hr
  have he : coefficient α δ P ξ θ - coefficient α δ P ξ ψ =ᶠ[𝓝 z]
      coefficient α δ P ξ (θ-ψ) := by
    filter_upwards [hr] with y hy
    rw [Pi.sub_apply,coefficient,coefficient,coefficient,← mul_sub,series_sub ha hP hk θ ψ hy]
  rw [← iteratedDeriv_sub h₁.contDiffAt h₂.contDiffAt,he.iteratedDeriv_eq]
  exact derivative_bound ha hP hk hδ _ hz i

theorem rough_bound {γ c₁ L : ℝ} (ha : α < 1) (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P)
    (hδ : 0 < δ) (hγ : γ ≤ 1/16) {θ : Source} (h : Rough P γ c₁ L θ)
    (hz : z ∈ centres) (i : ℕ) :
    ‖iteratedDeriv i (coefficient α δ P ξ θ) z‖ ≤
      constant α i * δ^(-α) * exp (-(c₁*L)) * |ξ|^(α-1) * exp (-|ξ|/8) := by
  have hp : 0 < P := by linarith
  have hm := (div_le_iff₀' hp).mpr (h.mass hγ hp.le)
  have hi := constant_nonneg ha i
  apply (derivative_bound ha hP hk hδ θ hz i).trans
  gcongr

section Grid
open FirstScale
variable {N : ℕ} {f L γ c₁ : ℝ}

/-- P = 2π/δ₁, with δ₁ = f/N. -/
def period (f : ℝ) (N : ℕ) := 2*π/(f/N)

theorem period_lower (hf : 0 < f) (hN : 8*f ≤ (N:ℝ)) : 16 ≤ period f N := by
  have hn : 0 < (N:ℝ) := by linarith
  rw [period,le_div_iff₀ (by positivity),← mul_div_assoc,div_le_iff₀ hn]
  linarith [mul_le_mul_of_nonneg_right Real.one_le_pi_div_two hn.le]

theorem spacing (hf : 0 < f) (hN : 0 < N) (hn : n ≠ 0) :
    1 ≤ |f * ((n:ℝ)/N)| * period f N := by
  rw [abs_mul,abs_of_pos hf,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ))]
  calc
    1 ≤ 2*π * |(n:ℝ)| := one_le_mul_of_one_le_of_one_le (by linarith [Real.one_le_pi_div_two])
      (by exact_mod_cast Int.one_le_abs hn)
    _ = _ := by unfold period; field_simp

theorem period_eventual (hα : 0 < α) (ha : α < 1) (hi : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : ℝ}, 0 < f → f ≤ hi →
      16 ≤ period f (waveCount α L) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (8*hi)] with L hL hL'
  intro f hf h
  exact period_lower hf ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8)).trans
    (hL'.trans (waveCount_bounds hα ha hL).2.1))

/-- Fourier coefficient on a nonzero mode, without requiring a value
of the undifferentiated horizontal average. -/
def mode (α f : ℝ) (N : ℕ) (θ : Source) (z : ℂ) (i : ℕ) (ξ : ℝ) :=
  iteratedDeriv i (coefficient α (f/N) (period f N) ξ θ) z

theorem grid_bound (ha : α < 1) (hf : 0 < f) (hN : 0 < N) (hp : 16 ≤ period f N)
    (hγ : γ ≤ 1/16) {θ : Source} (h : Rough (period f N) γ c₁ L θ)
    (hz : z ∈ centres) (hn : n ≠ 0) (i : ℕ) :
    let k := f * ((n:ℝ)/N)
    ‖mode α f N θ z i k‖ ≤ constant α i * (f/N)^(-α) * exp (-(c₁*L)) *
      |k|^(α-1) * exp (-|k|/8) :=
  rough_bound ha hp (spacing hf hN hn) (by positivity) hγ h hz i

theorem grid_difference (ha : α < 1) (hf : 0 < f) (hN : 0 < N) (hp : 16 ≤ period f N)
    (θ ψ : Source) (hz : z ∈ centres) (hn : n ≠ 0) (i : ℕ) :
    let k := f * ((n:ℝ)/N)
    ‖mode α f N θ z i k - mode α f N ψ z i k‖ ≤
      constant α i * (f/N)^(-α) * (‖θ-ψ‖/period f N) * |k|^(α-1) * exp (-|k|/8) :=
  difference_bound ha hp (spacing hf hN hn) (by positivity) θ ψ hz i

/-- Interface to the counting-measure estimate. The vertical derivative
at κ = 0 is a separate coefficient. No continuation in κ is assumed. -/
def derivativeMode (α f : ℝ) (N : ℕ) (θ : Source) (z : ℂ) (zero : ℂ) (ξ : ℝ) :=
  if ξ = 0 then zero else mode α f N θ z 1 ξ

theorem with_zero {J : Type*} {q : J → Source} {y : J → ℂ} {Z : J → ℂ} {K : ℝ}
    (ha : α < 1) (hf : 0 < f) (hN : 0 < N) (hp : 16 ≤ period f N)
    (hγ : γ ≤ 1/16) (h : ∀ j, Rough (period f N) γ c₁ L (q j))
    (hy : ∀ j, y j ∈ centres) (h₀ : constant α 0 ≤ K) (h₁ : constant α 1 ≤ K)
    (hZ : ∀ j, ‖Z j‖ ≤ K * (f/N)^(-α) * exp (-(c₁*L))) :
    ExteriorLattice.Bounds α f (K * (f/N)^(-α) * exp (-(c₁*L))) N
      (fun j => mode α f N (q j) (y j) 0)
      (fun j => derivativeMode α f N (q j) (y j) (Z j)) where
  nonneg := by have := (constant_nonneg ha 0).trans h₀; positivity
  zero j := by simpa [derivativeMode] using hZ j
  modes n hn j := by
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    dsimp only
    rw [derivativeMode,ite_eq_right (by positivity : f * ((n:ℝ)/N) ≠ 0)]
    constructor
    · apply (grid_bound ha hf hN hp hγ (h j) (hy j) hn 0).trans
      gcongr
    · apply (grid_bound ha hf hN hp hγ (h j) (hy j) hn 1).trans
      gcongr

end Grid
end Gsqg.ExteriorImages
