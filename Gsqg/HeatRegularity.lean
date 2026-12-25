module

public import Gsqg.HeatGradient
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

/-!
# Derivative bounds for the short-time kernel

Lemma 6.2(a). The incomplete gamma integral at a quadratic argument satisfies
a simple recurrence. Only two terms of the Leibniz sum survive when a linear
factor is differentiated. The estimates below are for the full multilinear
derivative in the product norm.
-/

noncomputable section

open Set Real Filter Metric
open scoped Real Topology ContDiff
namespace Gsqg.HeatRegularity
open HeatKernel HeatBound HeatVelocity HeatSize HeatGradient

variable {p q α : ℝ} {v z : Point}
public abbrev punctured := ({0}ᶜ : Set Point)

private theorem punctured_open : IsOpen punctured := isClosed_singleton.isOpen_compl

def linearGradient : Point →L[ℝ] (Point →L[ℝ] ℝ) where
  toFun y := -((1/2:ℝ) • dot y)
  map_add' x y := by
    apply ContinuousLinearMap.ext
    intro w
    simp [dot_apply]
    ring
  map_smul' c x := by
    apply ContinuousLinearMap.ext
    intro w
    simp [dot_apply]
    ring
  cont := by unfold dot; fun_prop

theorem linearGradient_bound (z : Point) : ‖linearGradient z‖ ≤ Kernel.radius z := by
  change ‖-((1/2:ℝ) • dot z)‖ ≤ _
  rw [norm_neg]
  exact quadratic_norm _

theorem linearGradient_norm : ‖linearGradient‖ ≤ 2 :=
  linearGradient.opNorm_le_bound (by norm_num) fun z ↦
    (linearGradient_bound z).trans (Kernel.radius_le _)

def radial (p : ℝ) := profile p ∘ quadratic

theorem radial_derivative (hp : 0 < p) (hz : z ≠ 0) :
    HasFDerivAt (radial p) (radial (p+1) z • linearGradient z) z := by
  have h := (profile_derivative hp (quadratic_pos hz)).comp_hasFDerivAt z
    (quadratic_derivative z)
  change HasFDerivAt (profile p ∘ quadratic)
    (profile (p+1) (quadratic z) • -((1/2:ℝ) • dot z)) z
  rwa [smul_neg, ← neg_smul]

theorem radial_smooth (hp : 0 < p) : ContDiffOn ℝ ∞ (radial p) punctured := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing p with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun y hy ↦ (radial_derivative hp hy).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen punctured_open]
    refine ⟨fun y hy ↦ (radial_derivative hp hy).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact ((ih (p := p+1) (by positivity)).smul linearGradient.contDiff.contDiffOn).congr
      (fun y hy ↦ (radial_derivative hp hy).fderiv)

section Linear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem linear_high (L : Point →L[ℝ] E) {n : ℕ} (hn : 2 ≤ n) (z : Point) :
    ‖iteratedFDeriv ℝ n L z‖ = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2+m = m+1+1 by omega, ← norm_iteratedFDeriv_fderiv,
    show fderiv ℝ L = fun _ ↦ L from funext fun _ ↦ L.hasFDerivAt.fderiv,
    iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]

/-- Leibniz with an arbitrary linear factor, including n = 0. -/
theorem linear_smul_bound (L : Point →L[ℝ] E) {f : Field}
    (hf : ContDiffOn ℝ ∞ f punctured) (hz : z ≠ 0) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y • L y) z‖ ≤
      ‖iteratedFDeriv ℝ n f z‖ * ‖L z‖ +
      n * ‖iteratedFDeriv ℝ (n-1) f z‖ * ‖L‖ := by
  have hx : z ∈ punctured := hz
  have h := norm_iteratedFDerivWithin_smul_le hf L.contDiff.contDiffOn
    punctured_open.uniqueDiffOn hx (show (n : WithTop ℕ∞) ≤ ∞ by simp)
  simp_rw [iteratedFDerivWithin_of_isOpen _ punctured_open hx] at h
  refine h.trans_eq ?_
  cases n with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ n =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have he : (∑ i ∈ Finset.range n, ((n+1).choose i : ℝ) * ‖iteratedFDeriv ℝ i f z‖ *
        ‖iteratedFDeriv ℝ (n+1-i) L z‖) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      rw [linear_high L (by omega), mul_zero]
    rw [he, zero_add, Nat.choose_succ_self_right, Nat.choose_self, Nat.add_sub_cancel_left,
      Nat.sub_self, norm_iteratedFDeriv_one, L.hasFDerivAt.fderiv, norm_iteratedFDeriv_zero]
    rw [Nat.cast_one, one_mul, show n+1-1=n by omega, add_comm]

end Linear


theorem factor_add_one (hp : 0 < p) : factor (p+1) = 4*p*factor p := by
  rw [factor, Real.rpow_add_one (by norm_num : (4:ℝ) ≠ 0), Gamma_add_one hp.ne', factor]
  ring

def major (q r : ℝ) (n : ℕ) := (2:ℝ)^n * factor (q+n) * r ^ (-2*q-n)

variable {r : ℝ}

theorem major_pos (hq : 0 < q) (hr : 0 < r) (n : ℕ) : 0 < major q r n := by
  have h := factor_pos (show 0 < q+n by positivity)
  unfold major
  positivity

theorem major_step (q : ℝ) (hr : 0 < r) (n : ℕ) :
    major q r (n+1) = 2 * (major (q+1) r n * r) := by
  rw [major, major, Nat.cast_succ, pow_succ, show q+(n+1) = q+1+n by ring,
    show -2*q-(n+1) = -2*(q+1)-n+1 by ring, Real.rpow_add_one hr.ne']
  ring

theorem major_prev (hq : 1 ≤ q) (hr : 0 < r) (n : ℕ) :
    n * major q r (n-1) * 2 ≤ major q r n * r := by
  have hq' : 0 < q := by linarith
  cases n with
  | zero =>
    simpa using (mul_nonneg (major_pos hq' hr 0).le hr.le)
  | succ n =>
    rw [Nat.succ_sub_one, major, major, Nat.cast_succ, pow_succ,
      ← add_assoc q, factor_add_one (by positivity)]
    have he : r ^ (-2*q-(n+1)) * r = r ^ (-2*q-n) := by
      rw [← Real.rpow_add_one hr.ne']
      congr 1
      ring
    rw [mul_assoc _ (r ^ (-2*q-(n+1))), he]
    have hf := factor_pos (show 0 < q+n by positivity)
    calc
      _ = (n+1:ℝ) * (2^n * 2 * factor (q+n) * r ^ (-2*q-n)) := by ring
      _ ≤ 4 * (q+n) * (2^n * 2 * factor (q+n) * r ^ (-2*q-n)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

theorem radial_bound (hp : 0 < p) (hpq : p ≤ q) (hz : z ≠ 0) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (radial p) z‖ ≤ major q (Kernel.radius z) n := by
  have hr := Kernel.radius_pos hz
  induction n using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    cases n with
    | zero =>
      simpa only [norm_iteratedFDeriv_zero, major, pow_zero, Nat.cast_zero, add_zero,
        sub_zero, one_mul, radial, Function.comp_apply] using!
        profile_quadratic_bound hpq (hp.trans_le hpq) hz
    | succ n =>
      have he : fderiv ℝ (radial p) =ᶠ[𝓝 z] fun y ↦ radial (p+1) y • linearGradient y := by
        filter_upwards [punctured_open.mem_nhds (show z ∈ punctured from hz)] with y hy
        exact (radial_derivative hp hy).fderiv
      rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv ℝ n).eq_of_nhds, major_step q hr]
      have hp' : 0 < p+1 := by positivity
      have hq' : 1 ≤ q+1 := by linarith
      have ih₀ := ih n (by omega) hp' (show p+1 ≤ q+1 by linarith)
      have ih₁ := ih (n-1) (by omega) hp' (show p+1 ≤ q+1 by linarith)
      refine (linear_smul_bound linearGradient (radial_smooth hp') hz n).trans ?_
      rw [two_mul]
      refine add_le_add (mul_le_mul ih₀ (linearGradient_bound z)
        (norm_nonneg _) ((norm_nonneg _).trans ih₀)) ?_
      refine le_trans ?_ (major_prev hq' hr n)
      exact mul_le_mul (mul_le_mul_of_nonneg_left ih₁ (by positivity)) linearGradient_norm
        (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans ih₁))


theorem factor_growth (hq : 0 < q) (h3 : q ≤ 3) (n : ℕ) :
    factor (q+n) ≤ factor q * 12^n * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, factor_add_one (by positivity), pow_succ,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have h := factor_pos (show 0 < q+n by positivity)
    calc
      _ ≤ (12 * (n+1:ℝ)) * (factor q * 12^n * n.factorial) :=
        mul_le_mul (by linarith) ih h.le (by positivity)
      _ = _ := by ring

theorem major_growth (hq : 0 < q) (h3 : q ≤ 3) (hr : 0 < r) (n : ℕ) :
    major q r n ≤ factor q * 24^n * n.factorial * r ^ (-2*q-n) := by
  unfold major
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (factor_growth hq h3 n) (by positivity : 0 ≤ (2:ℝ)^n)).trans_eq ?_
  rw [show (24:ℝ) = 2*12 by norm_num, mul_pow]
  ring

theorem radial_linear_bound (L : Point →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (hp : 0 < p) (hpq : p ≤ q) (hq : 1 ≤ q) (h3 : q ≤ 3) (hz : z ≠ 0) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y ↦ radial p y • L y) z‖ ≤
      2 * factor q * 24^n * n.factorial * Kernel.radius z ^ (1-2*q-n) := by
  have hr := Kernel.radius_pos hz
  have hq' := hp.trans_le hpq
  have hz' : ‖L z‖ ≤ Kernel.radius z :=
    (L.le_opNorm z).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (Kernel.norm_le_radius _))
  have ha := radial_bound hp hpq hz n
  have hb := radial_bound hp hpq hz (n-1)
  have hprev : n * ‖iteratedFDeriv ℝ (n-1) (radial p) z‖ * ‖L‖ ≤ major q (Kernel.radius z) n * Kernel.radius z :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) (hL.trans (by norm_num))
      (norm_nonneg _) (by have := major_pos hq' hr (n-1); positivity)).trans (major_prev hq hr n)
  refine (linear_smul_bound L (radial_smooth hp) hz n).trans ?_
  refine (add_le_add (mul_le_mul ha hz' (norm_nonneg _) (major_pos hq' hr n).le) hprev).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (major_growth hq' h3 hr n) hr.le) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [show 1-2*q-n = -2*q-n+1 by ring, Real.rpow_add_one hr.ne']
  ring

theorem shortPlane_smooth (hα : 0 < α) (v : Point) :
    ContDiffOn ℝ ∞ (shortPlane α v) punctured := by
  have he : shortPlane α v = fun z ↦ -(8*π)⁻¹ * (dot v z * radial (1+α/2) z) :=
    funext (shortPlane_eq α v)
  rw [he]
  exact contDiffOn_const.mul ((dot v).contDiff.contDiffOn.mul (radial_smooth (by positivity)))

def leading (q : ℝ) := (8*π)⁻¹ * (2 * factor q)

theorem leading_pos (hq : 0 < q) : 0 < leading q := by
  have h := factor_pos hq
  unfold leading
  positivity

/-- Choose q = 1+α/2 at the singularity and q = 5/2 on all other images. -/
theorem shortPlane_all (hα : 0 < α) (hv : UnitDirection v)
    (hq : 1+α/2 ≤ q) (h3 : q ≤ 3) (hz : z ≠ 0) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (shortPlane α v) z‖ ≤
      leading q * 24^n * n.factorial * Kernel.radius z ^ (1-2*q-n) := by
  have he : shortPlane α v = fun y ↦ -(8*π)⁻¹ • (radial (1+α/2) y • dot v y) := by
    funext y
    rw [shortPlane_eq, smul_eq_mul, smul_eq_mul, mul_comm (dot v y)]
    rfl
  have hp : 0 < 1+α/2 := by positivity
  have hs : ContDiffAt ℝ ∞ (fun y ↦ radial (1+α/2) y • dot v y) z :=
    ((radial_smooth hp).smul (dot v).contDiff.contDiffOn).contDiffAt
    (punctured_open.mem_nhds (show z ∈ punctured from hz))
  rw [he, iteratedFDeriv_const_smul_apply' (hs.of_le (by simp)), norm_smul, norm_neg,
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (8*π)⁻¹)]
  refine (mul_le_mul_of_nonneg_left
    (radial_linear_bound (dot v) ((dot_norm v).trans hv) hp hq (by linarith) h3 hz n)
    (by positivity : (0:ℝ) ≤ (8*π)⁻¹)).trans_eq ?_
  unfold leading
  ring


section LocalSeries
variable {ι : Type*} {f : ι → Field} {u : ℕ → ι → ℝ} {s : Set Point}
variable (hs : IsOpen s) (hconn : IsPreconnected s) (hf : ∀ j, ContDiffOn ℝ ∞ (f j) s)
    (hu : ∀ n, Summable (u n)) (hb : ∀ n j y, y ∈ s → ‖iteratedFDeriv ℝ n (f j) y‖ ≤ u n j)
include hs hconn hf hu hb

private theorem local_derivative (n : ℕ) (hz : z ∈ s) :
    HasFDerivAt (fun y ↦ ∑' j, iteratedFDeriv ℝ n (f j) y)
      (∑' j, fderiv ℝ (iteratedFDeriv ℝ n (f j)) z) z := by
  have hd (j : ι) (x : Point) (hx : x ∈ s) : HasFDerivAt (iteratedFDeriv ℝ n (f j))
      (fderiv ℝ (iteratedFDeriv ℝ n (f j)) x) x := by
    have h := (hf j).differentiableOn_iteratedFDerivWithin
      (show (n : WithTop ℕ∞) < ∞ by simp) hs.uniqueDiffOn
    exact (h.congr (iteratedFDerivWithin_of_isOpen n hs).symm).differentiableAt
      (hs.mem_nhds hx) |>.hasFDerivAt
  have hd' (j : ι) (x : Point) (hx : x ∈ s) :
      ‖fderiv ℝ (iteratedFDeriv ℝ n (f j)) x‖ ≤ u (n+1) j := by
    rw [norm_fderiv_iteratedFDeriv]
    exact hb _ _ _ hx
  exact hasFDerivAt_tsum_of_isPreconnected (hu (n+1)) hs hconn hd hd' hz
    ((hu n).of_norm_bounded (fun j ↦ hb n j z hz)) hz

/-- Local version of the uniform derivative summation theorem. -/
theorem local_series_eq (n : ℕ) (hz : z ∈ s) :
    iteratedFDeriv ℝ n (fun y ↦ ∑' j, f j y) z = ∑' j, iteratedFDeriv ℝ n (f j) z := by
  induction n generalizing z with
  | zero =>
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ Point ℝ).symm.toContinuousLinearEquiv.map_tsum
  | succ n ih =>
    have he : iteratedFDeriv ℝ n (fun y ↦ ∑' j, f j y) =ᶠ[𝓝 z]
        fun y ↦ ∑' j, iteratedFDeriv ℝ n (f j) y := by
      filter_upwards [hs.mem_nhds hz] with y hy
      exact ih hy
    have h := (local_derivative hs hconn hf hu hb n hz).congr_of_eventuallyEq he
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h.fderiv]
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n+1) ↦ Point) ℝ).symm.toContinuousLinearEquiv.map_tsum

theorem local_series_smooth : ContDiffOn ℝ ∞ (fun x ↦ ∑' j, f j x) s := by
  have h (n : ℕ) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ n
      (fun x ↦ ∑' j, f j x) s) s := by
    have hd : DifferentiableOn ℝ (fun y ↦ ∑' j, iteratedFDeriv ℝ n (f j) y) s :=
      fun y hy ↦ (local_derivative hs hconn hf hu hb n hy).differentiableAt.differentiableWithinAt
    refine hd.congr fun y hy ↦ ?_
    rw [iteratedFDerivWithin_of_isOpen n hs hy]
    exact local_series_eq hs hconn hf hu hb n hy
  exact (contDiffOn_iff_continuousOn_differentiableOn hs.uniqueDiffOn).mpr
    ⟨fun n _ ↦ (h n).continuousOn, fun n _ ↦ h n⟩
end LocalSeries


/-- An open set containing the closed box used in the paper. -/
def box := ball (0:Point) (7*π/4)

theorem box_mem (hz : ‖z‖ ≤ 3*π/2) : z ∈ box := by
  rw [box,mem_ball_zero_iff]
  linarith [pi_pos]

theorem image_lower (hz : z ∈ box) {j : Mode} (hj : j ≠ 0) :
    π/12 * Decay.weight j ≤ Kernel.radius (z+lattice j) := by
  rw [box,mem_ball_zero_iff] at hz
  let m := max |(j.1 : ℝ)| |(j.2 : ℝ)|
  have h₁ : 1 ≤ m := by
    by_cases h : j.1 = 0
    · have h' : j.2 ≠ 0 := fun e ↦ hj (Prod.ext h e)
      exact le_max_of_le_right (by exact_mod_cast Int.one_le_abs h')
    exact le_max_of_le_left (by exact_mod_cast Int.one_le_abs h)
  have hw : Decay.weight j ≤ 3*m := by
    unfold Decay.weight
    have hx : |(j.1 : ℝ)| ≤ m := le_max_left _ _
    have hy : |(j.2 : ℝ)| ≤ m := le_max_right _ _
    linarith
  have hl : ‖lattice j‖ = 2*π*m := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lattice]
    simp only [abs_mul, abs_of_pos Real.two_pi_pos]
    exact (mul_max_of_nonneg _ _ Real.two_pi_pos.le).symm
  have ht := norm_sub_le (z+lattice j) z
  rw [add_sub_cancel_left, hl] at ht
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ π/12)).trans ?_
  apply le_trans _ (Kernel.norm_le_radius _)
  nlinarith [Real.pi_pos]

theorem image_ne (hz : z ∈ box) {j : Mode} (hj : j ≠ 0) : z+lattice j ≠ 0 := by
  have hp := Decay.weight_pos j
  have h := (show 0 < π/12 * Decay.weight j by positivity).trans_le (image_lower hz hj)
  intro he
  simp [he, Kernel.radius] at h

def imageMajor (n : ℕ) (j : Mode) : ℝ :=
  (leading (5/2) * ((π/12)^4)⁻¹ * (24*(π/12)⁻¹)^n * n.factorial) *
    (1 / Decay.weight j ^ 4)

theorem imageMajor_summable (n : ℕ) : Summable (imageMajor n) :=
  Decay.summable_plane.mul_left _

theorem imageMajor_nonneg (n : ℕ) (j : Mode) : 0 ≤ imageMajor n j := by
  have h := leading_pos (show (0:ℝ) < 5/2 by norm_num)
  unfold imageMajor
  positivity

private theorem image_power (hz : z ∈ box) {j : Mode} (hj : j ≠ 0) (n : ℕ) :
    Kernel.radius (z+lattice j) ^ (1-2*(5/2:ℝ)-n) ≤
      ((π/12)^4)⁻¹ * ((π/12)⁻¹)^n * (1 / Decay.weight j ^ 4) := by
  let r := Kernel.radius (z+lattice j)
  have hd := image_lower hz hj
  have hd' : π/12 ≤ r :=
    (le_mul_of_one_le_right (by positivity) (Decay.one_le_weight _)).trans hd
  have hr : 0 < r := Kernel.radius_pos (image_ne hz hj)
  have hw := Decay.weight_pos j
  have h₁ : (r^4)⁻¹ ≤ ((π/12)^4 * Decay.weight j ^ 4)⁻¹ := by
    rw [← mul_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hd _)
  have h₂ : (r⁻¹)^n ≤ ((π/12)⁻¹)^n :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hd') _
  rw [show (1-2*(5/2:ℝ)-n) = -(↑(4:ℕ) : ℝ) + -(n:ℝ) by norm_num; ring,
    Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_neg hr.le,
    Real.rpow_natCast, Real.rpow_natCast, ← inv_pow _ n]
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq ?_
  ring

def copy (α : ℝ) (v : Point) (j : Mode) (z : Point) := images α v z j

theorem copy_smooth (hα : 0 < α) (v : Point) (j : Mode) :
    ContDiffOn ℝ ∞ (copy α v j) box := by
  unfold copy images
  by_cases hj : j = 0
  · simp only [hj,ite_true]
    exact contDiffOn_const
  simp only [hj,ite_false]
  exact (shortPlane_smooth hα v).comp (contDiffOn_id.add contDiffOn_const)
    (fun _ hz ↦ image_ne hz hj)

theorem copy_bound (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v)
    (n : ℕ) (j : Mode) (z : Point) (hz : z ∈ box) :
    ‖iteratedFDeriv ℝ n (copy α v j) z‖ ≤ imageMajor n j := by
  by_cases hj : j = 0
  · have he : copy α v j = fun _ ↦ 0 := by funext y; simp [copy, images, hj]
    rw [he]
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero, norm_zero]; exact imageMajor_nonneg _ _
    | succ n => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; exact imageMajor_nonneg _ _
  have he : copy α v j = fun y ↦ shortPlane α v (y+lattice j) := by
    funext y
    simp [copy,images,hj]
  rw [he,iteratedFDeriv_comp_add_right]
  have h := leading_pos (show (0:ℝ) < 5/2 by norm_num)
  refine (shortPlane_all hα hv (show 1+α/2 ≤ 5/2 by linarith) (by norm_num)
    (image_ne hz hj) n).trans ?_
  refine (mul_le_mul_of_nonneg_left (image_power hz hj n) (by positivity)).trans_eq ?_
  rw [imageMajor, mul_pow]
  ring

def remainder (α : ℝ) (v z : Point) := ∑' j, copy α v j z

theorem remainder_smooth (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v) :
    ContDiffOn ℝ ∞ (remainder α v) box :=
  local_series_smooth isOpen_ball (convex_ball _ _).isPreconnected (copy_smooth hα v)
    imageMajor_summable (copy_bound hα h1 hv)

def remainderFactor := leading (5/2) * ((π/12)^4)⁻¹ * (∑' j, 1 / Decay.weight j ^ 4)

theorem remainder_bound (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v)
    (hz : z ∈ box) (n : ℕ) : ‖iteratedFDeriv ℝ n (remainder α v) z‖ ≤
      remainderFactor * (24*(π/12)⁻¹)^n * n.factorial := by
  have he := local_series_eq isOpen_ball (convex_ball _ _).isPreconnected (copy_smooth hα v)
    imageMajor_summable (copy_bound hα h1 hv) n hz
  unfold remainder
  rw [he]
  refine (tsum_of_norm_bounded (imageMajor_summable n).hasSum
    (fun j ↦ copy_bound hα h1 hv n j z hz)).trans_eq ?_
  unfold imageMajor remainderFactor
  rw [tsum_mul_left]
  ring


theorem short_decomposition (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v)
    (hz : z ∈ box) : short α v z = shortPlane α v z + remainder α v z := by
  have hs : Summable (fun j ↦ copy α v j z) := by
    refine (imageMajor_summable 0).of_norm_bounded (fun j ↦ ?_)
    simpa only [norm_iteratedFDeriv_zero] using copy_bound hα h1 hv 0 j z hz
  have he := (hasSum_ite_eq (0:Mode) (shortPlane α v z)).add hs.hasSum
  refine Eq.trans ?_ he.tsum_eq
  refine tsum_congr fun j ↦ ?_
  by_cases hj : j = 0
  · simp [hj, copy,images, show lattice 0 = 0 by ext <;> simp [lattice]]
  simp [hj,copy,images]

theorem short_smooth (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v)
    (hz : z ∈ box) (hne : z ≠ 0) : ContDiffAt ℝ ∞ (short α v) z := by
  have hs := (shortPlane_smooth hα v).contDiffAt
    (punctured_open.mem_nhds (show z ∈ punctured from hne))
  have hr := (remainder_smooth hα h1 hv).contDiffAt (isOpen_ball.mem_nhds hz)
  refine (hs.add hr).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  exact short_decomposition hα h1 hv hy

theorem component_smooth (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v)
    (hz : z ∈ box) (hne : z ≠ 0) : ContDiffAt ℝ ∞ (component α v) z :=
  contDiffAt_const.mul ((short_smooth hα h1 hv hz hne).add (long_smooth hα h1 v).1.contDiffAt)

theorem kernel_smooth (hα : 0 < α) (h1 : α < 1) :
    ContDiffOn ℝ ∞ (kernel α) (range lattice)ᶜ := by
  intro x hx
  obtain ⟨z,hz,k,rfl⟩ := Gsqg.Quotient.exists_cell x
  have hne : z ≠ 0 := by
    intro h
    apply hx
    exact ⟨k,by rw [h,zero_add]⟩
  rw [TorusKernel.cell_eq, mem_closedBall_zero_iff] at hz
  have hb := box_mem (show ‖z‖ ≤ 3*π/2 by linarith [pi_pos])
  have hs : ContDiffAt ℝ ∞ (kernel α) z :=
    (component_smooth hα h1 (show UnitDirection (0,-1) by simp [UnitDirection]) hb hne).prodMk
      (component_smooth hα h1 (show UnitDirection (1,0) by simp [UnitDirection]) hb hne)
  have he : kernel α = kernel α ∘ (fun y ↦ y-lattice k) := by
    funext y
    simpa only [Function.comp_apply, sub_add_cancel] using kernel_periodic α (y-lattice k) k
  rw [he]
  have hs' : ContDiffAt ℝ ∞ (kernel α) (z+lattice k-lattice k) := by simpa using hs
  exact (hs'.comp (z+lattice k) (f := fun y ↦ y-lattice k)
    (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt

end Gsqg.HeatRegularity
