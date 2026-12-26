module

public import Gsqg.Plane.Kernel
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Weighted comparison for planar closed solutions

At a maximum of the weighted difference, both velocities are controlled
by the size of that difference and a bound on one reference solution.
Composing the squared difference with `s ↦ s / (1 + s)` absorbs the
growth of the second velocity. This yields uniqueness and a continuous
dependence estimate with constants depending only on the reference path.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

namespace Gsqg.Plane.Local

namespace Comparison

variable {α S t : ℝ} {f g : Data} {θ ψ : ScalarPath} {u v : VectorPath}

/-- The reciprocal of the weight is integrable on the plane. -/
def weight (x : E) : ℝ := (1 + ‖x‖^2)^2

theorem one_le_weight (x : E) : 1 ≤ weight x :=
  one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg ‖x‖))

theorem weight_pos (x : E) : 0 < weight x := zero_lt_one.trans_le (one_le_weight x)

theorem weight_inv_integrable : Integrable (fun x : E => (weight x)⁻¹) := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure E))
    (r := 4) (by norm_num [E])
  refine h.congr (Eventually.of_forall fun x => ?_)
  change (1 + ‖x‖^2)^(-(4 : ℝ) / 2) = (weight x)⁻¹
  rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_natCast, weight]

theorem continuous_weight : Continuous weight := by
  unfold weight
  fun_prop

theorem differentiable_weight : Differentiable ℝ weight := by
  intro x
  exact ((((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).const_add (1 : ℝ)).pow 2).differentiableAt

theorem weight_deriv (x y : E) :
    |fderiv ℝ weight x y| ≤ 4 * weight x * ‖y‖ := by
  have hd := (((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).const_add (1 : ℝ)).pow 2
  have he : fderiv ℝ weight x y = 4 * (1 + ‖x‖^2) * ⟪x, y⟫ := by
    unfold weight
    simp only [id_eq] at hd
    rw [hd.fderiv]
    simp [innerSL_apply_apply, two_smul]
    ring
  rw [he, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 4 * (1 + ‖x‖^2))]
  have hx : ‖x‖ ≤ 1 + ‖x‖^2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  refine (mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg y)))
    (by positivity : (0:ℝ) ≤ 4 * (1 + ‖x‖^2))).trans_eq ?_
  unfold weight
  ring

/-- A continuous bound on a weighted derivative with an extra power for tails. -/
def size (k n : ℕ) (f : Data) : ℝ :=
  2 * (SchwartzMap.seminorm ℝ k n f + SchwartzMap.seminorm ℝ (k+4) n f)

theorem size_nonneg (k n : ℕ) (f : Data) : 0 ≤ size k n f := by
  unfold size
  exact mul_nonneg (by norm_num) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))

theorem continuous_size (k n : ℕ) : Continuous (size k n) := by
  unfold size
  fun_prop

theorem size_le (k n : ℕ) (f : Data) (x : E) :
    ‖x‖^k * (weight x * ‖iteratedFDeriv ℝ n (f : E → ℝ) x‖) ≤ size k n f := by
  have h : weight x ≤ 2 * (1 + ‖x‖^4) := by
    unfold weight
    nlinarith [sq_nonneg (‖x‖^2 - 1)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    (pow_nonneg (norm_nonneg x) k)).trans ?_
  unfold size
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (f.le_seminorm ℝ k n x)
    (f.le_seminorm ℝ (k+4) n x)) (by norm_num : (0:ℝ) ≤ 2))
  rw [pow_add]
  exact le_of_eq (by ring)

theorem weight_value (f : Data) (x : E) : weight x * |f x| ≤ size 0 0 f := by
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
    size_le 0 0 f x

theorem weight_tail (f : Data) (x : E) :
    ‖x‖ * (weight x * |f x|) ≤ size 1 0 f := by
  simpa only [pow_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using size_le 1 0 f x

theorem weight_gradient (f : Data) (x : E) :
    weight x * ‖fderiv ℝ (f : E → ℝ) x‖ ≤ size 0 1 f := by
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_one] using size_le 0 1 f x

def constant (α : ℝ) : ℝ :=
  velocityConstant α * (1 + ∫ y : E, (weight y)⁻¹)

theorem constant_pos (ha : 0 < α) (hb : α < 1) : 0 < constant α := by
  have h : 0 ≤ ∫ y : E, (weight y)⁻¹ := integral_nonneg fun y => inv_nonneg.mpr (weight_pos y).le
  exact mul_pos (velocityConstant_pos ha hb) (by positivity)

theorem norm_velocity (ha : 0 < α) (hb : α < 1) {M : ℝ}
    (h : ∀ y, weight y * |f y| ≤ M) (x : E) :
    ‖velocity α f x‖ ≤ constant α * M := by
  have hsup (y : E) : ‖f y‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_weight y)).trans (h y)
  have hmass : (∫ y, ‖f y‖) ≤ M * (∫ y : E, (weight y)⁻¹) := by
    rw [← integral_const_mul]
    apply integral_mono (f.integrable (μ := volume)).norm (weight_inv_integrable.const_mul M)
    intro y
    change ‖f y‖ ≤ M * (weight y)⁻¹
    rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (weight_pos y), mul_comm]
    exact h y
  refine (norm_velocity_le ha hb f hsup x).trans ((mul_le_mul_of_nonneg_left
    (add_le_add_right hmass M) (velocityConstant_pos ha hb).le).trans_eq ?_)
  unfold constant
  ring

theorem velocity_sub (ha : 0 < α) (hb : α < 1) (f g : Data) (x : E) :
    velocity α (g - f) x = velocity α g x - velocity α f x := by
  simp only [velocity, sub_apply, sub_smul]
  rw [integral_sub (velocity_integrable ha hb g x) (velocity_integrable ha hb f x)]

/-- Smooth increasing saturation of the squared amplitude. -/
def sat (z : ℝ) : ℝ := z^2 / (1 + z^2)

theorem sat_nonneg (z : ℝ) : 0 ≤ sat z := by unfold sat; positivity

theorem sat_le_sq (z : ℝ) : sat z ≤ z^2 := by
  rw [sat, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (z^2)]

theorem sat_le_abs (z : ℝ) : sat z ≤ |z| := by
  rw [sat, div_le_iff₀ (by positivity), ← sq_abs z]
  calc
    |z|^2 = |z| * |z| := sq _
    _ ≤ |z| * (1 + |z| ^ 2) := mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (|z| - 1)]) (abs_nonneg _)

theorem sat_le_iff (y z : ℝ) : sat y ≤ sat z ↔ |y| ≤ |z| := by
  rw [sat, sat, div_le_div_iff₀ (by positivity) (by positivity),
    ← sq_le_sq₀ (abs_nonneg y) (abs_nonneg z), sq_abs, sq_abs]
  constructor <;> intro h <;> nlinarith

theorem continuous_sat : Continuous sat := by
  unfold sat
  exact (continuous_id.pow 2).div (continuous_const.add (continuous_id.pow 2))
    (fun x => by change 1 + x^2 ≠ 0; positivity)

def discount (B t z : ℝ) : ℝ := Real.exp (-(2 * B) * t) * sat z

theorem discount_le_abs {B : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) (z : ℝ) :
    discount B t z ≤ |z| := by
  exact (mul_le_of_le_one_left (sat_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht))).trans (sat_le_abs _)

theorem spatial_at_max {B : ℝ} {x : E} {w : E → ℝ}
    (hm : ∀ y, discount B t (w y) ≤ discount B t (w x)) :
    (∀ y, |w y| ≤ |w x|) ∧ fderiv ℝ w x = 0 := by
  have h (y : E) : |w y| ≤ |w x| :=
    (sat_le_iff _ _).mp (le_of_mul_le_mul_left (hm y) (Real.exp_pos _))
  refine ⟨h, ?_⟩
  rcases le_total 0 (w x) with hp | hn
  · have hi : IsMaxOn w univ x := fun y _ =>
      (le_abs_self _).trans ((h y).trans_eq (abs_of_nonneg hp))
    exact (hi.isLocalMax univ_mem).fderiv_eq_zero
  · have hi : IsMinOn w univ x := by
      intro y _
      have hb := (neg_le_abs (w y)).trans (h y)
      rw [abs_of_nonpos hn] at hb
      exact neg_le_neg_iff.mp hb
    exact (hi.isLocalMin univ_mem).fderiv_eq_zero

/-- The tangent direction pointing towards zero is available at every
positive time, including the right endpoint. Adapted from
`Gsqg.Uniqueness.time_deriv_nonneg`. -/
private theorem time_deriv_nonneg {F : ℝ → ℝ} {d : ℝ}
    (ht : t ∈ Icc 0 S) (ht0 : 0 < t)
    (hm : IsMaxOn F (Icc 0 S) t) (hd : HasDerivWithinAt F d (Icc 0 S) t) : 0 ≤ d := by
  have hseg := (convex_Icc (𝕜 := ℝ) (0 : ℝ) S).segment_subset ht
    (left_mem_Icc.mpr (ht.1.trans ht.2))
  have hn := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hseg)
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, zero_sub, neg_mul, neg_nonpos] at hn
  exact nonneg_of_mul_nonneg_right hn ht0

theorem time_at_max {w : ℝ → ℝ} {d B : ℝ}
    (ht : t ∈ Icc 0 S) (ht0 : 0 < t) (hw : w t ≠ 0)
    (hm : ∀ r ∈ Icc 0 S, discount B r (w r) ≤ discount B t (w t))
    (hd : HasDerivWithinAt w d (Icc 0 S) t) :
    B * (1 + |w t|^2) * |w t| ≤ |d| := by
  have he : HasDerivWithinAt (fun s => Real.exp (-(2 * B) * s))
      (Real.exp (-(2 * B) * t) * -(2 * B)) (Icc 0 S) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-(2 * B))).exp.hasDerivWithinAt
  have hs : HasDerivWithinAt (fun s => sat (w s)) (2 * w t * d / (1 + w t^2)^2) (Icc 0 S) t := by
    have hp := hd.pow 2
    refine (hp.div (hp.const_add 1) (by change 1 + w t ^ 2 ≠ 0; positivity)).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hrate := time_deriv_nonneg ht ht0
    (show IsMaxOn (fun r => discount B r (w r)) (Icc 0 S) t from hm) (he.mul hs)
  change 0 ≤ Real.exp (-(2 * B) * t) * -(2 * B) * sat (w t) +
    Real.exp (-(2 * B) * t) * (2 * w t * d / (1 + w t^2)^2) at hrate
  rw [mul_assoc, ← mul_add] at hrate
  have hsum := nonneg_of_mul_nonneg_right hrate (Real.exp_pos _)
  unfold sat at hsum
  have hr : B * (1 + w t ^ 2) * w t ^ 2 ≤ w t * d := by
    have hp : 0 < 1 + w t ^ 2 := by positivity
    field_simp at hsum
    linarith only [hsum]
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hw)
  rw [mul_assoc _ |w t|, ← sq, sq_abs, mul_comm |d|, ← abs_mul]
  exact hr.trans (le_abs_self _)

/-- A weighted difference with signed values. -/
def diff (ψ θ : ScalarPath) (t : ℝ) (x : E) : ℝ :=
  weight x * (ψ t x - θ t x)

theorem abs_diff (ψ θ : ScalarPath) (t : ℝ) (x : E) :
    |diff ψ θ t x| = weight x * |(ψ t - θ t) x| := by
  rw [diff, abs_mul, abs_of_pos (weight_pos _), sub_apply]

theorem continuous_diff (h : Solves α f S θ u) (k : Solves α g S ψ v) :
    ContinuousOn (Function.uncurry (diff ψ θ)) (Icc 0 S ×ˢ (univ : Set E)) :=
  (continuous_weight.comp continuous_snd).continuousOn.mul
    (k.smooth.continuousOn.sub h.smooth.continuousOn)

/-- The extra weight on a single pair of paths suffices to exclude spatial
infinity. The cutoff radius can depend on the second solution. -/
theorem exists_max (h : Solves α f S θ u) (k : Solves α g S ψ v)
    {B : ℝ} (hB : 0 ≤ B) {y : E} (ht : t ∈ Icc 0 S)
    (hpos : 0 < discount B t (diff ψ θ t y)) :
    ∃ r ∈ Icc 0 S, ∃ x : E, ∀ s ∈ Icc 0 S, ∀ z : E,
      discount B s (diff ψ θ s z) ≤ discount B r (diff ψ θ r x) := by
  let F : ℝ × E → ℝ := fun p => discount B p.1 (diff ψ θ p.1 p.2)
  have hF : ContinuousOn F (Icc 0 S ×ˢ (univ : Set E)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
      (continuous_sat.comp_continuousOn (continuous_diff h k))
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    ((continuous_size 1 0).comp_continuousOn (k.decay.sub h.decay))).bddAbove
  let R := max ‖y‖ (M / F (t,y))
  have hy : y ∈ closedBall (0 : E) R := mem_closedBall_zero_iff.mpr (le_max_left ..)
  obtain ⟨⟨r, x⟩, ⟨hr, _⟩, hm⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E) R)).exists_isMaxOn
    ⟨(t,y), ht, hy⟩ (hF.mono (prod_mono_right (subset_univ _)))
  refine ⟨r, hr, x, fun s hs z => ?_⟩
  by_cases hz : z ∈ closedBall (0 : E) R
  · exact hm (show (s,z) ∈ Icc 0 S ×ˢ closedBall 0 R from ⟨hs,hz⟩)
  rw [mem_closedBall_zero_iff, not_le] at hz
  have hn : 0 < ‖z‖ := (norm_nonneg y).trans_lt ((le_max_left _ _).trans_lt hz)
  have hMz : M ≤ ‖z‖ * F (t,y) :=
    (div_le_iff₀ hpos).mp ((le_max_right _ _).trans hz.le)
  refine le_trans ?_ (hm (show (t,y) ∈ Icc 0 S ×ˢ closedBall 0 R from ⟨ht,hy⟩))
  refine (discount_le_abs hB hs.1 _).trans ?_
  rw [abs_diff]
  apply le_of_mul_le_mul_left _ hn
  exact (weight_tail (ψ s - θ s) z).trans ((show size 1 0 (ψ s - θ s) ≤ M from
    hM ⟨s, hs, rfl⟩).trans hMz)

theorem difference_deriv (h : Solves α f S θ u) (k : Solves α g S ψ v)
    (ht : t ∈ Icc 0 S) {x : E} (hz : fderiv ℝ (diff ψ θ t) x = 0) :
    HasDerivWithinAt (fun s => diff ψ θ s x)
      ((ψ t x - θ t x) * fderiv ℝ weight x (v t x) +
        weight x * fderiv ℝ (θ t : E → ℝ) x (u t x - v t x)) (Icc 0 S) t := by
  have hd := ((k.transport t ht x).sub (h.transport t ht x)).const_mul (weight x)
  have hzero := congrArg (fun A : E →L[ℝ] ℝ => A (v t x)) hz
  change fderiv ℝ (weight * ((ψ t : E → ℝ) - (θ t : E → ℝ))) x (v t x) = 0 at hzero
  have hdψ := (ψ t).differentiable x
  have hdθ := (θ t).differentiable x
  rw [fderiv_mul (differentiable_weight x) (hdψ.sub hdθ), fderiv_sub hdψ hdθ] at hzero
  change weight x * (fderiv ℝ (ψ t : E → ℝ) x (v t x) -
    fderiv ℝ (θ t : E → ℝ) x (v t x)) +
    (ψ t x - θ t x) * fderiv ℝ weight x (v t x) = 0 at hzero
  apply hd.congr_deriv
  rw [map_sub]
  linarith only [hzero]

/-- The velocity difference is controlled by the scalar difference at a
single time, uniformly over all spatial points. -/
theorem velocity_bound (ha : 0 < α) (hb : α < 1)
    (h : Solves α f S θ u) (k : Solves α g S ψ v)
    (ht : t ∈ Icc 0 S) {R : ℝ} (hr : ∀ y, |diff ψ θ t y| ≤ R) (x : E) :
    ‖v t x - u t x‖ ≤ constant α * R := by
  rw [(h.law _ ht).eq_velocity, (k.law _ ht).eq_velocity, ← velocity_sub ha hb]
  exact norm_velocity ha hb (fun y => (abs_diff _ _ _ _).symm.trans_le (hr y)) x

theorem rate_bound (ha : 0 < α) (hb : α < 1)
    (h : Solves α f S θ u) (k : Solves α g S ψ v)
    (ht : t ∈ Icc 0 S) {A : ℝ} (hA : 0 ≤ A)
    (hA₀ : size 0 0 (θ t) ≤ A) (hA₁ : size 0 1 (θ t) ≤ A)
    {x : E} (hr : ∀ y, |diff ψ θ t y| ≤ |diff ψ θ t x|) :
    |(ψ t x - θ t x) * fderiv ℝ weight x (v t x) +
      weight x * fderiv ℝ (θ t : E → ℝ) x (u t x - v t x)| ≤
      5 * constant α * (A + 1) * (1 + |diff ψ θ t x|^2) * |diff ψ θ t x| := by
  let r := |diff ψ θ t x|
  have hr₀ : 0 ≤ r := abs_nonneg _
  have hc := constant_pos ha hb
  have he : weight x * |ψ t x - θ t x| = r := by
    unfold r
    rw [abs_diff, sub_apply]
  have hδ : ‖v t x - u t x‖ ≤ constant α * r := velocity_bound ha hb h k ht hr x
  have hu : ‖u t x‖ ≤ constant α * A := by
    rw [(h.law _ ht).eq_velocity]
    exact norm_velocity ha hb (fun y => (weight_value _ y).trans hA₀) x
  have hv : ‖v t x‖ ≤ constant α * (A + r) := by
    rw [mul_add]
    exact (norm_le_insert' (v t x) (u t x)).trans (add_le_add hu hδ)
  have h₁ : |(ψ t x - θ t x) * fderiv ℝ weight x (v t x)| ≤
      4 * constant α * (A + r) * r := by
    rw [abs_mul]
    calc
      _ ≤ |ψ t x - θ t x| * (4 * weight x * (constant α * (A + r))) :=
        mul_le_mul_of_nonneg_left ((weight_deriv x _).trans
          (mul_le_mul_of_nonneg_left hv (mul_nonneg (by norm_num) (weight_pos _).le))) (abs_nonneg _)
      _ = 4 * constant α * (A + r) * (weight x * |ψ t x - θ t x|) := by ring
      _ = _ := by rw [he]
  have h₂ : |weight x * fderiv ℝ (θ t : E → ℝ) x (u t x - v t x)| ≤
      constant α * (A + r) * r := by
    rw [abs_mul, abs_of_pos (weight_pos x), ← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left
      ((fderiv ℝ (θ t : E → ℝ) x).le_opNorm _) (weight_pos x).le).trans ?_
    rw [← mul_assoc, norm_sub_rev]
    refine (mul_le_mul (((weight_gradient (θ t) x).trans hA₁).trans
      (le_add_of_nonneg_right hr₀)) hδ (norm_nonneg _) (add_nonneg hA hr₀)).trans_eq ?_
    ring
  have hAr : A + r ≤ (A + 1) * (1 + r^2) := by
    nlinarith [sq_nonneg (r - 1), mul_nonneg hA (sq_nonneg r)]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  calc
    _ = 5 * constant α * (A + r) * r := by ring
    _ ≤ 5 * constant α * ((A + 1) * (1 + r^2)) * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAr (by positivity)) hr₀
    _ = _ := by rw [← mul_assoc (5 * constant α)]

/-- Constants in the comparison are set using one reference path. -/
theorem compare (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u) :
    ∃ B : ℝ, 0 < B ∧ ∀ {g : Data} {ψ : ScalarPath} {v : VectorPath},
      Solves α g S ψ v → ∀ t ∈ Icc 0 S, ∀ y,
      discount B t (diff ψ θ t y) ≤ (size 0 0 (g - f))^2 := by
  obtain ⟨A, hA⟩ := (isCompact_Icc.image_of_continuousOn
    (((continuous_size 0 0).max (continuous_size 0 1)).comp_continuousOn h.decay)).bddAbove
  have hbd (r : ℝ) (hr : r ∈ Icc 0 S) : size 0 0 (θ r) ≤ A ∧ size 0 1 (θ r) ≤ A :=
    max_le_iff.mp (hA ⟨r,hr,rfl⟩)
  have hn : 0 ≤ A :=
    (size_nonneg 0 0 _).trans (hbd 0 (left_mem_Icc.mpr h.positive.le)).1
  let B := 5 * constant α * (A + 1) + 1
  have hc := constant_pos ha hb
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, hB, ?_⟩
  intro g ψ v k t ht y
  by_contra! hgt
  obtain ⟨r,hr,x,hm⟩ := exists_max h k hB.le ht ((sq_nonneg _).trans_lt hgt)
  have hbad := hgt.trans_le (hm t ht y)
  have hr0 : 0 < r := by
    rcases hr.1.eq_or_lt with he | he
    · subst r
      exfalso
      apply hbad.not_ge
      rw [discount, mul_zero, Real.exp_zero, one_mul]
      refine (sat_le_sq _).trans ?_
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_diff, k.initial, h.initial]
      exact weight_value _ _
    · exact he
  have hp : diff ψ θ r x ≠ 0 := by
    intro hz
    have hpos := (sq_nonneg _).trans_lt hbad
    simp [discount, hz, sat] at hpos
  obtain ⟨hR, hz⟩ := spatial_at_max (hm r hr)
  have hrule := difference_deriv h k hr hz
  have htime := time_at_max hr hr0 hp (fun s hs => hm s hs x) hrule
  have hup := rate_bound ha hb h k hr hn (hbd _ hr).1 (hbd _ hr).2 hR
  have hfactor : 0 < 1 + |diff ψ θ r x|^2 := by positivity
  have hcontra := le_of_mul_le_mul_right
    (le_of_mul_le_mul_right (htime.trans hup) (abs_pos.mpr hp)) hfactor
  exact (lt_add_one _).not_ge hcontra

/-- Undo the saturation on a sufficiently small neighborhood of the datum. -/
theorem undo_discount {z D B : ℝ} (ht : t ∈ Icc 0 S) (hB : 0 < B)
    (hD : 0 ≤ D) (hd : discount B t z ≤ D^2)
    (hs : 2 * Real.exp (2 * B * S) * D ≤ 1) :
    |z| ≤ 2 * Real.exp (2 * B * S) * D := by
  have hS := ht.1.trans ht.2
  let T := Real.exp (2 * B * S)
  have hT : 1 ≤ T := Real.one_le_exp_iff.mpr (by positivity)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hD1 : D ≤ 1 := by
    exact (le_mul_of_one_le_left hD (by linarith : 1 ≤ 2*T)).trans hs
  have hsmall : T * D^2 ≤ 1 / 2 := by
    have hd' := mul_le_mul_of_nonneg_left (show 2*T*D ≤ 1 from hs) hD
    nlinarith only [hd', hD1]
  have hx : sat z ≤ T * D^2 := by
    have he : Real.exp (2*B*t) ≤ T := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    rw [discount, neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  have hz : z^2 ≤ 2*T*D^2 := by
    rw [sat, div_le_iff₀ (by positivity)] at hx
    nlinarith only [hx, mul_le_mul_of_nonneg_right hsmall (sq_nonneg z)]
  change |z| ≤ 2*T*D
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2*T*D), sq_abs, mul_pow]
  exact hz.trans (mul_le_mul_of_nonneg_right (by nlinarith : 2*T ≤ (2*T)^2) (sq_nonneg _))

/-- The same choice of constant works at all times through the horizon. -/
theorem stability (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u) :
    ∃ M : ℝ, 0 < M ∧ ∀ {g : Data} {ψ : ScalarPath} {v : VectorPath},
      Solves α g S ψ v → M * size 0 0 (g - f) ≤ 1 → ∀ t ∈ Icc 0 S, ∀ x,
        |diff ψ θ t x| ≤ M * size 0 0 (g - f) ∧
        ‖v t x - u t x‖ ≤ constant α * (M * size 0 0 (g - f)) := by
  obtain ⟨B, hB, hbound⟩ := compare ha hb h
  refine ⟨2 * Real.exp (2 * B * S), by positivity, ?_⟩
  intro g ψ v k hs t ht x
  have hdiff (y : E) := undo_discount ht hB (size_nonneg _ _ _) (hbound k t ht y) hs
  exact ⟨hdiff x, velocity_bound ha hb h k ht hdiff x⟩

end Comparison

/-- Uniqueness holds up to both faces of every common closed interval. -/
theorem unique_closed {α S : ℝ} (ha : 0 < α) (hb : α < 1)
    {f : Data} {θ ψ : ScalarPath} {u v : VectorPath}
    (h : Solves α f S θ u) (h' : Solves α f S ψ v) :
    EqOn θ ψ (Icc 0 S) ∧ EqOn u v (Icc 0 S) := by
  obtain ⟨M, _, hm⟩ := Comparison.stability ha hb h
  have h0 : M * Comparison.size 0 0 (f - f) = 0 := by simp [Comparison.size]
  have he := hm h' (h0.trans_le zero_le_one)
  have hθ : EqOn θ ψ (Icc 0 S) := by
    intro t ht
    ext x
    have hx := (he t ht x).1.trans_eq h0
    rw [Comparison.abs_diff, sub_apply] at hx
    have hs := nonpos_of_mul_nonpos_right hx (Comparison.weight_pos x)
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp hs)).symm
  refine ⟨hθ, ?_⟩
  intro t ht
  rw [(h.law t ht).eq_velocity, (h'.law t ht).eq_velocity, hθ ht]

/-- Dependence on a parameter in an arbitrary topological space is
uniform over the common time interval and the entire plane. -/
theorem uniform_values {α S : ℝ} (ha : 0 < α) (hb : α < 1)
    {X : Type*} [TopologicalSpace X] {f : X → Data}
    {θ : X → ScalarPath} {u : X → VectorPath}
    (hf : Continuous f) (h : ∀ a, Solves α (f a) S (θ a) (u a)) (a : X) :
    ∀ ε > (0 : ℝ), ∀ᶠ b in 𝓝 a, ∀ t ∈ Icc 0 S, ∀ x : E,
      Comparison.weight x * |θ b t x - θ a t x| < ε ∧ ‖u b t x - u a t x‖ < ε := by
  intro ε hε
  obtain ⟨M, _, hm⟩ := Comparison.stability ha hb (h a)
  let d := fun b => M * Comparison.size 0 0 (f b - f a)
  have hd : Continuous d :=
    continuous_const.mul ((Comparison.continuous_size 0 0).comp (hf.sub continuous_const))
  have hz : d a = 0 := by simp [d, Comparison.size]
  have hd' : Tendsto d (𝓝 a) (𝓝 0) := hz ▸ hd.tendsto a
  have hv : Tendsto (fun b => Comparison.constant α * d b) (𝓝 a) (𝓝 0) := by
    simpa only [mul_zero] using hd'.const_mul (Comparison.constant α)
  filter_upwards [hd'.eventually (gt_mem_nhds zero_lt_one),
    hd'.eventually (gt_mem_nhds hε), hv.eventually (gt_mem_nhds hε)] with b hb' hs hu
  intro t ht x
  obtain ⟨h₀, h₁⟩ := hm (h b) hb'.le t ht x
  rw [Comparison.abs_diff, sub_apply] at h₀
  exact ⟨h₀.trans_lt hs, h₁.trans_lt hu⟩

/-- Joint scalar and velocity evaluations of a trial family through a
common regular horizon. -/
theorem continuous_values {α S : ℝ} (ha : 0 < α) (hb : α < 1)
    {X : Type*} [TopologicalSpace X] {f : X → Data}
    {θ : X → ScalarPath} {u : X → VectorPath}
    (hf : Continuous f) (h : ∀ a, Solves α (f a) S (θ a) (u a)) :
    Continuous (fun z : (X × Icc (0 : ℝ) S) × E =>
      (θ z.1.1 z.1.2.val z.2, u z.1.1 z.1.2.val z.2)) := by
  let Y := (X × Icc (0 : ℝ) S) × E
  let H := fun (b : X) (q : Y) => (θ b q.1.2.val q.2, u b q.1.2.val q.2)
  rw [continuous_iff_continuousAt]
  intro z
  let a := z.1.1
  have hq : Continuous (fun q : Y => (q.1.2.val, q.2)) := by fun_prop
  have hr : Continuous (H a) :=
    ((h a).smooth.continuousOn.prodMk (h a).velocitySmooth.continuousOn).comp_continuous hq
      (fun q => ⟨q.1.2.property, trivial⟩)
  change Tendsto (fun q : Y => H q.1.1 q) (𝓝 z) (𝓝 (H a z))
  apply (hr.tendsto z).congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : Tendsto (fun q : Y => q.1.1) (𝓝 z) (𝓝 a) :=
    (continuous_fst.comp continuous_fst).tendsto z
  filter_upwards [hp.eventually (uniform_values ha hb hf h a ε hε)] with q hq'
  obtain ⟨hs, hv⟩ := hq' q.1.2.val q.1.2.property q.2
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, Prod.dist_eq,
    Real.dist_eq, dist_eq_norm]
  exact max_lt ((le_mul_of_one_le_left (abs_nonneg _)
    (Comparison.one_le_weight q.2)).trans_lt hs) hv

end Gsqg.Plane.Local
