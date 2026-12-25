module

public import Gsqg.HeatSize
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Gradient bounds for the velocity kernel

Lemma 6.2(a,d). A radial incomplete gamma integral isolates the derivatives
that cost a power of the distance to the origin. On translated images the
integral has a summable majorant uniform in a neighborhood of each point.
-/

noncomputable section

open MeasureTheory Set Real Filter Metric
open scoped Real Topology ContDiff
namespace Gsqg.HeatGradient
open HeatKernel HeatBound HeatVelocity HeatSize

variable {p q r α : ℝ} {v z : Point}

private abbrev μ := volume.restrict (Ioc (0:ℝ) 1)

def density (p r t : ℝ) := t ^ (-p-1) * exp (-(r/t))
def profile (p r : ℝ) := ∫ t in Ioc (0:ℝ) 1, density p r t

theorem profile_bound (h : p ≤ q) (hq : 0 < q) (hr : 0 < r) :
    ‖profile p r‖ ≤ r ^ (-q) * Gamma q := by
  obtain ⟨hi,he⟩ := inverted_laplace hq hr
  have hs : Ioc (0:ℝ) 1 ⊆ Ioi 0 := Ioc_subset_Ioi_self
  rw [profile, ← he]
  refine (norm_integral_le_of_norm_le (hi.mono_set hs) ?_).trans ?_
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    have ht' := ht.1
    rw [density, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge ht' ht.2 (by linarith)) (Real.exp_pos _).le
  refine setIntegral_mono_set hi ?_ (.of_forall hs)
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  change 0 ≤ t ^ (-q-1) * exp (-(r/t))
  positivity

theorem density_derivative (p r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ density p x t) (-density (p+1) r t) r := by
  have h := (((hasDerivAt_id' r).div_const t).neg.exp).const_mul (t ^ (-p-1))
  unfold density
  convert h using 1
  simp only [Pi.neg_apply]
  rw [show -(p+1)-1 = -p-1-1 by ring, Real.rpow_sub_one ht.ne']
  ring

theorem profile_derivative (hp : 0 < p) (hr : 0 < r) :
    HasDerivAt (profile p) (-profile (p+1) r) r := by
  have hi : Integrable (density p r) μ :=
    (inverted_laplace hp hr).1.mono_set Ioc_subset_Ioi_self
  have hb : Integrable (density (p+1) (r/2)) μ :=
    (inverted_laplace (show 0 < p+1 by linarith) (half_pos hr)).1.mono_set Ioc_subset_Ioi_self
  have hm (p u : ℝ) : Measurable (density p u) := by unfold density; fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := density (p+1) (r/2)) (F := density p) (F' := fun u t ↦ -density (p+1) u t)
    (Ioi_mem_nhds (show r/2 < r by linarith)) (Eventually.of_forall fun u ↦
      (hm p u).aestronglyMeasurable) hi (hm _ _).neg.aestronglyMeasurable
  have hbound : ∀ᵐ t ∂μ, ∀ u ∈ Ioi (r/2), ‖-density (p+1) u t‖ ≤ density (p+1) (r/2) t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    intro u hu
    have ht' := ht.1
    rw [norm_neg, density, density, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (div_le_div_of_nonneg_right (le_of_lt hu) ht'.le))) (by positivity)
  have hd : ∀ᵐ t ∂μ, ∀ u ∈ Ioi (r/2), HasDerivAt (fun x ↦ density p x t)
      (-density (p+1) u t) u := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht u _
    exact density_derivative p u ht.1
  have he := (h hbound hb hd).2
  rw [integral_neg] at he
  exact he

def quadratic (z : Point) := Kernel.radius z ^ 2 / 4

def dot (v : Point) : Point →L[ℝ] ℝ :=
  v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem dot_apply (v z : Point) : dot v z = v.1 * z.1 + v.2 * z.2 := rfl

theorem dot_norm (v : Point) : ‖dot v‖ ≤ |v.1| + |v.2| := by
  unfold dot
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _)
    (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ))
    (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ))

theorem quadratic_pos (hz : z ≠ 0) : 0 < quadratic z := by
  have h := Kernel.radius_pos hz
  unfold quadratic
  positivity

theorem quadratic_derivative (z : Point) :
    HasFDerivAt quadratic ((1/2 : ℝ) • dot z) z := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)
  have h := ((hx.pow 2).add (hy.pow 2)).mul_const ((4:ℝ)⁻¹)
  convert h using 1
  · funext y
    rw [quadratic, radius_sq, div_eq_mul_inv]
    rfl
  · apply ContinuousLinearMap.ext
    intro u
    simp [dot_apply]
    ring

theorem quadratic_norm (z : Point) : ‖(1/2 : ℝ) • dot z‖ ≤ Kernel.radius z := by
  have h := Kernel.norm_le_radius z
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at h
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith [dot_norm z, h.1, h.2]

theorem shortPlane_eq (α : ℝ) (v z : Point) :
    shortPlane α v z = -(8*π)⁻¹ * (dot v z * profile (1+α/2) (quadratic z)) := by
  rw [shortPlane, profile, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have ht' := ht.1
  rw [density, heatD, heat, quadratic, dot_apply,
    show -(1+α/2)-1 = -α/2-1-1 by ring, Real.rpow_sub_one ht'.ne',
    Real.rpow_sub_one ht'.ne',
    show Kernel.radius z ^ 2 / 4 / t = Kernel.radius z ^ 2 / (4*t) by ring]
  ring


theorem shortPlane_derivative (hα : 0 < α) (v : Point) (hz : z ≠ 0) :
    HasFDerivAt (shortPlane α v)
      (-(8*π)⁻¹ • (dot v z • ((-profile (1+α/2+1) (quadratic z)) • ((1/2:ℝ) • dot z)) +
        profile (1+α/2) (quadratic z) • dot v)) z := by
  have h := (profile_derivative (show 0 < 1+α/2 by positivity) (quadratic_pos hz)).comp_hasFDerivAt
    z (quadratic_derivative z)
  rw [show shortPlane α v = _ from funext (shortPlane_eq α v)]
  exact (((dot v).hasFDerivAt (x := z)).mul h).const_mul _

def factor (p : ℝ) : ℝ := 4 ^ p * Gamma p
def gradFactor (p : ℝ) : ℝ := (8*π)⁻¹ * (factor (p+1) + factor p)

theorem factor_pos (hp : 0 < p) : 0 < factor p := by unfold factor; positivity
theorem gradFactor_pos (hp : 0 < p) : 0 < gradFactor p := by
  have h := factor_pos hp
  have h' := factor_pos (show 0 < p+1 by positivity)
  unfold gradFactor
  positivity

theorem profile_quadratic_bound (h : p ≤ q) (hq : 0 < q) (hz : z ≠ 0) :
    ‖profile p (quadratic z)‖ ≤ factor q * Kernel.radius z ^ (-2*q) := by
  refine (profile_bound h hq (quadratic_pos hz)).trans_eq ?_
  rw [quadratic, Real.div_rpow (sq_nonneg _) (by norm_num),
    ← Real.rpow_natCast_mul (Kernel.radius_pos hz).le, Nat.cast_ofNat, show 2 * -q = -2*q by ring,
    Real.rpow_neg (show (0:ℝ) ≤ 4 by norm_num), div_inv_eq_mul, factor]
  ring

theorem shortPlane_gradient (hα : 0 < α) (hv : UnitDirection v) (h : 1+α/2 ≤ q)
    (hz : z ≠ 0) : ‖fderiv ℝ (shortPlane α v) z‖ ≤ gradFactor q * Kernel.radius z ^ (-2*q) := by
  have hq : 0 < q := by linarith
  have hr := Kernel.radius_pos hz
  have hv' : ‖dot v‖ ≤ 1 := (dot_norm v).trans hv
  have hvz : ‖dot v z‖ ≤ Kernel.radius z :=
    ((dot v).le_opNorm z).trans ((mul_le_of_le_one_left (norm_nonneg _) hv').trans
      (Kernel.norm_le_radius _))
  have h₀ := profile_quadratic_bound h hq hz
  have h₁ := profile_quadratic_bound (add_le_add_left h 1) (by linarith) hz
  rw [(shortPlane_derivative hα v hz).fderiv, norm_smul, norm_neg,
    Real.norm_of_nonneg (by positivity : 0 ≤ (8*π)⁻¹), gradFactor, mul_assoc, add_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
  · rw [norm_smul, norm_smul, norm_neg]
    refine (mul_le_mul hvz (mul_le_mul h₁ (quadratic_norm z) (norm_nonneg _)
      ((norm_nonneg _).trans h₁)) (by positivity) hr.le).trans_eq ?_
    have he : Kernel.radius z ^ (-2*(q+1)) * Kernel.radius z ^ 2 =
        Kernel.radius z ^ (-2*q) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr]
      congr 1
      push_cast
      ring
    rw [← he]
    ring
  · rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv').trans h₀


def imageGradient (j : Mode) := gradFactor 2 * ((π/24)^4)⁻¹ * (1 / Decay.weight j ^ 4)

theorem imageGradient_summable : Summable imageGradient := Decay.summable_plane.mul_left _

theorem imageGradient_nonneg (j : Mode) : 0 ≤ imageGradient j := by
  have h := gradFactor_pos (show (0:ℝ) < 2 by norm_num)
  unfold imageGradient
  positivity

private theorem image_lower (hz : ‖z‖ ≤ 3*π/2) {w : Point} (hw : w ∈ ball z (π/24))
    {j : Mode} (hj : j ≠ 0) : π/24 * Decay.weight j ≤ Kernel.radius (w+lattice j) := by
  have hd := (image_distance hz hj).trans (Kernel.radius_le _)
  have ht := norm_sub_le (w+lattice j) (w-z)
  rw [show w+lattice j - (w-z) = z+lattice j by abel] at ht
  rw [mem_ball,dist_eq_norm] at hw
  refine le_trans ?_ (Kernel.norm_le_radius _)
  nlinarith [Decay.one_le_weight j,Real.pi_pos]

private theorem image_derivative (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v)
    (hz : ‖z‖ ≤ 3*π/2) (j : Mode) (w : Point) (hw : w ∈ ball z (π/24)) :
    DifferentiableAt ℝ (fun y ↦ images α v y j) w ∧
    ‖fderiv ℝ (fun y ↦ images α v y j) w‖ ≤ imageGradient j := by
  by_cases hj : j = 0
  · simp [hj,images,imageGradient_nonneg]
  have hd := image_lower hz hw hj
  have hpos := Decay.weight_pos j
  have hp : 0 < π/24 * Decay.weight j := by positivity
  have hu : w+lattice j ≠ 0 := by
    intro h
    have h' := hp.trans_le hd
    simp [h,Kernel.radius] at h'
  simp only [images, hj, ite_false, differentiableAt_comp_add_right, fderiv_comp_add_right]
  refine ⟨(shortPlane_derivative hα v hu).differentiableAt,
    (shortPlane_gradient hα hv (show 1+α/2 ≤ 2 by linarith) hu).trans ?_⟩
  have hm := gradFactor_pos (show (0:ℝ) < 2 by norm_num)
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hp hd (by norm_num : -2*(2:ℝ) ≤ 0)) hm.le).trans_eq ?_
  rw [show -2*(2:ℝ) = -(↑(4:ℕ) : ℝ) by norm_num, Real.rpow_neg hp.le,
    Real.rpow_natCast, mul_pow, imageGradient]
  ring

private theorem short_eq_of_summable (hs : Summable (images α v z)) :
    short α v z = shortPlane α v z + ∑' j, images α v z j := by
  have he := (hasSum_ite_eq (0:Mode) (shortPlane α v z)).add hs.hasSum
  refine Eq.trans ?_ he.tsum_eq
  refine tsum_congr fun j ↦ ?_
  by_cases hj : j = 0
  · simp [hj, images, show lattice 0 = 0 by ext <;> simp [lattice]]
  simp [hj, images]

/-- The larger neighborhood in the translated sum permits differentiation
even at points on the boundary of the box in the kernel lemma. -/
theorem short_gradient (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v)
    (hz : ‖z‖ ≤ 3*π/2) (hne : z ≠ 0) :
    DifferentiableAt ℝ (short α v) z ∧
    ‖fderiv ℝ (short α v) z‖ ≤
      gradFactor (1+α/2) * Kernel.radius z ^ (-2-α) + ∑' j, imageGradient j := by
  let f := fun j (y : Point) ↦ images α v y j
  let f' := fun j ↦ fderiv ℝ (f j)
  have hd (j : Mode) (y : Point) (hy : y ∈ ball z (π/24)) : HasFDerivAt (f j) (f' j y) y :=
    (image_derivative hα h1 hv hz j y hy).1.hasFDerivAt
  have hb (j : Mode) (y : Point) (hy : y ∈ ball z (π/24)) : ‖f' j y‖ ≤ imageGradient j :=
    (image_derivative hα h1 hv hz j y hy).2
  have hs : Summable (fun j ↦ f j z) :=
    imageBound_summable.of_norm_bounded (images_bound h1 hv hz)
  have hz' : z ∈ ball z (π/24) := mem_ball_self (by positivity)
  have hconn := (convex_ball z (π/24)).isPreconnected
  have hh := hasFDerivAt_tsum_of_isPreconnected imageGradient_summable isOpen_ball hconn
    hd hb hz' hs hz'
  have he : short α v =ᶠ[𝓝 z] fun y ↦ shortPlane α v y + ∑' j, f j y := by
    filter_upwards [ball_mem_nhds z (show 0 < π/24 by positivity)] with y hy
    exact short_eq_of_summable (summable_of_summable_hasFDerivAt_of_isPreconnected
      imageGradient_summable isOpen_ball hconn hd hb hz' hs hy)
  have h₀ := (shortPlane_derivative hα v hne).differentiableAt.hasFDerivAt
  have h := (h₀.add hh).congr_of_eventuallyEq he
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_
    (tsum_of_norm_bounded imageGradient_summable.hasSum (fun j ↦ hb j z hz')))
  have h' := shortPlane_gradient hα hv le_rfl hne
  rwa [show -2*(1+α/2) = -2-α by ring] at h'


private theorem component_gradient (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Point, z ≠ 0 → ‖z‖ ≤ 3*π/2 →
      DifferentiableAt ℝ (component α v) z ∧
      ‖fderiv ℝ (component α v) z‖ ≤ C * Kernel.radius z ^ (-2-α) := by
  have hlong := (long_smooth hα h1 v).1
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Point) (3*π/2)).exists_bound_of_continuousOn
    (hlong.continuous_fderiv (by simp)).continuousOn
  let M := (∑' j, imageGradient j) + |B|
  let D := (3*π)^(-2-α)
  have hM : 0 ≤ M := add_nonneg (tsum_nonneg imageGradient_nonneg) (abs_nonneg _)
  have hD : 0 < D := by unfold D; positivity
  have hm := gradFactor_pos (show 0 < 1+α/2 by positivity)
  have hg : 0 < Gamma (1-α/2) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨(Gamma (1-α/2))⁻¹ * (gradFactor (1+α/2) + M/D), by positivity, fun z hne hz ↦ ?_⟩
  have hr := Kernel.radius_le z
  have hdz : D ≤ Kernel.radius z ^ (-2-α) :=
    Real.rpow_le_rpow_of_nonpos (Kernel.radius_pos hne) (by linarith) (by linarith)
  have hmz : M ≤ M / D * Kernel.radius z ^ (-2-α) := by
    exact (div_mul_cancel₀ M hD.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hdz (by positivity))
  obtain ⟨hs,hsb⟩ := short_gradient hα h1 hv hz hne
  have hl := (hlong.differentiable (by simp) z).hasFDerivAt
  have hd := (hs.hasFDerivAt.add hl).const_mul (Gamma (1-α/2))⁻¹
  refine ⟨hd.differentiableAt, ?_⟩
  have hlong' := (hB z (mem_closedBall_zero_iff.mpr hz)).trans (le_abs_self B)
  change ‖fderiv ℝ (fun y ↦ (Gamma (1-α/2))⁻¹ * (short α v + long α v) y) z‖ ≤ _
  rw [hd.fderiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg.le), mul_assoc, add_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
  have h := add_le_add hsb hlong'
  rw [add_assoc] at h
  exact h.trans (add_le_add le_rfl hmz)

/-- First derivative estimate including all off-center images. -/
theorem kernel_gradient (hα : 0 < α) (h1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Point, z ≠ 0 → ‖z‖ ≤ 3*π/2 →
      DifferentiableAt ℝ (kernel α) z ∧
      ‖fderiv ℝ (kernel α) z‖ ≤ C * Kernel.radius z ^ (-2-α) := by
  obtain ⟨C,hC,h₁⟩ := component_gradient hα h1 (show UnitDirection (0,-1) by simp [UnitDirection])
  obtain ⟨D,hD,h₂⟩ := component_gradient hα h1 (show UnitDirection (1,0) by simp [UnitDirection])
  refine ⟨max C D, lt_max_of_lt_left hC, fun z hne hz ↦ ?_⟩
  obtain ⟨hd₁,hb₁⟩ := h₁ z hne hz
  obtain ⟨hd₂,hb₂⟩ := h₂ z hne hz
  have hd := hd₁.hasFDerivAt.prodMk hd₂.hasFDerivAt
  refine ⟨hd.differentiableAt, ?_⟩
  have hr := Kernel.radius_pos hne
  unfold kernel
  rw [hd.fderiv, ContinuousLinearMap.opNorm_prod, Prod.norm_def,
    max_mul_of_nonneg _ _ (by positivity : 0 ≤ Kernel.radius z ^ (-2-α))]
  exact max_le_max hb₁ hb₂

/-- Lemma 6.2(d) with no hypotheses on the kernel. -/
theorem velocity_holder (hα : 0 < α) (h1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Field) (B : ℝ), AEStronglyMeasurable f (volume.restrict cell) →
      0 ≤ B → (∀ᵐ z ∂volume.restrict cell, ‖f z‖ ≤ B) → (∀ z, f (-z) = f z) → ∀ x : Point,
      TorusKernel.velocity (kernel α) f (-x) = -TorusKernel.velocity (kernel α) f x ∧
      ‖TorusKernel.velocity (kernel α) f x‖ ≤ C * B * Kernel.radius x ^ (1-α) := by
  obtain ⟨C,hC,hsize⟩ := kernel_size hα h1
  obtain ⟨D,hD,hgrad⟩ := kernel_gradient hα h1
  have hpos : 0 < max C D := lt_max_of_lt_left hC
  refine ⟨TorusKernel.holderConstant α (max C D), TorusKernel.holderConstant_pos hα h1 hpos,
    fun f B hf hB hbd he x ↦ ⟨TorusKernel.velocity_odd he (kernel_odd α) x, ?_⟩⟩
  refine TorusKernel.velocity_holder hα h1 (kernel_measurable hα h1)
    (kernel_periodic α) (kernel_odd α) hpos ?_ ?_ hf hB hbd he x
  · intro z _ hz
    exact (hsize z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Kernel.singular_nonneg _ _))
  · intro z hne hz
    have hr := Kernel.radius_pos hne
    obtain ⟨hd,h⟩ := hgrad z hne hz
    exact ⟨hd,h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end Gsqg.HeatGradient
