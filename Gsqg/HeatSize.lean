module

public import Gsqg.HeatVelocity

@[expose] public section

/-!
# Pointwise size of the periodic velocity kernel

Lemma 6.2(a,c). The central image costs the sharp power of the distance.
On the other images the upper endpoint t = 1 allows us to replace the
singular heat moment by a higher, summable one. This accounts for every
periodic copy throughout the box of radius 3π/2.
-/

noncomputable section
open MeasureTheory Set Real
open scoped Real
namespace Gsqg.HeatSize
open HeatKernel HeatBound HeatVelocity

variable {α p : ℝ} {v z : Point}

def moment (p : ℝ) := (4 * π)⁻¹ * (8^p * Gamma p)

theorem moment_pos (hp : 0 < p) : 0 < moment p := by
  unfold moment
  positivity

private theorem integrand_bound (hv : UnitDirection v) (hp : (1+α)/2 ≤ p)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (z : Point) :
    ‖t ^ (-α/2) * heatD t v z‖ ≤
      (4*π)⁻¹ * (t ^ (-p-1) * exp (-(Kernel.radius z ^ 2 / 8 / t))) := by
  have ht' := ht.1
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht'.le _)]
  refine (mul_le_mul_of_nonneg_left (heatD_le ht' hv z)
    (Real.rpow_nonneg ht'.le _)).trans ?_
  calc
    _ = (4*π)⁻¹ * (t ^ (-(1+α)/2-1) * exp (-(Kernel.radius z ^ 2 / 8 / t))) := by
      rw [heat, Real.sqrt_eq_rpow, Real.rpow_sub_one ht'.ne',
        show -(1+α)/2 = -α/2-1/2 by ring, Real.rpow_sub ht',
        show Kernel.radius z ^ 2 / 8 / t = Kernel.radius z ^ 2 / (4*(2*t)) by ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge ht' ht.2 (by linarith))
      (Real.exp_pos _).le) (by positivity)

/-- Varying p moves from the sharp local singularity to any required
summability power at infinity. The two uses below take p=(1+α)/2 and p=2. -/
theorem shortPlane_bound (hv : UnitDirection v) (hp : 0 < p) (ha : (1+α)/2 ≤ p)
    (hz : z ≠ 0) :
    ‖shortPlane α v z‖ ≤ moment p * Kernel.radius z ^ (-2*p) := by
  have hr := Kernel.radius_pos hz
  obtain ⟨hi,he⟩ := inverted_laplace hp (show 0 < Kernel.radius z ^ 2 / 8 by positivity)
  have hi' : IntegrableOn (fun t : ℝ ↦ (4*π)⁻¹ *
      (t ^ (-p-1) * exp (-(Kernel.radius z ^ 2 / 8 / t)))) (Ioi 0) := hi.const_mul _
  have hs : Ioc (0:ℝ) 1 ⊆ Ioi 0 := Ioc_subset_Ioi_self
  unfold shortPlane
  refine (norm_integral_le_of_norm_le (hi'.mono_set hs) ?_).trans ?_
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    exact integrand_bound hv ha ht z
  refine (setIntegral_mono_set hi' ?_ (.of_forall hs)).trans_eq ?_
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    change 0 ≤ (4*π)⁻¹ * (t ^ (-p-1) * exp (-(Kernel.radius z ^ 2 / 8 / t)))
    positivity
  rw [integral_const_mul, he, Real.div_rpow (sq_nonneg _) (by norm_num),
    ← Real.rpow_natCast_mul hr.le, Nat.cast_ofNat, show 2 * -p = -2*p by ring,
    Real.rpow_neg (show (0:ℝ) ≤ 8 by norm_num), div_inv_eq_mul, moment]
  ring

theorem image_distance (hz : ‖z‖ ≤ 3*π/2) {j : Mode} (hj : j ≠ 0) :
    (π/6) * Decay.weight j ≤ Kernel.radius (z+lattice j) := by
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
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ π/6)).trans ?_
  apply le_trans _ (Kernel.norm_le_radius _)
  nlinarith [Real.pi_pos]

def imageBound (j : Mode) : ℝ := moment 2 * ((π/6)^4)⁻¹ * (1/Decay.weight j ^ 4)

theorem imageBound_nonneg (j : Mode) : 0 ≤ imageBound j := by
  have h := moment_pos (show (0:ℝ) < 2 by norm_num)
  unfold imageBound
  positivity

theorem imageBound_summable : Summable imageBound :=
  Decay.summable_plane.mul_left _

theorem image_bound (h1 : α < 1) (hv : UnitDirection v)
    (hz : ‖z‖ ≤ 3*π/2) {j : Mode} (hj : j ≠ 0) :
    ‖shortPlane α v (z+lattice j)‖ ≤ imageBound j := by
  have hd := image_distance hz hj
  have hw := Decay.weight_pos j
  have hp : 0 < π/6 * Decay.weight j := by positivity
  have hu : z+lattice j ≠ 0 := by
    intro h
    have h' := hp.trans_le hd
    simp [h,Kernel.radius] at h'
  have hm := moment_pos (show (0:ℝ) < 2 by norm_num)
  refine (shortPlane_bound hv (show (0:ℝ) < 2 by norm_num) (by linarith) hu).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hp hd (by norm_num : -2*(2:ℝ) ≤ 0)) hm.le).trans_eq ?_
  rw [show -2*(2:ℝ) = -(↑(4:ℕ) : ℝ) by norm_num, Real.rpow_neg hp.le,
    Real.rpow_natCast, mul_pow, imageBound]
  ring


def images (α : ℝ) (v z : Point) (j : Mode) : ℝ :=
  if j = 0 then 0 else shortPlane α v (z+lattice j)

theorem images_bound (h1 : α < 1) (hv : UnitDirection v)
    (hz : ‖z‖ ≤ 3*π/2) (j : Mode) : ‖images α v z j‖ ≤ imageBound j := by
  unfold images
  split
  · rw [norm_zero]
    exact imageBound_nonneg _
  next hj => exact image_bound h1 hv hz hj

theorem short_eq (h1 : α < 1) (hv : UnitDirection v) (hz : ‖z‖ ≤ 3*π/2) :
    short α v z = shortPlane α v z + ∑' j, images α v z j := by
  have hs : Summable (images α v z) :=
    imageBound_summable.of_norm_bounded (images_bound h1 hv hz)
  have he := (hasSum_ite_eq (0:Mode) (shortPlane α v z)).add hs.hasSum
  refine Eq.trans ?_ he.tsum_eq
  refine tsum_congr fun j ↦ ?_
  by_cases hj : j = 0
  · simp [hj, images, show lattice 0 = 0 by ext <;> simp [lattice]]
  simp [hj, images]

theorem short_bound (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v)
    (hz : ‖z‖ ≤ 3*π/2) (hne : z ≠ 0) :
    ‖short α v z‖ ≤ moment ((1+α)/2) * Kernel.singular α z + ∑' j, imageBound j := by
  rw [short_eq h1 hv hz]
  refine (norm_add_le _ _).trans (add_le_add ?_
    (tsum_of_norm_bounded imageBound_summable.hasSum (images_bound h1 hv hz)))
  have h := shortPlane_bound hv (show 0 < (1+α)/2 by positivity) le_rfl hne
  rwa [show -2*((1+α)/2) = -1-α by ring] at h

private theorem component_bound (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Point, ‖z‖ ≤ 3*π/2 →
      ‖component α v z‖ ≤ C * Kernel.singular α z := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Point) (3*π/2)).exists_bound_of_continuousOn
    (long_smooth hα h1 v).1.continuous.continuousOn
  let M := (∑' j, imageBound j) + |B|
  let D := (3*π)^(-1-α)
  have hM : 0 ≤ M := add_nonneg (tsum_nonneg imageBound_nonneg) (abs_nonneg _)
  have hD : 0 < D := by unfold D; positivity
  have hm := moment_pos (show 0 < (1+α)/2 by positivity)
  have hg : 0 < Gamma (1-α/2) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨(Gamma (1-α/2))⁻¹ * (moment ((1+α)/2) + M/D), by positivity, fun z hz ↦ ?_⟩
  by_cases hne : z = 0
  · have he := component_odd α v 0
    rw [neg_zero] at he
    have he' : component α v 0 = 0 := by linarith
    rw [hne, he', norm_zero]
    exact mul_nonneg (by positivity) (Kernel.singular_nonneg _ _)
  have hr := Kernel.radius_le z
  have hdz : D ≤ Kernel.singular α z :=
    Real.rpow_le_rpow_of_nonpos (Kernel.radius_pos hne) (by linarith) (by linarith)
  have hmz : M ≤ M / D * Kernel.singular α z := by
    exact (div_mul_cancel₀ M hD.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hdz (by positivity))
  have hlong := (hB z (mem_closedBall_zero_iff.mpr hz)).trans (le_abs_self B)
  rw [component, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (Gamma (1-α/2))⁻¹),
    mul_assoc, add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_add_le _ _).trans ?_
  have h := add_le_add (short_bound hα h1 hv hz hne) hlong
  rw [add_assoc] at h
  exact h.trans (add_le_add le_rfl hmz)

theorem kernel_size (hα : 0 < α) (h1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Point, ‖z‖ ≤ 3*π/2 →
      ‖kernel α z‖ ≤ C * Kernel.singular α z := by
  obtain ⟨C,hC,h₁⟩ := component_bound hα h1 (show UnitDirection (0,-1) by simp [UnitDirection])
  obtain ⟨D,hD,h₂⟩ := component_bound hα h1 (show UnitDirection (1,0) by simp [UnitDirection])
  refine ⟨max C D, lt_max_of_lt_left hC, fun z hz ↦ ?_⟩
  rw [kernel, Prod.norm_def]
  exact max_le ((h₁ z hz).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (Kernel.singular_nonneg _ _))) ((h₂ z hz).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Kernel.singular_nonneg _ _)))

/-- Lemma 6.2(c) on the torus with the actual kernel. No hypotheses on the
kernel and no differentiability of the datum are required. -/
theorem velocity_bound (hα : 0 < α) (h1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Field) (B : ℝ), AEStronglyMeasurable f (volume.restrict cell) →
      0 ≤ B → (∀ᵐ z ∂volume.restrict cell, ‖f z‖ ≤ B) → ∀ x : Point,
      ‖TorusKernel.velocity (kernel α) f x‖ ≤
        C * (B ^ ((1+α)/2) * (∫ z in cell, ‖f z‖) ^ ((1-α)/2)) := by
  obtain ⟨C,hC,hsize⟩ := kernel_size hα h1
  have hd : 0 < 1-α := by linarith
  refine ⟨9 * C * (8 / (1-α) + 1), by positivity, fun f B hf hB hbd x ↦ ?_⟩
  refine (TorusKernel.velocity_bound hα h1 (kernel_measurable hα h1)
    (kernel_periodic α) hC.le ?_ hf hB hbd x).2
  intro z hz
  rw [TorusKernel.cell_eq, mem_closedBall_zero_iff] at hz
  exact hsize z (by linarith [pi_pos])

end Gsqg.HeatSize
