module

public import Gsqg.Plane.Seed.KernelComparison
public import Gsqg.Plane.Seed.KernelCutoff

/-!
# Gradient comparison at the material centre

Both Jacobians are paired with a defect from the same plateau value.
The difference of the defects retains the horizontal layer support.
The error from removing the kernel cutoff is estimated independently
of the layer width by the integrable derivative tail.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace Gsqg.Plane.Seed.SlabKernel

open Kernel (radius singular norm_le_radius)
open GevreyBump (ρ)
open LevelVelocity (Kd)
open MatrixContinuity (region)

variable {α C σ B d δ : ℝ} {q W : Field}

def moment (α σ : ℝ) (q : Field) (z : Point) : Point →L[ℝ] Point :=
  (q z - 1) • fderiv ℝ (J α σ) (-z)

theorem defect (hq : ∀ z, q z ∈ Icc (0:ℝ) 1) (z : Point) : ‖q z - 1‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [(hq z).1],by linarith [(hq z).2]⟩

theorem small_plateau (hW : ∀ z : Point, |z.2| ≤ 17/20 → W z = 1)
    (z : Point) (hz : ‖z‖ ≤ 1/8) : W z = 1 :=
  hW z ((norm_snd_le z).trans (hz.trans (by norm_num)))

theorem Bounds.integrable_defect (h : Bounds α C) (ha : 0 < α)
    (hc : Measurable q) (hq : ∀ z, q z ∈ Icc (0:ℝ) 1)
    (hp : ∀ z : Point, ‖z‖ ≤ 1/8 → q z = 1)
    (hσ : 0 ≤ σ) : Integrable (moment α σ q) := by
  have hm : Measurable (moment α σ q) :=
    (hc.sub measurable_const).smul
      ((measurable_fderiv ℝ (J α σ)).comp measurable_neg)
  have hi := (Kernel.tail_integral ha (by norm_num : (0:ℝ) < 1/8)).1.const_mul C
  refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  by_cases hz : ‖z‖ ≤ 1/8
  · rw [moment,hp z hz,sub_self,zero_smul,norm_zero]
    exact mul_nonneg h.pos.le (Kernel.tail_nonneg ..)
  · have hn : 0 < ‖z‖ := by linarith
    rw [moment,norm_smul,Kernel.tail,indicator_of_mem (show ‖z‖ ∈ Ioi (1/8:ℝ)
      from lt_of_not_ge hz)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (defect hq z)).trans
      ((h.grad σ hσ _ (neg_ne_zero.mpr (norm_pos_iff.mp hn))).trans ?_)
    rw [radius_neg]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hn (norm_le_radius z) (by linarith)) h.pos.le

theorem Bounds.integrable_moment (h : Bounds α C) (ha : 0 < α)
    (hq : Layer B q) (hp : ∀ z : Point, ‖z‖ ≤ 1/8 → q z = 1)
    (hσ : 0 ≤ σ) : Integrable (moment α σ q) :=
  h.integrable_defect ha hq.continuous.measurable hq.range hp hσ

theorem finite (hu : α < 1) (hd : 0 < d) (hW : Layer B W)
    (hp : ∀ z : Point, |z.2| ≤ 17/20 → W z = 1) :
    fderiv ℝ (Kd ρ α d W) 0 = ∫ z, moment α d⁻¹ W z := by
  obtain ⟨_,_,hk⟩ := MatrixContinuity.potential_cutoff
    (GevreyBump.cutoff.smooth.of_le (by simp)) GevreyBump.cutoff.support
    (HeatKernel.coefficient α) α
  have hh := MatrixContinuity.velocity_hasFDerivAt (hk d hd) hu hW.continuous hW.range hp
  rw [LevelVelocity.Kd_matrix,LevelVelocity.Gd,hh.fderiv,LevelVelocity.kernel_eq]
  change (∫ z in region d, moment α d⁻¹ W z) = _
  refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => ?_)
  by_cases hy : |z.2| ≤ 17/20
  · rw [moment,hp z hy,sub_self,zero_smul]
  · have hf : z ∉ closedBall 0 (d+1) := fun hx => hz ⟨hx,le_of_not_ge hy⟩
    rw [mem_closedBall_zero_iff,not_le] at hf
    have hm : J α d⁻¹ =ᶠ[𝓝 (-z)] 0 :=
      Kernel.velocity_support _ _ (fun t ht => GevreyBump.cutoff.support t ht.le) _ _
        (by rw [norm_neg,inv_mul_eq_div,lt_div_iff₀ hd,one_mul]; linarith)
    rw [moment,hm.fderiv_eq,fderiv_zero,Pi.zero_apply,smul_zero]

theorem Bounds.moment_point (h : Bounds α C) (hδ : 0 ≤ δ)
    (hq : ∀ z : Point, B ≤ |z.2| → q z = 0)
    (hW : ∀ z : Point, B ≤ |z.2| → W z = 0) (he : Close δ q W)
    (hp : ∀ z : Point, ‖z‖ ≤ 1/8 → q z = 1)
    (hw : ∀ z : Point, ‖z‖ ≤ 1/8 → W z = 1) (z : Point) :
    ‖moment α 0 q z - moment α 0 W z‖ ≤ (9*C*δ) * weight α B 0 z := by
  have hc := h.pos
  have hn := mul_nonneg (show 0 ≤ 9*C*δ by positivity) (weight_nonneg α B 0 z)
  have hs : moment α 0 q z - moment α 0 W z = (q z-W z) • fderiv ℝ (J α 0) (-z) := by
    apply ContinuousLinearMap.ext
    intro u
    change (q z - 1) • (fderiv ℝ (J α 0) (-z) u) - (W z - 1) • (fderiv ℝ (J α 0) (-z) u) =
      (q z-W z) • (fderiv ℝ (J α 0) (-z) u)
    rw [← sub_smul,sub_sub_sub_cancel_right]
  rw [hs]
  by_cases hy : |z.2| ≤ B
  case neg =>
    rw [hq z (le_of_not_ge hy),hW z (le_of_not_ge hy),
      sub_self,zero_smul,norm_zero]
    exact hn
  by_cases hz : ‖z‖ ≤ 1/8
  · rw [hp z hz,hw z hz,sub_self,zero_smul,norm_zero]
    exact hn
  have hz' : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hr : 1 + ‖z‖ ≤ 9 * radius (-z) := by rw [radius_neg]; linarith [norm_le_radius z]
  rw [norm_smul,Real.norm_eq_abs,weight_eq α 0 hy,zero_sub,← radius_factor α (neg_ne_zero.mpr hz')]
  refine (mul_le_mul ((he z).trans (mul_le_mul_of_nonneg_left hr hδ))
    (h.grad _ le_rfl _ (neg_ne_zero.mpr hz')) (norm_nonneg _)
    (mul_nonneg hδ ((by positivity : 0 ≤ 1+‖z‖).trans hr))).trans_eq ?_
  ring

theorem Bounds.defect_difference (h : Bounds α C) (ha : 0 < α) (hu : α < 1)
    (hB : 0 < B) (hδ : 0 ≤ δ)
    (hq : ∀ z : Point, B ≤ |z.2| → q z = 0)
    (hW : ∀ z : Point, B ≤ |z.2| → W z = 0)
    (hqi : Integrable (moment α 0 q)) (hWi : Integrable (moment α 0 W))
    (he : Close δ q W)
    (hp : ∀ z : Point, ‖z‖ ≤ 1/8 → q z = 1)
    (hw : ∀ z : Point, ‖z‖ ≤ 1/8 → W z = 1) :
    ‖(∫ z, moment α 0 q z) - ∫ z, moment α 0 W z‖ ≤ 9*C*mass α*B^(1-α)*δ := by
  have hc := h.pos
  obtain ⟨hi,hb⟩ := translated_mass ha hu hB 0
  rw [← integral_sub hqi hWi]
  refine (norm_integral_le_of_norm_le (hi.const_mul (9*C*δ))
    (ae_of_all _ (h.moment_point hδ hq hW he hp hw))).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

theorem Bounds.moment_difference (h : Bounds α C) (ha : 0 < α) (hu : α < 1)
    (hB : 1 ≤ B) (hδ : 0 ≤ δ) (hq : Layer B q) (hW : Layer B W) (he : Close δ q W)
    (hp : ∀ z : Point, ‖z‖ ≤ 1/8 → q z = 1)
    (hw : ∀ z : Point, ‖z‖ ≤ 1/8 → W z = 1) :
    ‖(∫ z, moment α 0 q z) - ∫ z, moment α 0 W z‖ ≤ 9*C*mass α*B*δ := by
  have hc := h.pos
  have hm := mass_pos ha hu
  exact (h.defect_difference ha hu (zero_lt_one.trans_le hB) hδ hq.support hW.support
    (h.integrable_moment ha hq hp le_rfl) (h.integrable_moment ha hW hw le_rfl) he hp hw).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (power_width ha hB)
      (by positivity)) hδ)

theorem Bounds.moment_limit (h : Bounds α C) (ha : 0 < α) (hu : α < 1)
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ d : ℝ in atTop, ∀ {B : ℝ} {W : Field}, Layer B W →
    (∀ z : Point, |z.2| ≤ 17/20 → W z = 1) →
    ‖(∫ z, moment α 0 W z) - fderiv ℝ (Kd ρ α d W) 0‖ ≤ ε := by
  obtain ⟨H,hH,hsmall⟩ := radius_for_error ((2*C)*(8/α)) ha he
  filter_upwards [eventually_ge_atTop (4*H)] with d hd B W hW hp
  have hd' : 0 < d := by linarith
  have hi := fun σ hσ => h.integrable_moment ha hW (small_plateau hp) (σ := σ) hσ
  rw [finite hu hd' hW hp,← integral_sub (hi _ le_rfl) (hi _ (inv_pos.mpr hd').le)]
  obtain ⟨ht,hm⟩ := Kernel.tail_integral ha hH
  have hb (z : Point) : ‖moment α 0 W z - moment α d⁻¹ W z‖ ≤ (2*C) * Kernel.tail α H z := by
    have hs : moment α 0 W z - moment α d⁻¹ W z =
        (W z-1) • (fderiv ℝ (J α 0) (-z) - fderiv ℝ (J α d⁻¹) (-z)) := by
      apply ContinuousLinearMap.ext
      intro u
      change (W z-1) • (fderiv ℝ (J α 0) (-z) u) - (W z-1) • (fderiv ℝ (J α d⁻¹) (-z) u) =
        (W z-1) • (fderiv ℝ (J α 0) (-z) u - fderiv ℝ (J α d⁻¹) (-z) u)
      rw [smul_sub]
    rw [hs,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (defect hW.range z)).trans (h.grad_cut_point ha hH hd z)
  refine (norm_integral_le_of_norm_le (ht.const_mul (2*C)) (ae_of_all _ hb)).trans ?_
  rw [integral_const_mul,hm,← mul_assoc]
  exact hsmall

end Gsqg.Plane.Seed.SlabKernel
