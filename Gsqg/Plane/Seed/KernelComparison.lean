module

public import Gsqg.Plane.Seed.KernelBounds

/-!
# A weighted estimate for velocity differences on a layer

At large horizontal distance each kernel separately loses the linear
weight. The velocity at the origin is zero by symmetry, so we can use
the difference of the two kernels before taking absolute values.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace Gsqg.Plane.Seed.SlabKernel

open Kernel (radius singular norm_le_radius)

variable {α C B δ : ℝ} {q W : Field}

def farCost (α C : ℝ) := C * (1 / 4 : ℝ) ^ (-2 - α)

theorem farCost_nonneg (α : ℝ) (hC : 0 ≤ C) : 0 ≤ farCost α C := by
  unfold farCost
  positivity

theorem radius_neg (z : Point) : radius (-z) = radius z := by
  simp [Kernel.radius]

theorem radius_factor (α : ℝ) {z : Point} (hz : z ≠ 0) :
    radius z * radius z ^ (-2-α) = singular α z := by
  unfold singular
  calc
    _ = radius z ^ (1:ℝ) * radius z ^ (-2-α) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add (Kernel.radius_pos hz),show 1 + (-2-α) = -1-α by ring]

theorem Bounds.far (h : Bounds α C) (ha : 0 < α)
    {x z : Point} (hz : 2 * (1 + ‖x‖) ≤ ‖z‖) :
    (1 + ‖z‖) * ‖J α 0 (x-z) - J α 0 (-z)‖ ≤
      2 * farCost α C * ‖x‖ * singular α (-z) := by
  have hp : 0 < ‖z‖ := by linarith [norm_nonneg x]
  have hz' := norm_pos_iff.mp hp
  have hr := Kernel.radius_pos hz'
  have hd (w : Point) (hw : w ∈ closedBall (-z) ‖x‖) :
      radius z / 4 ≤ radius w ∧ w ≠ 0 := by
    rw [mem_closedBall,dist_eq_norm] at hw
    have hw' := abs_le.mp ((abs_norm_sub_norm_le w (-z)).trans hw)
    rw [norm_neg] at hw'
    exact ⟨by linarith [Kernel.radius_le z,norm_le_radius w],
      norm_pos_iff.mp (by linarith)⟩
  have hg (w : Point) (hw : w ∈ closedBall (-z) ‖x‖) :
      ‖fderiv ℝ (J α 0) w‖ ≤ C * (radius z / 4) ^ (-2-α) := by
    exact (h.grad 0 le_rfl w (hd w hw).2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (hd w hw).1 (by linarith)) h.pos.le)
  have hm : x-z ∈ closedBall (-z) ‖x‖ := by
    rw [mem_closedBall,dist_eq_norm,show x-z - -z = x by abel]
  have hv := (convex_closedBall (-z) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => ((smooth α 0).contDiffAt (isOpen_compl_singleton.mem_nhds
      (hd w hw).2)).differentiableAt one_ne_zero) hg (mem_closedBall_self (norm_nonneg _)) hm
  rw [show x-z - -z = x by abel] at hv
  refine (mul_le_mul (show 1+‖z‖ ≤ 2 * radius z by linarith [norm_le_radius z,norm_nonneg x])
    hv (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show radius z / 4 = 1/4 * radius z by ring,Real.mul_rpow (by norm_num) hr.le,
    show singular α (-z) = singular α z by rw [singular,singular,radius_neg],
    ← radius_factor α hz']
  unfold farCost
  ring

def loss (α C : ℝ) := 3*C + 2*farCost α C

theorem loss_pos (α : ℝ) (hC : 0 < C) : 0 < loss α C :=
  add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg zero_le_two (farCost_nonneg α hC.le))

theorem Bounds.point (h : Bounds α C) (ha : 0 < α) (x z : Point) :
    (1 + ‖z‖) * ‖J α 0 (x-z) - J α 0 (-z)‖ ≤
      loss α C * (1 + ‖x‖) * (singular α (x-z) + singular α (-z)) := by
  have hs := Kernel.singular_nonneg α (x-z)
  have ht := Kernel.singular_nonneg α (-z)
  have hc := h.pos
  have hf := farCost_nonneg α hc.le
  rcases le_total (1+‖z‖) (3*(1+‖x‖)) with hz|hz
  · have hu := (norm_sub_le (J α 0 (x-z)) (J α 0 (-z))).trans
      (add_le_add (h.size _ le_rfl _) (h.size _ le_rfl _))
    refine (mul_le_mul hz hu (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ = 3*C * (1 + ‖x‖) * (singular α (x-z) + singular α (-z)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
        (by positivity)
  · have hh : 2 * (1+‖x‖) ≤ ‖z‖ := by linarith [norm_nonneg x]
    refine (h.far ha hh).trans (mul_le_mul ?_ (le_add_of_nonneg_left hs) ht ?_)
    · exact mul_le_mul (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_left zero_le_one)
        (norm_nonneg _) (loss_pos α hc).le
    · exact mul_nonneg (loss_pos α hc).le (by positivity)

theorem centred (α : ℝ) (hq : Layer B q) :
    Kernel.convolve (J α 0) q 0 = 0 := by
  apply zero_of_odd
  unfold Kernel.convolve
  have h := integral_neg_eq_self (fun z => q (0-z) • J α 0 z) volume
  refine h.symm.trans ?_
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [zero_sub,neg_neg,hq.even,odd,smul_neg]

theorem Bounds.difference (h : Bounds α C) (ha : 0 < α) (hu : α < 1)
    (hB : 1 ≤ B) (hq : Layer B q) (hW : Layer B W) (x : Point) :
    Kernel.convolve (J α 0) q x - Kernel.convolve (J α 0) W x =
      ∫ z, (q z-W z) • (J α 0 (x-z) - J α 0 (-z)) := by
  have hi (y : Point) :
      Integrable (fun z => (q z-W z) • J α 0 (y-z)) := by
    simp_rw [sub_smul]
    exact (h.integral ha hu hB hq le_rfl y).1.sub (h.integral ha hu hB hW le_rfl y).1
  have hv (y : Point) :
      Kernel.convolve (J α 0) q y - Kernel.convolve (J α 0) W y =
        ∫ z, (q z-W z) • J α 0 (y-z) := by
    simp_rw [Kernel.convolve_eq,sub_smul]
    exact (integral_sub (h.integral ha hu hB hq le_rfl y).1
      (h.integral ha hu hB hW le_rfl y).1).symm
  have h0 := hv 0
  rw [centred α hq,centred α hW,sub_zero] at h0
  rw [hv x,← sub_zero (∫ z, (q z-W z) • J α 0 (x-z)),h0,← integral_sub (hi x) (hi 0)]
  simp only [smul_sub,zero_sub]

/-- The integral of the increment permits signed input with linear growth.
No symmetry or horizontal integrability is required. -/
theorem Bounds.increment (h : Bounds α C) (ha : 0 < α) (hu : α < 1)
    (hB : 0 < B) (hδ : 0 ≤ δ) (hm : Measurable q)
    (hs : ∀ z : Point, B ≤ |z.2| → q z = 0)
    (he : ∀ z, |q z| ≤ δ * (1+‖z‖)) (x : Point) :
    Integrable (fun z => q z • (J α 0 (x-z) - J α 0 (-z))) ∧
    ‖∫ z, q z • (J α 0 (x-z) - J α 0 (-z))‖ ≤
      (2 * loss α C * mass α) * B ^ (1-α) * δ * (1+‖x‖) := by
  let D := δ * (loss α C * (1 + ‖x‖))
  have hD : 0 ≤ D := mul_nonneg hδ (mul_nonneg (loss_pos α h.pos).le (by positivity))
  obtain ⟨hi,hx⟩ := translated_mass ha hu hB x
  obtain ⟨hj,h0⟩ := translated_mass ha hu hB 0
  have hb (z : Point) : ‖q z • (J α 0 (x-z)-J α 0 (-z))‖ ≤
      D * (weight α B x z + weight α B 0 z) := by
    by_cases hz : |z.2| ≤ B
    · rw [norm_smul,Real.norm_eq_abs,weight_eq α x hz,weight_eq α 0 hz,zero_sub]
      refine (mul_le_mul_of_nonneg_right (he z) (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      unfold D
      rw [mul_assoc δ]
      exact mul_le_mul_of_nonneg_left (h.point ha x z) hδ
    · rw [hs z (le_of_not_ge hz),zero_smul,norm_zero]
      exact mul_nonneg hD (add_nonneg (weight_nonneg ..) (weight_nonneg ..))
  have hm' : Measurable (fun z => q z • (J α 0 (x-z) - J α 0 (-z))) :=
    hm.smul (((measurable _ _).comp (measurable_const.sub measurable_id)).sub
      ((measurable _ _).comp measurable_neg))
  have hk := (hi.add hj).const_mul D
  refine ⟨hk.mono' hm'.aestronglyMeasurable (ae_of_all _ hb),
    (norm_integral_le_of_norm_le hk (ae_of_all _ hb)).trans ?_⟩
  rw [integral_const_mul,integral_add' hi hj]
  exact (mul_le_mul_of_nonneg_left (add_le_add hx h0) hD).trans_eq (by unfold D; ring)

theorem Bounds.weighted (h : Bounds α C) (ha : 0 < α) (hu : α < 1)
    (hB : 1 ≤ B) (hδ : 0 ≤ δ) (hq : Layer B q) (hW : Layer B W)
    (he : Close δ q W) (x : Point) :
    ‖Kernel.convolve (J α 0) q x - Kernel.convolve (J α 0) W x‖ ≤
      (2 * loss α C * mass α) * B * δ * (1 + ‖x‖) := by
  rw [h.difference ha hu hB hq hW]
  have hs (z : Point) (hz : B ≤ |z.2|) : q z-W z = 0 := by
    rw [hq.support z hz,hW.support z hz,sub_zero]
  refine (h.increment ha hu (zero_lt_one.trans_le hB) hδ
    (hq.continuous.measurable.sub hW.continuous.measurable) hs he x).2.trans ?_
  have hl := loss_pos α h.pos
  have hm := mass_pos ha hu
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (power_width ha hB) (by positivity)) hδ) (by positivity)

end Gsqg.Plane.Seed.SlabKernel
