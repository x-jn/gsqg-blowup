module

public import Gsqg.SpreadPhysical
public import Gsqg.Plane.Recovery.Kernel
public import Gsqg.GevreyBump

@[expose] public section

/-!
# Plane kernel estimates for vertical spreading

Both evaluations of the velocity are integrated over the same near square.
On its complement the kernel difference gains one power of distance. This
form of the estimate applies to a compactly supported tracer of either sign
and does not use a symmetry of the tracer.
-/

noncomputable section
open MeasureTheory Set Real Metric
open scoped Real
namespace Gsqg.Plane.Recovery.SpreadKernel

open Gsqg.Spread Gsqg.HeatAnalytic

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {α r R C D : ℝ} {x z : Point} {f : Field} {U : Set Point}

private structure Bounds (α C : ℝ) : Prop where
  pos : 0 < C
  meas : Measurable (plane α)
  size : ∀ y, ‖plane α y‖ ≤ C * Kernel.singular α y
  grad : ∀ y, y ≠ 0 → DifferentiableAt ℝ (plane α) y ∧
    ‖fderiv ℝ (plane α) y‖ ≤ C * Kernel.radius y ^ (-2-α)

private theorem bounds (α : ℝ) : ∃ C, Bounds α C := by
  have hρ : ContDiff ℝ 2 GevreyBump.ρ := GevreyBump.cutoff.smooth.of_le (by simp)
  obtain ⟨C,hC,h⟩ := Kernel.velocity_bounds α (HeatKernel.coefficient α) hρ
    (fun r hr => GevreyBump.cutoff.support r hr.le)
  have he := plane_potential α (GevreyBump.cutoff.plateau 0 (by norm_num))
  refine ⟨C,hC,?_,?_,?_⟩
  · rw [he]
    exact Kernel.velocity_measurable _ _ hρ _
  · intro y
    by_cases hy : y = 0
    · have h0 : plane α 0 = 0 := by
        rw [← pointKernel_eq,Local.pointKernel_eq]
        simp
      rw [hy, h0, norm_zero]
      exact mul_nonneg hC.le (Kernel.singular_nonneg _ _)
    rw [he]
    exact (h 0 le_rfl y hy).1
  · intro y hy
    rw [he]
    exact ⟨((Kernel.velocity_contDiffOn _ _ hρ 0).differentiableOn (by simp)).differentiableAt
      (isOpen_compl_singleton.mem_nhds hy), (h 0 le_rfl y hy).2⟩

private def packet (α : ℝ) (f : Field) (x z : Point) := f z • plane α (x-z)

private theorem packet_measurable (h : Bounds α C) (hf : Measurable f) (x : Point) :
    Measurable (packet α f x) :=
  hf.smul (h.meas.comp (measurable_const.sub measurable_id))

private theorem packet_bound (h : Bounds α C) (hb : ∀ y, |f y| ≤ 1) (x z : Point) :
    ‖packet α f x z‖ ≤ C * Kernel.singular α (x-z) := by
  rw [packet,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (h.size _)

/-- A strip centered on the horizontal axis need not be centered on the
observation point. The plane strip integral is uniform in this offset. -/
private theorem near_bound (ha : 0 < α) (hu : α < 1) (h : Bounds α C) (hr : 0 ≤ r)
    (hb : ∀ y, |f y| ≤ 1) (hU : 0 ∈ U) (hs : ∀ z, f z ≠ 0 → z ∈ U) (x : Point) :
    ‖∫ z in closedBall (0 : Point) (4*r), packet α f x z‖ ≤
      C * (8 / (1-α) + 4 * (1 + 1/α)) * height U (4*r) ^ (1-α) := by
  let b := height U (4*r)
  have hbnd (z : Point) (hz : z ∈ closedBall (0 : Point) (4*r)) (hz' : f z ≠ 0) :
      |z.2| ≤ b := SpreadPhysical.height_bound hU (hs z hz') (mem_closedBall_zero_iff.mp hz)
  by_cases hp : 0 < b
  · let A := {w : Point | |w.2 - x.2| ≤ b}
    have hm : MeasurableSet A :=
      measurableSet_le (continuous_snd.sub continuous_const).abs.measurable measurable_const
    let G := A.indicator (Kernel.singular α)
    obtain ⟨hg,hgb⟩ := Kernel.strip_mass ha hu hp x.2
    have hi : Integrable G := (integrable_indicator_iff hm).mpr hg
    have hin := (hi.comp_sub_left x).const_mul C
    have hnn (w : Point) : 0 ≤ G w := indicator_nonneg (fun _ _ => Kernel.singular_nonneg _ _) _
    have hmajor : ∀ᵐ z ∂volume.restrict (closedBall (0:Point) (4*r)),
        ‖packet α f x z‖ ≤ C * G (x-z) := by
      filter_upwards [self_mem_ae_restrict measurableSet_closedBall] with z hz
      by_cases hzero : f z = 0
      · rw [packet,hzero,zero_smul,norm_zero]
        exact mul_nonneg h.pos.le (hnn _)
      have hmem : x-z ∈ A := by
        change |x.2 - z.2 - x.2| ≤ b
        rw [show x.2 - z.2 - x.2 = -z.2 by ring, abs_neg]
        exact hbnd z hz hzero
      rw [show G (x-z) = _ from indicator_of_mem hmem (Kernel.singular α)]
      exact packet_bound h hb x z
    refine (norm_integral_le_of_norm_le hin.integrableOn hmajor).trans
      ((setIntegral_le_integral hin (.of_forall (fun z =>
        mul_nonneg h.pos.le (hnn (x-z))))).trans ?_)
    rw [integral_const_mul, integral_sub_left_eq_self]
    unfold G
    rw [integral_indicator hm, mul_assoc C]
    exact mul_le_mul_of_nonneg_left hgb h.pos.le
  · have hzero : ∀ᵐ z ∂volume.restrict (closedBall (0:Point) (4*r)), packet α f x z = 0 := by
      have hne : ∀ᵐ z : Point, z.2 ≠ 0 :=
        Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0)
      filter_upwards [self_mem_ae_restrict measurableSet_closedBall, ae_restrict_of_ae hne] with z hz hn
      have he : f z = 0 := by
        by_contra h'
        exact hp ((abs_pos.mpr hn).trans_le (hbnd z hz h'))
      rw [packet, he, zero_smul]
    rw [integral_eq_zero_of_ae hzero, norm_zero]
    have hy := (height_spec hU (by positivity : 0 ≤ 4*r)).2.1
    have hC := h.pos
    have := sub_pos.mpr hu
    positivity

private theorem far_difference (ha : 0 < α) (h : Bounds α C)
    (hx : ‖x‖ ≤ r) (hz : 4*r < ‖z‖) :
    ‖plane α (x-z) - plane α (-z)‖ ≤ C * (1/2 : ℝ) ^ (-2-α) * r * ‖z‖ ^ (-2-α) := by
  have hr := (norm_nonneg _).trans hx
  have hz0 : 0 < ‖z‖/2 := by linarith
  let A := closedBall (-z) r
  have hd (w : Point) (hw : w ∈ A) :
      DifferentiableAt ℝ (plane α) w ∧
      ‖fderiv ℝ (plane α) w‖ ≤ C * (‖z‖/2) ^ (-2-α) := by
    have hdist := mem_closedBall.mp hw
    rw [dist_eq_norm] at hdist
    have hp := (norm_sub_norm_le (-z) w).trans_eq (norm_sub_rev _ _)
    rw [norm_neg] at hp
    have hlo : ‖z‖/2 ≤ ‖w‖ := by linarith
    obtain ⟨hg,hb⟩ := h.grad w (norm_pos_iff.mp (hz0.trans_le hlo))
    exact ⟨hg,hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hz0
      (hlo.trans (Kernel.norm_le_radius w)) (by linarith)) h.pos.le)⟩
  have hx' : x-z ∈ A := by
    rw [show A = closedBall (-z) r from rfl, mem_closedBall, dist_eq_norm,
      sub_neg_eq_add, sub_add_cancel]
    exact hx
  have hm := (convex_closedBall (-z) r).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (hd w hw).1) (fun w hw => (hd w hw).2) (mem_closedBall_self hr) hx'
  rw [sub_neg_eq_add, sub_add_cancel] at hm
  refine (hm.trans (mul_le_mul_of_nonneg_left hx
    (mul_nonneg h.pos.le (Real.rpow_nonneg hz0.le _)))).trans_eq ?_
  rw [show ‖z‖/2 = 1/2 * ‖z‖ by ring, Real.mul_rpow (by norm_num) (norm_nonneg _)]
  ring

private def outer (α : ℝ) (f : Field) (x : Point) (r : ℝ) :=
  (closedBall (0 : Point) (4*r))ᶜ.indicator
    (fun z => packet α f x z - packet α f 0 z)

private theorem outer_bound (ha : 0 < α) (h : Bounds α C)
    (hb : ∀ y, |f y| ≤ 1) (hx : ‖x‖ ≤ r)
    (hU : 0 ∈ U) (hs : ∀ z, f z ≠ 0 → z ∈ U)
    (hc : C * (1/2 : ℝ) ^ (-2-α) ≤ D) (z : Point)
    (hz : outer α f x r z ≠ 0) :
    4*r ≤ ‖z‖ ∧ ‖outer α f x r z‖ ≤ D*r*‖z‖^(-2-α) ∧
    ∀ a, ‖z‖ ≤ a → a ≤ R → |z.2| ≤ height U a := by
  have hmem : z ∈ (closedBall (0 : Point) (4*r))ᶜ := by
    by_contra h'
    exact hz (indicator_of_notMem h' _)
  rw [outer, indicator_of_mem hmem, packet, packet, ← smul_sub, zero_sub] at hz ⊢
  have hz' : f z ≠ 0 := by
    intro h0
    exact hz (by rw [h0,zero_smul])
  have hl : 4*r < ‖z‖ := lt_of_not_ge (fun hu => hmem (mem_closedBall_zero_iff.mpr hu))
  refine ⟨hl.le, ?_, fun a ha _ => SpreadPhysical.height_bound hU (hs z hz') ha⟩
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans ((far_difference ha h hx hl).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc ((norm_nonneg _).trans hx)) (by positivity)

/-- A single coefficient covers every compact tracer, radius and time.
When the near square exceeds the final radius, we use the global
Hölder bound. -/
def Control (α D : ℝ) : Prop :=
  ∀ {r R H v : ℝ} {x : Point} {f : Field} {U : Set Point},
    0 ≤ H → ‖x‖ ≤ r → Continuous f → HasCompactSupport f → (∀ y, |f y| ≤ 1) →
    0 ∈ U → (∀ z, f z ≠ 0 → z ∈ U) →
    |v| ≤ 1 + 2*H * ‖Local.K α f x - Local.K α f 0‖ →
    velocityControl α H D r R (height U) v

theorem control (ha : 0 < α) (hu : α < 1) :
    ∃ D, 0 < D ∧ Control α D := by
  obtain ⟨L,hL,hh⟩ := K_holder ha hu
  obtain ⟨C,h⟩ := bounds α
  let D₁ := C * (8 / (1-α) + 4 * (1 + 1/α))
  let D₂ := C * (1/2 : ℝ) ^ (-2-α)
  let D := max (2*D₁) (max D₂ L)
  have hd₁ : 2*D₁ ≤ D := le_max_left _ _
  have hd₂ : D₂ ≤ D := le_max_of_le_right (le_max_left _ _)
  have hd₃ : L ≤ D := le_max_of_le_right (le_max_right _ _)
  refine ⟨D,hL.trans_le hd₃,?_⟩
  intro r R H v x f U hH hx hf hc hb hU hs hv
  have hr := (norm_nonneg _).trans hx
  unfold velocityControl
  split
  · rw [K_eq] at hv
    have hi : Integrable (packet α f x) := K_integrable ha hu hf hc x
    have hi₀ : Integrable (packet α f 0) := K_integrable ha hu hf hc 0
    have hm : Measurable (outer α f x r) :=
      ((packet_measurable h hf.measurable x).sub
        (packet_measurable h hf.measurable 0)).indicator measurableSet_closedBall.compl
    refine ⟨outer α f x r, hm.aestronglyMeasurable, outer_bound ha h hb hx hU hs hd₂, ?_⟩
    refine hv.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
    let N := closedBall (0 : Point) (4*r)
    have he :
        Kernel.convolve (plane α) f x - Kernel.convolve (plane α) f 0 =
        ((∫ z in N, packet α f x z) - (∫ z in N, packet α f 0 z)) +
          ∫ z, outer α f x r z := by
      rw [Kernel.convolve_eq, Kernel.convolve_eq]
      change (∫ z, packet α f x z) - (∫ z, packet α f 0 z) = _ + ∫ z, Nᶜ.indicator _ z
      rw [← integral_sub hi hi₀, ← integral_sub hi.integrableOn hi₀.integrableOn,
        integral_indicator measurableSet_closedBall.compl]
      exact (integral_add_compl (show MeasurableSet N from measurableSet_closedBall)
        (hi.sub hi₀)).symm
    rw [he]
    have hy := (height_spec hU (by positivity : 0 ≤ 4*r)).2.1
    refine (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans ?_) _)
    refine (add_le_add (near_bound ha hu h hr hb hU hs x)
      (near_bound ha hu h hr hb hU hs 0)).trans ?_
    rw [← add_mul, ← two_mul]
    exact mul_le_mul_of_nonneg_right hd₁ (Real.rpow_nonneg hy _)
  · have hl := hh hf hc hb x
    rw [mul_one] at hl
    refine hv.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hl.trans ?_) (by positivity)) _)
    exact mul_le_mul hd₃ (Real.rpow_le_rpow (norm_nonneg _) hx (sub_nonneg.mpr hu.le))
      (by positivity) (hL.trans_le hd₃).le

end Gsqg.Plane.Recovery.SpreadKernel
