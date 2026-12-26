module

public import Gsqg.Plane.Recovery.OffsetRecurrence

/-!
# Exact recovery of the inner plateau

After the last comparison step the error velocity along a central
trajectory is small at both evaluation points. A reversed first crossing
keeps the initial label in the rectangle where the packet equals one.
-/

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Gsqg.Plane.Recovery.Offset.Data
open MovingFrame FrameComparison CenterCell

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

variable {S α : ℝ} {M : ℝ → Mat} {u : Velocity} {h : Motion α S u} {F : Frame S M}
  (d : Data h F)

private theorem quarter_bound : κ d.Q d.D α < d.D / 4 := by
  have hq : 4 ≤ d.Q ^ (1:ℝ) := by rw [Real.rpow_one]; linarith [d.large]
  have hd : d.Q ^ (1:ℝ) ≤ d.E := by
    rw [d.depth]
    exact Real.rpow_le_rpow_of_exponent_le d.one_Q (by linarith [d.Cw_nonneg])
  have hn := (hq.trans hd).trans (Nat.le_ceil d.E)
  have hb := d.geometry.gap.trans (div_le_div_of_nonneg_left d.geometry.size.le
    (by norm_num) hn)
  linarith only [hb,d.geometry.gap_pos]

private theorem stay_inside {Y v b : ℝ → ℝ} {t γ η : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn Y (Icc 0 t)) (hd : ∀ r ∈ Ioo 0 t, HasDerivAt Y (v r) r)
    (hi : IntervalIntegrable v volume 0 t)
    (hbi : IntervalIntegrable b volume 0 t) (hb : ∀ r ∈ Icc 0 t, 0 ≤ b r)
    (hsmall : (∫ r in (0:ℝ)..t, b r) ≤ γ/2) (hγ : 0 < γ)
    (hη : 0 ≤ η) (he : t * η < γ/2) (hfinal : |Y t| ≤ 3*γ)
    (hbound : ∀ r ∈ Icc 0 t, |Y r| ≤ 4*γ → |v r| ≤ b r + η) :
    |Y 0| ≤ 4*γ := by
  by_contra! hfail
  have hrev : MapsTo (fun r => t-r) (Icc 0 t) (Icc 0 t) :=
    fun _ hr => ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩
  have hder : ∀ r ∈ Ioo 0 t, HasDerivAt (fun u => Y (t-u)) (-(v (t-r))) r := by
    intro r hr
    have hx : t-r ∈ Ioo 0 t := ⟨sub_pos.mpr hr.2,sub_lt_self _ hr.1⟩
    simpa [Function.comp_def] using (hd _ hx).scomp r ((hasDerivAt_id r).const_sub t)
  have hb' : IntervalIntegrable (fun u => b (t-u)) volume 0 t := by
    simpa using (hbi.comp_sub_left t).symm
  have hv' : IntervalIntegrable (fun u => -(v (t-u))) volume 0 t := by
    change IntervalIntegrable (-(fun u => v (t-u))) volume 0 t
    simpa using (hi.comp_sub_left t).symm.neg
  have hcost := Gsqg.Recurrence.crossing_cost
    (a := 3*γ) (b := 4*γ) (r := 4*γ) (f := fun _ => 0) (g := fun u => b (t-u) + η)
    ht (hc.comp (continuousOn_const.sub continuousOn_id) hrev) hder hv'
    intervalIntegrable_const (hb'.add intervalIntegrable_const)
    (fun _ _ => le_rfl) (fun _ hr => add_nonneg (hb _ (hrev hr)) hη)
    (fun _ hr hy => by simpa using hbound _ (hrev hr) hy)
    (by simpa using hfinal) (by linarith only [hγ]) (by simp) (by simpa using hfail.le)
  rw [intervalIntegral.integral_add hb' intervalIntegrable_const,
    intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_const,smul_eq_mul,
    sub_self,sub_zero] at hcost
  linarith only [hcost,hsmall,he,hγ]

/-- The same residual bound used for the comparison layers is sufficient
for trajectories ending in the wider plateau. -/
private theorem inner (t : Icc 0 S)
    {z : Point} (hz : ‖z‖ ≤ 3*d.γ) {r : ℝ} (hr : r ∈ Icc 0 t.val) :
    Motion.X h F d.w t z r ∈ box (aspect F d.Q r) (d.D/2) := by
  have hs : Icc (0:ℝ) t.val ⊆ Icc 0 S := Icc_subset_Icc_right t.property.2
  have hm : z ∈ box (aspect F d.Q t) (d.D/4) := by
    have hq : ‖z‖ ≤ d.D/4 := by linarith [d.gap_small,d.extent]
    exact ⟨(norm_fst_le z).trans (hq.trans
      (le_mul_of_one_le_right (by linarith [d.extent]) (d.geometry.lower t.property))),
      (norm_snd_le z).trans hq⟩
  have hv : ∀ a ∈ Icc 0 t.val, ∀ v ∈ box (aspect F d.Q a) (2*(d.D/4)),
      S * ‖F.residual d.w u a v‖ ≤ κ d.Q d.D α := by
    intro a ha v h
    exact d.geometry.residual a (hs ha) v
      (box_mono (zero_le_one.trans (d.geometry.lower (hs ha))) (by linarith [d.extent]) h)
  have hb := Motion.backward_box h F d.geometry.width t.property d.geometry.time d.geometry.small.1
    (d.quarter_bound) (aspect F d.Q) (fun _ ha => d.geometry.lower (hs ha))
    (fun a ha => d.geometry.margin a (hs ha))
    (fun a ha => ((aspect_solves F d.Q h.positive.le).2 a (hs ha)).mono hs)
    hv z hm ⟨r,hs hr⟩ hr.2
  exact box_mono (zero_le_one.trans (d.geometry.lower (hs hr)))
    (by linarith [d.quarter_bound] : d.D/4 + κ d.Q d.D α ≤ d.D/2) hb.1

private theorem vertical_foot (t : Icc 0 S) {z : Point} (hz : ‖z‖ ≤ 3*d.γ) :
    |d.Y t z 0| ≤ 4*d.γ := by
  have hs : Icc (0:ℝ) t.val ⊆ Icc 0 S := Icc_subset_Icc_right t.property.2
  have hv : 0 ≤ d.c * exp (-d.E/2) := mul_nonneg d.cost (exp_pos _).le
  have he : t.val * (d.c * exp (-d.E/2)) < d.γ/2 :=
    (mul_le_mul_of_nonneg_right t.property.2 hv).trans_lt
      (barrier.final_cost h.positive.le d.gap d.escape d.horizon)
  refine stay_inside t.property.1 ((d.path_cont t z).snd.mono hs)
    (fun _ hr => d.verticalSpeed_deriv t z hr) (d.verticalSpeed_int t z)
    (d.b_int_to t) (fun _ hr => d.b_nonneg (hs hr)) (d.b_bound t) d.gap hv he ?_ ?_
  · rw [Y,Motion.terminal h F d.geometry.width]
    exact (norm_snd_le _).trans hz
  · intro r hr hY
    have hy := d.inner t hz hr
    have hbox : Motion.X h F d.w t z r ∈ box (aspect F d.Q r) (2*d.D) :=
      box_mono (zero_le_one.trans (d.geometry.lower (hs hr))) (by linarith [d.extent]) hy
    exact (d.verticalSpeed_inside (hs hr) t z (d.box_shift (hs hr) hbox) hY).trans
      (add_le_add le_rfl (d.final_difference (hs hr) hy))

theorem final_plateau_three (t : Icc 0 S) (z : Point) (hz : ‖z‖ ≤ 3*d.γ) :
    d.q (d.label t z) = 1 := by
  have hs : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr h.positive.le
  have hy := d.inner t hz (left_mem_Icc.mpr t.property.1)
  have hbox : Motion.X h F d.w t z 0 ∈ box (aspect F d.Q 0) (2*d.D) :=
    box_mono (zero_le_one.trans (d.geometry.lower hs)) (by linarith [d.extent]) hy
  rw [d.initial_label]
  refine d.plateau _ (d.horizontal hs hbox) ?_
  rw [Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos d.geometry.width,mul_comm d.w]
  exact mul_le_mul_of_nonneg_right ((d.vertical_foot t hz).trans
    (by linarith only [d.gap_small])) d.geometry.width.le

theorem final_plateau (t : Icc 0 S) (z : Point) (hz : ‖z‖ ≤ 2*d.γ) :
    d.q (d.label t z) = 1 :=
  d.final_plateau_three t z (by linarith only [hz,d.gap])

end Gsqg.Plane.Recovery.Offset.Data
