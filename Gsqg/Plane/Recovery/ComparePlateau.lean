module

public import Gsqg.Plane.Recovery.CompareInputs

/-!
# A wider exact plateau on the physical plane

This strengthens the radius in the even comparison to three times the
reference width multiplied by γ. We apply the escape-cost estimate in
reversed time, keeping the vertical velocity estimate local to the safe band.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Real

namespace Gsqg.Plane.Recovery.ComparisonSmall

open MovingFrame FrameComparison CenterCell
open Gsqg.Plane.Recovery.ComparisonFlux

variable {S α : ℝ} {M : ℝ → Mat} {u : Velocity}
  {F : Frame S M} {h : Motion α S u}
  {d : FlowRecurrence.Data h F} {k : Point → Point} {ν : ℝ → ℝ} {K : ℝ}

/-- The escape estimate in reversed time gives the larger radius of
the plateau used for the plane. We use only the velocity inside the band. -/
private theorem stay_inside {Y v b : ℝ → ℝ} {t γ η : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn Y (Icc 0 t)) (hd : ∀ r ∈ Ioo 0 t, HasDerivAt Y (v r) r)
    (hi : IntervalIntegrable v volume 0 t)
    (hbi : IntervalIntegrable b volume 0 t) (hb : ∀ r ∈ Icc 0 t, 0 ≤ b r)
    (hsmall : (∫ r in (0:ℝ)..t, b r) ≤ γ/4) (hγ : γ ≤ 1/16)
    (hη : 0 ≤ η) (he : t * η ≤ γ/4) (hfinal : |Y t| ≤ 3*γ)
    (hbound : ∀ r ∈ Icc 0 t, |Y r| ≤ 1/2 → |v r| ≤ b r + η) :
    |Y 0| ≤ 1/2 := by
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
    (a := 3*γ) (b := 1/2) (r := 1/2) (f := fun _ => 0) (g := fun u => b (t-u) + η)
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
private theorem inner_three (d : FlowRecurrence.Data h F) (hD : 1 ≤ d.D) (t : Icc 0 S)
    {z : Point} (hz : ‖z‖ ≤ 3*d.γ) {r : ℝ} (hr : r ∈ Icc 0 t.val) :
    Motion.X h F d.w t z r ∈ box (aspect F d.Q r) (d.D/2) := by
  have hs : Icc (0:ℝ) t.val ⊆ Icc 0 S := Icc_subset_Icc_right t.property.2
  have hm : z ∈ box (aspect F d.Q t) (d.D/4) := by
    have hq : ‖z‖ ≤ d.D/4 := by linarith [d.gap_small]
    exact ⟨(norm_fst_le z).trans (hq.trans
      (le_mul_of_one_le_right (by linarith) (d.geometry.lower t.property))),
      (norm_snd_le z).trans hq⟩
  have hv : ∀ a ∈ Icc 0 t.val, ∀ v ∈ box (aspect F d.Q a) (2*(d.D/4)),
      S * ‖F.residual d.w u a v‖ ≤ κ d.Q d.D α := by
    intro a ha v h
    exact d.geometry.residual a (hs ha) v
      (box_mono (zero_le_one.trans (d.geometry.lower (hs ha))) (by linarith) h)
  have hb := Motion.backward_box h F d.geometry.width t.property d.geometry.time d.geometry.small.1
    (quarter_bound d) (aspect F d.Q) (fun _ ha => d.geometry.lower (hs ha))
    (fun a ha => d.geometry.margin a (hs ha))
    (fun a ha => ((aspect_solves F d.Q h.positive.le).2 a (hs ha)).mono hs)
    hv z hm ⟨r,hs hr⟩ hr.2
  exact box_mono (zero_le_one.trans (d.geometry.lower (hs hr)))
    (by linarith [quarter_bound d] : d.D/4 + κ d.Q d.D α ≤ d.D/2) hb.1

private theorem vertical_control_three (s : Split d k ν K) {C : ℝ}
    (hδ : ∀ t ∈ Icc 0 S, Real.exp (-2*C*d.l) ≤ F.δ d.w t)
    (hc : 4 * coefficient α K ≤ d.Q)
    (hq : 12 ≤ (1-α) * d.Q ^ 2) (hl : 24*C*d.l ≤ d.E)
    (he : S * Real.exp (-(1-α)/3*d.E) ≤ d.γ/4)
    (hD : 1 ≤ d.D) (t : Icc 0 S) {z : Point} (hz : ‖z‖ ≤ 3*d.γ) :
    |(Motion.X h F d.w t z 0).2| ≤ 1/2 := by
  have hs : Icc (0:ℝ) t.val ⊆ Icc 0 S := Icc_subset_Icc_right t.property.2
  have hfinal : |d.Y t z t| ≤ 3*d.γ := by
    rw [FlowRecurrence.Data.Y,Motion.terminal h F d.geometry.width]
    exact (norm_snd_le z).trans hz
  refine stay_inside (Y := d.Y t z) t.property.1 ((d.path_cont t z).snd.mono hs)
    (fun _ hr => d.verticalSpeed_deriv t z hr)
    (ContinuousOn.intervalIntegrable_of_Icc t.property.1 ((d.verticalSpeed_cont t z).mono hs))
    (d.b_int.mono_set (by
      rw [uIcc_of_le t.property.1,uIcc_of_le h.positive.le]
      exact hs)) (fun r hr => d.b_nonneg r (hs hr)) (d.b_bound t) d.gap_small
    (Real.exp_pos _).le ((mul_le_mul_of_nonneg_right t.property.2 (Real.exp_pos _).le).trans he)
    hfinal ?_
  intro r hr hy
  have hi := inner_three d hD t hz hr
  have hb := central_bound d (hs hr) hi
  rw [FlowRecurrence.Data.verticalSpeed,d.split r (hs hr) _ hb,Prod.snd_add]
  exact (abs_add_le _ _).trans (add_le_add (d.vertical r (hs hr) _ hb hy)
    ((norm_snd_le _).trans (velocity_small s ⟨r,hs hr⟩ (hδ r (hs hr)) hc hq hl hi)))

set_option maxRecDepth 8192 in
/-- The whole strip-coordinate ball is a plateau of the true passive
scalar. Only the initial comparison on the central box is used. -/
theorem plateau_three (s : Split d k ν K) {C : ℝ}
    (hδ : ∀ t ∈ Icc 0 S, Real.exp (-2*C*d.l) ≤ F.δ d.w t)
    (hc : 4 * coefficient α K ≤ d.Q)
    (hq : 12 ≤ (1-α) * d.Q ^ 2) (hl : 24*C*d.l ≤ d.E)
    (he : S * Real.exp (-(1-α)/3*d.E) ≤ d.γ/4)
    (hD : 1 ≤ d.D)
    (hp : ∀ y : Point, |y.1| ≤ d.D * d.Q ^ 1000 / 2 * d.w → |y.2| ≤ 3/4*d.w → d.q₀ y = 1)
    (t : Icc 0 S) {z : Point} (hz : ‖z‖ ≤ 3*d.γ) : d.q (d.label t z) = 1 := by
  let y := Motion.X h F d.w t z 0
  have hw := d.geometry.width
  have hy : ‖y‖ ≤ d.D * d.Q ^ 1000 / 2 :=
    central_bound d (left_mem_Icc.mpr h.positive.le) (inner_three d hD t hz (left_mem_Icc.mpr t.property.1))
  have hv : |y.2| ≤ 1/2 := vertical_control_three s hδ hc hq hl he hD t hz
  have hcell : ‖d.w • y‖ < Real.pi := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hw]
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg y] : ‖y‖ ≤ d.D*d.Q^1000)
      hw.le).trans_lt d.cell
  rw [d.label_eq,← Motion.initial_foot h F hw,d.central _ hcell]
  refine hp (d.w • y) ?_ ?_
  · rw [Prod.smul_fst,smul_eq_mul,abs_mul,abs_of_pos hw,mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_fst_le _).trans hy) hw.le
  · rw [Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos hw,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hw.le

/-- Physical version of the plateau. The hypothesis uses the Euclidean
radius, so the radius of the ball is unchanged by the rotation. -/
theorem physical_plateau_of_bound (d : FlowRecurrence.Data h F) (t : Icc 0 S) {r : ℝ}
    (hp : ∀ z : Point, ‖z‖ ≤ r → d.q (d.label t z) = 1)
    {x : Point} (hx : Kernel.radius x ≤ r*F.δ d.w t) :
    d.q (Motion.flow h t (Motion.start h) x) = 1 := by
  have hd := F.δ_pos d.geometry.width t.property
  have hz : ‖F.B d.w t x‖ ≤ r := by
    refine (Kernel.norm_le_radius _).trans ?_
    change Kernel.radius ((F.δ d.w t)⁻¹ • transpose (F.e t) x) ≤ _
    rw [Kernel.radius_smul (inv_pos.mpr hd),radius_transpose (F.unit _ t.property),
      inv_mul_le_iff₀ hd,mul_comm]
    exact hx
  have hh := hp _ hz
  rw [d.label_eq,F.A_B d.geometry.width t.property] at hh
  exact hh

end Gsqg.Plane.Recovery.ComparisonSmall

namespace Gsqg.Plane.Recovery.ComparisonData.Inputs

open MovingFrame
open StripSpace (Parameters)

set_option maxRecDepth 8192

variable {p : Core.Plan} {a : Parameters} {d : Core.Scene p a}
  {x : a.enlarge.space} {n : ℕ} {F : Frame p.T (d.M n x)}
  {A K : ℝ} {q₀ : Field} {W : Path} {U : Velocity} {ρ : ℝ → ℝ}
  (i : Inputs d x n F A K q₀ W U)

/-- The wider plateau in the physical coordinates of the normalized trial. -/
theorem plateau_three_closed (hu : Uniform a.α ρ K) (hf : i.Formula ρ) (t : p.I) (z : Point)
    (hz : Kernel.radius z ≤ 3 * (p.γ * F.δ (a.width n) t)) :
    Core.packet a x n (d.family.Ψ x t z) = 1 := by
  have hp (y : Point) (hy : ‖y‖ ≤ 3*p.γ) :
      i.recurrence.q (i.recurrence.label t y) = 1 :=
    ComparisonSmall.plateau_three (i.regular hu hf).toSplit i.lower i.bounds.velocity
      i.bounds.exponent i.bounds.margin i.bounds.drift i.bounds.gap i.initial_one t hy
  rw [← mul_assoc] at hz
  have hh := ComparisonSmall.physical_plateau_of_bound i.recurrence t hp hz
  rw [← Motion.back_eq (motion d x) t.property] at hh
  exact hh

end Gsqg.Plane.Recovery.ComparisonData.Inputs
