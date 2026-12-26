module

public import Gsqg.Plane.Recovery.OffsetData

/-!
# Characteristics in the two strip coordinates

The reference derivative on the translated curve uses the exact
sampling ODE. In particular its velocity error is the difference of
two values of the same localized correction.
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

def Z (t : Icc 0 S) (z : Point) (r : ℝ) := Motion.X h F d.w t z r + d.a r

def error (t : Icc 0 S) (z : Point) (r : ℝ) :=
  d.q (d.label t z) - d.W r (d.Z t z r)

def diff (r : ℝ) (z : Point) := d.G r z - d.G r 0

theorem label_along (t : Icc 0 S) (z : Point) {r : ℝ} (hr : r ∈ Icc 0 S) :
    d.label r (Motion.X h F d.w t z r) = d.label t z := by
  rw [label,Motion.X,F.A_B d.geometry.width hr,Motion.tracePath,h.valid.left r hr]
  rfl

theorem initial_label (t : Icc 0 S) (z : Point) :
    d.label t z = d.w • Motion.X h F d.w t z 0 := by
  rw [Motion.initial_foot h F d.geometry.width]
  exact congrFun (h.back_eq t.property) _

theorem path_cont (t : Icc 0 S) (z : Point) :
    ContinuousOn (Motion.X h F d.w t z) (Icc 0 S) :=
  fun _ hr => (Motion.velocity h F d.geometry.width t z hr).continuousWithinAt

def Y (t : Icc 0 S) (z : Point) (r : ℝ) := (Motion.X h F d.w t z r).2

def verticalSpeed (t : Icc 0 S) (z : Point) (r : ℝ) :=
  (F.residual d.w u r (Motion.X h F d.w t z r)).2

theorem verticalSpeed_cont (t : Icc 0 S) (z : Point) :
    ContinuousOn (d.verticalSpeed t z) (Icc 0 S) := by
  have hA : ContinuousOn (F.A d.w) (Icc 0 S) :=
    fun _ hr => (F.A_deriv d.w hr).continuousWithinAt
  have hB : ContinuousOn (F.B d.w) (Icc 0 S) :=
    fun _ hr => (F.B_diff d.geometry.width hr).continuousWithinAt
  have hx := hA.clm_apply (d.path_cont t z)
  have hu := h.velocitySmooth.continuousOn.comp (continuousOn_id.prodMk hx)
    (fun _ hr => ⟨hr,trivial⟩)
  exact (hB.clm_apply (hu.sub (d.M_cont.clm_apply hx))).snd

theorem verticalSpeed_deriv (t : Icc 0 S) (z : Point) {r : ℝ} (hr : r ∈ Ioo 0 t.val) :
    HasDerivAt (d.Y t z) (d.verticalSpeed t z r) r := by
  have hrt : r ∈ Ioo 0 S := ⟨hr.1,hr.2.trans_le t.property.2⟩
  have hd := (Motion.velocity h F d.geometry.width t z (Ioo_subset_Icc_self hrt)).hasDerivAt
    (Icc_mem_nhds hrt.1 hrt.2)
  change HasDerivAt (fun s => (Motion.X h F d.w t z s).2) _ _
  simpa [verticalSpeed,Frame.drift] using hd.hasFDerivAt.snd.hasDerivAt


theorem verticalSpeed_int (t : Icc 0 S) (z : Point) :
    IntervalIntegrable (d.verticalSpeed t z) volume 0 t.val :=
  ContinuousOn.intervalIntegrable_of_Icc t.property.1
    ((d.verticalSpeed_cont t z).mono (Icc_subset_Icc_right t.property.2))

theorem verticalSpeed_global {r : ℝ} (hr : r ∈ Icc 0 S)
    (t : Icc 0 S) (z : Point) (hz : ‖d.Z t z r‖ ≤ d.R/2) :
    |d.verticalSpeed t z r| ≤ d.c + ‖d.diff r (Motion.X h F d.w t z r)‖ := by
  rw [verticalSpeed,d.split r hr _ hz]
  let v := d.U r (d.Z t z r) - d.U r (d.a r)
  let w := d.diff r (Motion.X h F d.w t z r)
  change |(v+w).2| ≤ d.c + ‖w‖
  rw [← Real.norm_eq_abs]
  refine (norm_snd_le (v+w)).trans ((norm_add_le v w).trans (add_le_add ?_ le_rfl))
  exact (norm_sub_le (d.U r (d.Z t z r)) (d.U r (d.a r))).trans
    ((add_le_add (d.reference r hr _ hz)
      (d.reference r hr _ (d.center_bound hr))).trans_eq (by ring))

theorem verticalSpeed_inside {r : ℝ} (hr : r ∈ Icc 0 S)
    (t : Icc 0 S) (z : Point) (hz : ‖d.Z t z r‖ ≤ d.R/2) (hy : |d.Y t z r| ≤ 4*d.γ) :
    |d.verticalSpeed t z r| ≤ d.b r + ‖d.diff r (Motion.X h F d.w t z r)‖ := by
  have ha : |(d.a r).2| ≤ d.γ/16 := (norm_snd_le _).trans (d.offset _ hr)
  have hs : |(d.Z t z r).2| ≤ 1/2 := by
    rw [Z,Prod.snd_add]
    exact (abs_add_le _ _).trans (by unfold Y at hy; linarith [d.gap_small])
  have hv := d.strip.vertical r hr (d.Z t z r) ((norm_fst_le _).trans hz) hs
  have hw := d.strip.vertical r hr (d.a r) ((norm_fst_le _).trans (d.center_bound hr))
    (by linarith [d.gap_small])
  rw [verticalSpeed,d.split r hr _ hz,Prod.snd_add,Prod.snd_sub]
  have hg : |(d.diff r (Motion.X h F d.w t z r)).2| ≤ ‖d.diff r (Motion.X h F d.w t z r)‖ :=
    norm_snd_le (d.diff r (Motion.X h F d.w t z r))
  refine (abs_add_le _ _).trans (add_le_add ?_ hg)
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add hv hw).trans_eq (by rw [b,two_mul])

theorem path_cont_Z (t : Icc 0 S) (z : Point) : ContinuousOn (d.Z t z) (Icc 0 S) :=
  (d.path_cont t z).add (fun _ hr => (d.ode _ hr).continuousWithinAt)

theorem error_cont (t : Icc 0 S) (z : Point) : ContinuousOn (d.error t z) (Icc 0 S) :=
  continuousOn_const.sub (d.strip.cont.comp (continuousOn_id.prodMk (d.path_cont_Z t z))
    (fun _ hr => ⟨hr,trivial⟩))

theorem error_unit (t : Icc 0 S) (z : Point) {r : ℝ} (hr : r ∈ Icc 0 S) :
    |d.error t z r| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := d.q_unit (d.label t z)
  obtain ⟨h₃,h₄⟩ := d.strip.range r hr (d.Z t z r)
  exact abs_le.mpr ⟨by unfold error; linarith,by unfold error; linarith⟩

theorem along_bound {i : ℕ} {A : ℝ → ℝ} (ha : d.OnLayer i A)
    (t : Icc 0 S) (z : Point) {r : ℝ} (hr : r ∈ Icc 0 S)
    (hy : Motion.X h F d.w t z r ∈ layer F d.Q d.D d.E i r) :
    |d.error t z r| ≤ A r := by
  have he := (ha r hr _ hy).1
  simp only [Function.comp_apply,d.label_along t z hr] at he
  exact (le_mul_of_one_le_left (abs_nonneg _)
    (le_add_of_nonneg_right (abs_nonneg _))).trans he

theorem initial_error (t : Icc 0 S) (z : Point)
    (hy : Motion.X h F d.w t z 0 ∈ box (aspect F d.Q 0) (2*d.D)) :
    |d.error t z 0| ≤ exp (-2*d.E) := by
  have hi := d.strip.approx _ (d.horizontal (left_mem_Icc.mpr h.positive.le) hy)
  rw [inv_smul_smul₀ d.geometry.width.ne'] at hi
  rw [error,d.initial_label]
  exact hi

theorem initial_tail (t : Icc 0 S) (z : Point) (hne : d.p (d.label t z) ≠ 0) :
    |d.Y t z 0| ≤ d.γ/2 := by
  rw [d.initial_label] at hne
  have hp := d.tail _ hne
  rw [Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos d.geometry.width,mul_comm d.w] at hp
  exact le_of_mul_le_mul_right hp d.geometry.width

theorem Z_velocity (t : Icc 0 S) (z : Point) {r : ℝ} (hr : r ∈ Ioo 0 S)
    (hz : ‖d.Z t z r‖ ≤ d.R/2) :
    HasDerivAt (d.Z t z) (F.drift r (d.Z t z r) + d.U r (d.Z t z r) +
      d.diff r (Motion.X h F d.w t z r)) r := by
  let y := Motion.X h F d.w t z r
  have hs := Ioo_subset_Icc_self hr
  have ht := ((Motion.velocity h F d.geometry.width t z hs).add
    (d.ode r hs)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hsum : F.drift r (y + d.a r) = F.drift r y + F.drift r (d.a r) := by
    ext <;> simp [Frame.drift]
    ring
  rw [d.split r hs _ hz] at ht
  change HasDerivAt _ (F.drift r (y+d.a r) + d.U r (y+d.a r) + (d.G r y - d.G r 0)) _
  rw [hsum,show F.drift r y + F.drift r (d.a r) + d.U r (y+d.a r) + (d.G r y - d.G r 0) =
    F.drift r y + (d.U r (y+d.a r) - d.U r (d.a r) + (d.G r y - d.G r 0)) +
      (F.drift r (d.a r) + d.U r (d.a r)) by abel]
  exact ht

theorem error_deriv (t : Icc 0 S) (z : Point) {r : ℝ} (hr : r ∈ Ioo 0 S)
    (hz : ‖d.Z t z r‖ ≤ d.R/2) :
    HasDerivAt (d.error t z) (deriv (d.error t z) r) r ∧
    |deriv (d.error t z) r| ≤ exp (-2*d.E) + d.Q^d.Cw * ‖d.diff r (Motion.X h F d.w t z r)‖ ∧
    (2 < |d.Y t z r| → |deriv (d.error t z) r| ≤ exp (-2*d.E)) := by
  let Z₀ := d.Z t z r
  let v := d.diff r (Motion.X h F d.w t z r)
  let L := fderiv ℝ d.W.uncurry (r,Z₀)
  let U₀ := F.drift r Z₀ + d.U r Z₀
  have hd := d.strip.diff r hr Z₀
  have he : HasDerivAt (d.error t z) (-(L (1,U₀+v))) r :=
    (hd.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk
      (d.Z_velocity t z hr hz))).const_sub _
  rw [he.deriv]
  refine ⟨he,?_⟩
  rw [abs_neg,show ((1:ℝ),U₀+v) = (1,U₀) + (0,v) by simp,map_add]
  have hs : |L (1,U₀)| ≤ exp (-2*d.E) :=
    d.strip.transport r hr Z₀ ((norm_fst_le _).trans hz)
  constructor
  · refine (abs_add_le _ _).trans (add_le_add hs ?_)
    rw [show L (0,v) = fderiv ℝ (d.W r) Z₀ v from ComparisonData.slice hd _,← Real.norm_eq_abs]
    exact ((fderiv ℝ (d.W r) Z₀).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (d.strip.gradient r hr Z₀) (norm_nonneg _))
  · intro hY
    have hb : 5/4 < |Z₀.2| := by
      have ha : |(d.a r).2| ≤ d.γ/16 :=
        (norm_snd_le _).trans (d.offset r (Ioo_subset_Icc_self hr))
      have hh : |d.Y t z r| ≤ |Z₀.2| + |(d.a r).2| := by
        have hv := abs_add_le Z₀.2 (-(d.a r).2)
        simpa [Z₀,Z,Y] using hv
      linarith [d.gap_small]
    rw [show L (0,v) = 0 from ComparisonData.outside hd
      (d.strip.support r (Ioo_subset_Icc_self hr)) hb _,add_zero]
    exact hs

end Gsqg.Plane.Recovery.Offset.Data
