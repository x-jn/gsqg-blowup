module

public import Gsqg.Plane.Core.Matrix.Recovery
public import Gsqg.AssignedStretch

/-!
# Physical matrix recursion on the successive fixed sets

The first input and every ordinary strip use the constants of one
application of the stretching lemma. The first use of an ordinary
transition has zero residual, so it controls the rate of the prediction
without using the physical rate. A second application advances the
class with the actual physical observation.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Core.Matrix

open Set MovingFrame LaterStretch
open FirstStretch (time b₀ error)
open PredictionRate (predicted)
open TimeChange (speed)

variable {T Q L S β cA CA f τ H lo hi c C b c₀ α : ℝ}
  {s ν : ℝ → ℝ} {A M N U B : ℝ → Mat}

/-- The first clause of the common stretching estimate. -/
def First (cA CA lo hi c C τ b : ℝ) : Prop :=
  ∀ f ∈ Icc lo hi, ∀ A R : ℝ → Mat, FirstStretch.Data cA CA f τ b A R →
    Nonempty (Frame (time b) (A+R)) ∧
    ∀ G : Frame (time b) (A+R), Member c C τ b 1 (Scales.p b 0) G (b₀ A G)

/-- Initialize the class on the observed first matrix. -/
theorem first (h : First cA CA lo hi c C τ b) (hf : f ∈ Icc lo hi)
    (hd : FirstStretch.Data cA CA f τ b A (N-A)) :
    Nonempty (Frame (time b) N) ∧
    ∀ G : Frame (time b) N,
      Member c C τ (Scales.L b 0) (Scales.H b 0) (Scales.p b 0) G (b₀ A G) := by
  have h₀ := h f hf A (N-A) hd
  rw [show A + (N-A) = N by abel] at h₀
  exact h₀

/-- Pointwise information about the selected matrix in the moving axes. -/
structure Strip (T Q L S β cA CA f τ : ℝ) (ν : ℝ → ℝ) (U : ℝ → Mat) : Prop where
  continuous : ContinuousOn U (Icc 0 T)
  trace : ∀ t ∈ Icc 0 T, traceless (U t)
  entries : AssignedStretch.Entries T Q L S β cA CA f τ ν U

theorem Strip.zero (h : Strip T Q L S β cA CA f τ ν U) (hL : 0 ≤ L) (H : ℝ) :
    Input T Q L S β cA CA f τ H ν U 0 := by
  have d := h.entries
  refine ⟨⟨h.trace,?_,d.start,d.upper,d.diag,d.lower⟩,h.continuous,continuousOn_const,
    ?_,?_,d.reg11,d.reg12,d.reg21,d.reg22⟩
  · intro z _
    apply EarlyStretch.box_of_norm
    rw [Pi.zero_apply,norm_zero]
    unfold error
    positivity
  · intro z _
    simp [traceless]
  · intro z _ w _
    apply EarlyStretch.box_of_norm
    rw [Pi.zero_apply,Pi.zero_apply,sub_self,norm_zero]
    positivity

theorem Rate.half (h : Rate T τ L H CA B) (hL : 1 ≤ L)
    (hlarge : 2 * PredictionRate.bound CA ≤ L) :
    ∀ z ∈ interval T τ L H, ∀ w ∈ interval T τ L H,
      ‖B z - B w‖ ≤ H^2 * L / 2 * |z-w| := by
  intro z hz w hw
  have hLp := zero_lt_one.trans_le hL
  have hpow := pow_le_one₀ (inv_nonneg.mpr hLp.le) (inv_le_one_of_one_le₀ hL) (n := 78)
  have h₁ : PredictionRate.bound CA * (L⁻¹)^78 ≤ L/2 :=
    (mul_le_mul_of_nonneg_right (show PredictionRate.bound CA ≤ L/2 by linarith)
      (by positivity)).trans (mul_le_of_le_one_right (by positivity) hpow)
  refine (h z hz w hw).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  calc
    _ = H^2 * (PredictionRate.bound CA * (L⁻¹)^78) := by ring
    _ ≤ H^2 * (L/2) := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
    _ = _ := by ring

theorem Recovered.input (h : Recovered T τ L H N B)
    (d : Strip T Q L S β cA CA f τ ν U) (hL : 1 ≤ L)
    (hlarge : 2 * PredictionRate.bound CA ≤ L)
    (hb : ContinuousOn B (Icc 0 T)) (ht : ∀ z ∈ Icc 0 T, traceless (B z))
    (hr : Rate T τ L H CA B) :
    Input T Q L S β cA CA f τ H ν U (N-B) := by
  have e := d.entries
  refine ⟨⟨d.trace,h.small,e.start,e.upper,e.diag,e.lower⟩,d.continuous,h.continuous.sub hb,
    ?_,?_,e.reg11,e.reg12,e.reg21,e.reg22⟩
  · intro z hz
    have h₁ := h.trace _ hz
    have h₂ := ht _ hz
    unfold traceless at *
    change (N z (1,0)).1 - (B z (1,0)).1 + ((N z (0,1)).2 - (B z (0,1)).2) = 0
    linarith only [h₁,h₂]
  · intro z hz w hw
    apply EarlyStretch.box_of_norm
    rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add (h.lip z hz w hw)
      (hr.half hL hlarge z hz w hw)).trans_eq (by ring))

theorem speed_continuous (α H : ℝ) (F : Frame T M) :
    ContinuousOn (speed α H T F.g) (Icc 0 T) := by
  have hg : ContinuousOn F.g (Icc 0 T) := fun t ht => (F.dg _ ht).continuousWithinAt
  refine continuousOn_const.mul ((hg.div_const _).rpow_const fun t ht => Or.inl ?_)
  exact (div_pos (F.positive _ ht)
    (F.positive _ (right_mem_Icc.mpr (ht.1.trans ht.2)))).ne'

variable {n : ℕ} {F : Frame (time b) M}

/-- The first application of the ordinary transition needs no estimate
on the new physical observation. -/
theorem rate (h : Transition α τ c₀ β cA CA lo hi c C (Scales.L b n))
    (hb : 1 ≤ b) (hlog : 8 ≤ Real.log b) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hf : f ∈ Icc lo hi)
    (old : Member c C τ (Scales.L b n) (Scales.H b n) (Scales.p b n) F s)
    (d : Strip (time b) (Scales.Q b (n+1)) (Scales.L b (n+1))
      (FirstScale.duration c₀ f (Scales.L b (n+1))) β cA CA f τ
      (speed α (Scales.H b (n+1)) (time b) F.g) U) :
    Rate (time b) τ (Scales.L b (n+1)) (Scales.H b (n+1)) CA
      (predicted F (speed α (Scales.H b (n+1)) (time b) F.g) U) := by
  have hL := Scales.L_pos (zero_lt_one.trans_le hb) (n+1)
  obtain ⟨⟨G⟩,hG⟩ := h.next hb hlog hτ hτ' hf old U 0 (d.zero hL.le _)
  exact (hG G).2.2

/-- The actual update has coefficient N even off the time slab. -/
theorem update_sub {F : Frame T M} :
    EarlyStretch.update F ν U (N - predicted F ν U) = N := by
  change predicted F ν U + (N - predicted F ν U) = N
  abel

/-- Apply the transition again, now to the physical matrix. The next
reference is the shear of the prediction in the actual updated frame. -/
theorem step (h : Transition α τ c₀ β cA CA lo hi c C (Scales.L b n))
    (hb : 1 ≤ b) (hlog : 8 ≤ Real.log b) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hf : f ∈ Icc lo hi)
    (old : Member c C τ (Scales.L b n) (Scales.H b n) (Scales.p b n) F s)
    (d : Strip (time b) (Scales.Q b (n+1)) (Scales.L b (n+1))
      (FirstScale.duration c₀ f (Scales.L b (n+1))) β cA CA f τ
      (speed α (Scales.H b (n+1)) (time b) F.g) U)
    (hlarge : 2 * PredictionRate.bound CA ≤ b)
    (hR : Recovered (time b) τ (Scales.L b (n+1)) (Scales.H b (n+1)) N
      (predicted F (speed α (Scales.H b (n+1)) (time b) F.g) U)) :
    Nonempty (Frame (time b) N) ∧
      ∀ G : Frame (time b) N,
        Member c C τ (Scales.L b (n+1)) (Scales.H b (n+1)) (Scales.p b (n+1))
          G (b₀ (predicted F (speed α (Scales.H b (n+1)) (time b) F.g) U) G) ∧
        (∀ z ∈ Icc 0 (time b), F.g z / 2 ≤ G.g z) := by
  have hr := rate h hb hlog hτ hτ' hf old d
  have hl := Scales.initial_le_L hb (n+1)
  have hν := speed_continuous α (Scales.H b (n+1)) F
  have i := hR.input d (hb.trans hl) (hlarge.trans hl)
    (input_cont F old.cont hν d.continuous)
    (fun z hz => input_trace F _ hz (d.trace _ hz)) hr
  have hnext := h.next hb hlog hτ hτ' hf old U _ i
  rw [update_sub] at hnext
  exact ⟨hnext.1,fun G => ⟨(hnext.2 G).1,(hnext.2 G).2.1⟩⟩

section Joint

variable {X : Type*} [TopologicalSpace X] {N M B U : X → ℝ → Mat}

/-- The reference shear in the updated frame depends jointly on the true
and predicted matrices. Its restriction to the terminal window is used
as the next shear input. -/
theorem joint_reference (hT : 0 ≤ T)
    (hN : Continuous fun p : X × Icc 0 T => N p.1 p.2)
    (G : ∀ x, Frame T (N x)) (hB : Continuous fun p : X × Icc 0 T => B p.1 p.2) :
    Continuous fun p : X × Icc 0 T => b₀ (B p.1) (G p.1) p.2 := by
  have he := (FrameExistence.frame_continuous hT hN G).e
  have hj := J.continuous.comp he
  exact (FrameExistence.dot_continuous he (hB.clm_apply hj)).add
    (FrameExistence.dot_continuous hj (hB.clm_apply he))

theorem joint_speed (α H : ℝ) (hT : 0 ≤ T)
    (hM : Continuous fun p : X × Icc 0 T => M p.1 p.2)
    (F : ∀ x, Frame T (M x)) :
    Continuous fun p : X × Icc 0 T => speed α H T (F p.1).g p.2 := by
  have hg := (FrameExistence.frame_continuous hT hM F).g
  have hfin : T ∈ Icc 0 T := right_mem_Icc.mpr hT
  have hR : Continuous fun p : X × Icc 0 T => (F p.1).g T :=
    hg.comp (continuous_fst.prodMk (continuous_const (y := (⟨T,hfin⟩ : Icc 0 T))))
  have hp (x) := (F x).positive _ hfin
  exact continuous_const.mul ((hg.div hR (fun p => (hp p.1).ne')).rpow_const fun p =>
    Or.inl (div_pos ((F p.1).positive _ p.2.property) (hp p.1)).ne')

theorem joint_prediction (α H : ℝ) (hT : 0 ≤ T)
    (hM : Continuous fun p : X × Icc 0 T => M p.1 p.2)
    (F : ∀ x, Frame T (M x)) (hU : Continuous fun p : X × Icc 0 T => U p.1 p.2) :
    Continuous fun p : X × Icc 0 T =>
      predicted (F p.1) (speed α H T (F p.1).g) (U p.1) p.2 := by
  have he := (FrameExistence.frame_continuous hT hM F).e
  exact hM.add ((joint_speed α H hT hM F).smul
    ((rotation.continuous.comp he).clm_comp (hU.clm_comp (transpose.continuous.comp he))))

end Joint

end Gsqg.Plane.Core.Matrix
