module

public import Gsqg.Plane.Core.Matrix.Step

/-!
# Time representatives and common entry constants

The input map stores paths on closed intervals. A matrix remains
admissible in the original frame when a representative chosen by the
solver differs away from that interval. The inverse clock is taken on
the same physical domain throughout.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Core.Matrix

open Set MovingFrame
open TimeChange (speed clock physical)
open FirstStretch (full waveAt freq)
open LaterStretch (pull)

variable {T Q L S β cA CA cA' CA' f τ : ℝ}
  {ν ν' : ℝ → ℝ} {M N U R : ℝ → Mat}

/-- Equality on the physical interval identifies the two normalized
first columns and their stretch lengths. -/
theorem frame_eqOn (hT : 0 ≤ T) (hM : ContinuousOn M (Icc 0 T))
    (F : Frame T M) (G : Frame T N) (he : EqOn M N (Icc 0 T)) :
    EqOn F.g G.g (Icc 0 T) ∧ EqOn F.e G.e (Icc 0 T) := by
  obtain ⟨Y,hY,_⟩ := FrameExistence.exists_unique hT hM
  have h₁ := fun t ht => FrameExistence.frame_eq (t := t) hM hY F ht
  have h₂ := fun t ht => FrameExistence.frame_eq (t := t) hM hY (LaterStretch.reframe G he) ht
  exact ⟨fun t ht => (h₁ t ht).1.trans (h₂ t ht).1.symm,
    fun t ht => (h₁ t ht).2.trans (h₂ t ht).2.symm⟩

theorem speed_congr (α H : ℝ) {g h : ℝ → ℝ} (he : EqOn g h (Icc 0 T)) :
    EqOn (speed α H T g) (speed α H T h) (Icc 0 T) := by
  intro t ht
  rw [speed,speed,he ht,he (right_mem_Icc.mpr (ht.1.trans ht.2))]

theorem speed_eqOn (α H : ℝ) (hT : 0 ≤ T) (hM : ContinuousOn M (Icc 0 T))
    (F : Frame T M) (G : Frame T N) (he : EqOn M N (Icc 0 T)) :
    EqOn (speed α H T F.g) (speed α H T G.g) (Icc 0 T) :=
  speed_congr α H (frame_eqOn hT hM F G he).1

theorem clock_eqOn (he : EqOn ν ν' (Icc 0 T)) :
    EqOn (clock T ν) (clock T ν') (Icc 0 T) := by
  intro t ht
  apply congrArg Neg.neg
  exact intervalIntegral.integral_congr
    (he.mono (uIcc_subset_Icc ht (right_mem_Icc.mpr (ht.1.trans ht.2))))

/-- The predicate sent to the same choice function agrees even when
there is no preimage. -/
private def pick (p : ℝ → Prop) : ℝ :=
  open scoped Classical in
  if h : ∃ t, p t then Classical.choose h else Classical.choice (inferInstance : Nonempty ℝ)

theorem physical_eq (he : EqOn ν ν' (Icc 0 T)) :
    physical 0 T ν = physical 0 T ν' := by
  funext s
  change pick (fun t => t ∈ Icc 0 T ∧ clock T ν t = s) =
    pick (fun t => t ∈ Icc 0 T ∧ clock T ν' t = s)
  apply congrArg pick
  funext t
  apply propext
  exact and_congr_right fun ht => by rw [clock_eqOn he ht]

theorem Strip.congr (h : Strip T Q L S β cA CA f τ ν U) (he : EqOn ν ν' (Icc 0 T)) :
    Strip T Q L S β cA CA f τ ν' U := by
  have hc := clock_eqOn he
  have hp : pull T ν U = pull T ν' U := by unfold pull; rw [physical_eq he]
  have d := h.entries
  refine ⟨h.continuous,h.trace,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [← hc ht]
    exact d.start _ ht
  · intro t ht
    rw [← hc ht]
    exact d.upper _ ht
  · intro t ht
    rw [← hc ht]
    exact d.diag _ ht
  · intro t ht
    rw [← hc ht]
    exact d.lower _ ht
  · rw [← hp]; exact d.reg11
  · rw [← hp]; exact d.reg12
  · rw [← hp]; exact d.reg21
  · rw [← hp]; exact d.reg22

/-- Change the constants of the ordinary strip without changing its
matrix or either physical time variable. -/
theorem Strip.weaken (h : Strip T Q L S β cA CA f τ ν U)
    (hc : cA' ≤ cA) (hC : CA ≤ CA') :
    Strip T Q L S β cA' CA' f τ ν U := by
  have reg := mul_le_mul_of_nonneg_right hC (show 0 ≤ (L⁻¹)^78 by positivity)
  have d := h.entries
  refine ⟨h.continuous,h.trace,d.start,?_,?_,?_,
    d.reg11.weaken reg,d.reg12.weaken reg,d.reg21.weaken reg,d.reg22.weaken reg⟩
  · intro t ht hs
    exact ⟨hc.trans (d.upper _ ht hs).1, (d.upper _ ht hs).2.trans hC⟩
  · intro t ht hs
    exact (d.diag _ ht hs).trans (add_le_add
      (mul_le_mul_of_nonneg_right hC (by unfold Stretch.wave; positivity)) le_rfl)
  · intro t ht hs
    have hw : 0 ≤ Stretch.wave L⁻¹ f (clock T ν t) := by unfold Stretch.wave; positivity
    exact ⟨(sub_le_sub (mul_le_mul_of_nonneg_right hc hw) le_rfl).trans
      (d.lower _ ht hs).1, (d.lower _ ht hs).2.trans
        (add_le_add (mul_le_mul_of_nonneg_right hC hw) le_rfl)⟩

/-- The same bounds in the first strip keep the observed error path
fixed, including its rate on the original terminal interval. -/
theorem first_weaken (h : FirstStretch.Data cA CA f τ L U R)
    (hc : cA' ≤ cA) (hC : CA ≤ CA') :
    FirstStretch.Data cA' CA' f τ L U R := by
  have reg := mul_le_mul_of_nonneg_right hC (show 0 ≤ freq L by unfold freq; positivity)
  refine ⟨h.Bcont,h.Rcont,h.Btrace,h.Rtrace,?_,?_,?_,h.perturb,
    h.Breg11.weaken reg,h.Breg12.weaken reg,h.Breg21.weaken reg,h.Breg22.weaken reg,h.Rlip⟩
  · intro t ht
    exact ⟨hc.trans (h.B12 _ ht).1, (h.B12 _ ht).2.trans hC⟩
  · intro t ht
    exact (h.B11 _ ht).trans (add_le_add
      (mul_le_mul_of_nonneg_right hC (by unfold waveAt Stretch.wave; positivity)) le_rfl)
  · intro t ht
    have hw : 0 ≤ waveAt L f t := by unfold waveAt Stretch.wave; positivity
    exact ⟨(sub_le_sub (mul_le_mul_of_nonneg_right hc hw) le_rfl).trans
      (h.B21 _ ht).1, (h.B21 _ ht).2.trans
        (add_le_add (mul_le_mul_of_nonneg_right hC hw) le_rfl)⟩

end Gsqg.Plane.Core.Matrix
