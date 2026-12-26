module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A weighted estimate for a family of trajectories

We take one supremum over space and time with an exponential time weight.
Its finiteness is enough. In particular, the spatial supremum need not be
attained, measurable or differentiable as a function of time.
-/

@[expose] public section
noncomputable section
open Set Filter Real

namespace Gsqg.Plane.Seed

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c B D J K T : ℝ}

/-- Integrate a pointwise exponential bound for a derivative on a closed
time interval. The endpoints are treated using one-sided derivatives. -/
theorem exp_increment {H M t : ℝ} {g : ℝ → E} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, ∃ d, HasDerivWithinAt g d (Icc 0 t) s ∧
      ‖d‖ ≤ M * H * exp (H * s)) :
    ‖g t‖ ≤ ‖g 0‖ + M * (exp (H * t) - 1) := by
  choose! d hd hb using h
  have hc : ContinuousOn g (Icc 0 t) := HasDerivWithinAt.continuousOn hd
  have hd' (s : ℝ) (hs : s ∈ Ico 0 t) : HasDerivWithinAt g (d s) (Ici s) s :=
    (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  let F := fun s => ‖g 0‖ + M * (exp (H * s) - 1)
  have hF (s : ℝ) : HasDerivAt F (M * H * exp (H * s)) s := by
    convert! (((((hasDerivAt_id' s).const_mul H).exp).sub_const 1).const_mul M).const_add ‖g 0‖
      using 1
    ring
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary hc hd'
    (by simp [F]) hF (fun s hs => hb s (Ico_subset_Icc_self hs)) (right_mem_Icc.mpr ht)

/-- A time-dependent weight can be compared to its terminal value along
each trajectory with distortion at most J. At each time, any bound for
the weighted size of all members gives a bound for their derivatives. -/
theorem weighted_envelope (s : Set ι) (g : ℝ → ι → E) (w : ℝ → ι → ℝ)
    (hD : 0 ≤ D) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hw : ∀ t ∈ Icc 0 T, ∀ y ∈ s, 0 < w t y)
    (hcomp : ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 t, ∀ y ∈ s, w u y ≤ J * w t y)
    (hi : ∀ y ∈ s, c + ‖g 0 y‖ ≤ D * w 0 y)
    (hb : ∀ t ∈ Icc 0 T, ∀ y ∈ s, c + ‖g t y‖ ≤ B * w t y)
    (hd : ∀ t ∈ Icc 0 T, ∀ R : ℝ, 0 ≤ R →
      (∀ y ∈ s, c + ‖g t y‖ ≤ R * w t y) →
      ∀ y ∈ s, ∃ d, HasDerivWithinAt (fun u => g u y) d (Icc 0 T) t ∧
        ‖d‖ ≤ K * R * w t y) :
    ∀ t ∈ Icc 0 T, ∀ y ∈ s,
      c + ‖g t y‖ ≤ 2 * D * J * exp (2 * K * J * T) * w t y := by
  let H := 2 * K * J
  have hH : 0 ≤ H := by unfold H; positivity
  let S := {r : ℝ | 0 ≤ r ∧ ∀ t ∈ Icc 0 T, ∀ y ∈ s,
    c + ‖g t y‖ ≤ r * exp (H * t) * w t y}
  have hS : S.Nonempty := by
    refine ⟨max 0 B, le_max_left _ _, ?_⟩
    intro t ht y hy
    have ht' := one_le_exp (mul_nonneg hH ht.1)
    exact (hb t ht y hy).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_mul_of_one_le_right (le_max_left _ _) ht'))
        (hw t ht y hy).le)
  have hbS : BddBelow S := ⟨0, fun _ hr => hr.1⟩
  let M := sInf S
  have hM : 0 ≤ M := le_csInf hS fun _ hr => hr.1
  have hM' (t : ℝ) (ht : t ∈ Icc 0 T) (y : ι) (hy : y ∈ s) :
      c + ‖g t y‖ ≤ M * exp (H * t) * w t y := by
    rw [mul_assoc, ← div_le_iff₀ (mul_pos (exp_pos _) (hw t ht y hy))]
    apply le_csInf hS
    intro r hr
    rw [div_le_iff₀ (mul_pos (exp_pos _) (hw t ht y hy)), ← mul_assoc]
    exact hr.2 t ht y hy
  have improve : D * J + M / 2 ∈ S := by
    refine ⟨by positivity, ?_⟩
    intro t ht y hy
    have hwt := hw t ht y hy
    have hinc : ‖g t y‖ ≤ ‖g 0 y‖ + M / 2 * w t y * (exp (H * t) - 1) := by
      apply exp_increment (g := fun u => g u y) ht.1
      intro u hu
      have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
      obtain ⟨d,hder,hbound⟩ := hd u (sub hu) (M * exp (H * u)) (by positivity)
        (hM' u (sub hu)) y hy
      refine ⟨d, hder.mono sub, hbound.trans ?_⟩
      calc
        _ ≤ K * (M * exp (H * u)) * (J * w t y) :=
          mul_le_mul_of_nonneg_left (hcomp t ht u hu y hy) (by positivity)
        _ = _ := by unfold H; ring
    have hstart := (hi y hy).trans (mul_le_mul_of_nonneg_left
      (hcomp t ht 0 (left_mem_Icc.mpr ht.1) y hy) hD)
    have he := le_mul_of_one_le_right (mul_nonneg (mul_nonneg hD hJ) hwt.le)
      (one_le_exp (mul_nonneg hH ht.1))
    have hmw := mul_nonneg hM hwt.le
    linarith only [hinc,hstart,he,hmw]
  have hsmall : M ≤ 2 * D * J := by
    have h : M ≤ D * J + M / 2 := csInf_le hbS improve
    linarith
  intro t ht y hy
  exact (hM' t ht y hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hsmall (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hH))
      (exp_pos _).le (by positivity)) (hw t ht y hy).le)

/-- Backwards comparison of the weight along a path with at most linear
growth, without any bound on the spatial derivative of the velocity. -/
theorem backward_weight {X X' : ℝ → E} {u t : ℝ}
    (hK : 0 < K) (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 t)
    (hX : ∀ r ∈ Icc 0 T, HasDerivWithinAt X (X' r) (Icc 0 T) r)
    (hb : ∀ r ∈ Icc 0 T, ‖X' r‖ ≤ K * (1 + ‖X r‖)) :
    1 + ‖X u‖ ≤ exp (K * T) * (1 + ‖X t‖) := by
  let Y := fun r => X (t-r)
  let Y' := fun r => -(X' (t-r))
  have hm : MapsTo (fun r => t-r) (Icc 0 t) (Icc 0 T) :=
    fun _ hr => ⟨sub_nonneg.mpr hr.2, (sub_le_self _ hr.1).trans ht.2⟩
  have hc : ContinuousOn Y (Icc 0 t) :=
    (HasDerivWithinAt.continuousOn hX).comp (continuousOn_const.sub continuousOn_id) hm
  have hd (r : ℝ) (hr : r ∈ Ico 0 t) : HasDerivWithinAt Y (Y' r) (Ici r) r := by
    have h := (hX _ (hm (Ico_subset_Icc_self hr))).scomp r
      (((hasDerivAt_id r).const_sub t).hasDerivWithinAt (s := Icc 0 t)) hm
    simp only [Function.comp_def, one_smul, neg_smul] at h
    exact h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr)
  have hbound (r : ℝ) (hr : r ∈ Ico 0 t) : ‖Y' r‖ ≤ K * ‖Y r‖ + K := by
    unfold Y Y'
    rw [norm_neg]
    exact (hb _ (hm (Ico_subset_Icc_self hr))).trans_eq (by ring)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hd le_rfl hbound (t-u)
    ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  simp only [Y, sub_sub_cancel, sub_zero, gronwallBound_of_K_ne_0 hK.ne',
    div_self hK.ne', one_mul] at h
  have htime := exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((sub_le_self t hu.1).trans ht.2) hK.le)
  linarith only [h, mul_le_mul_of_nonneg_right htime (show 0 ≤ 1 + ‖X t‖ by positivity)]

end Gsqg.Plane.Seed
