module

public import Gsqg.Plane.Local.FarField.Spatial

/-!
# Time continuity of the velocity away from a transported source

Changing variables to the initial particle labels fixes the scalar and
the measure in the integral. For every nonzero label the entire trajectory
avoids the observation ball. The time difference of the kernel is controlled
by one additional spatial derivative and the speed of that trajectory.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory

namespace Gsqg.Plane.Local

variable {α r S s t : ℝ} {f : Data} {θ φ : ScalarPath} {u : VectorPath}

/-- A derivative bound along the actual curve only requires separation
along that curve. No condition is imposed on chords of its image. -/
theorem far_kernel_time (ha : 0 < α) (hb : α < 1) (hr : 0 < r) (n : ℕ)
    {Y Y' : ℝ → E} (hY : ∀ t ∈ Icc 0 S, HasDerivWithinAt Y (Y' t) (Icc 0 S) t)
    {V : ℝ} (hV : ∀ t ∈ Icc 0 S, ‖Y' t‖ ≤ V)
    (x : E) (hz : ∀ t ∈ Icc 0 S, r ≤ ‖x - Y t‖)
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) :
    ‖iteratedFDeriv ℝ n (kernel α) (x - Y s) - iteratedFDeriv ℝ n (kernel α) (x - Y t)‖ ≤
      farKernelBound α r (n+1) * V * |s-t| := by
  let K := iteratedFDeriv ℝ n (kernel α)
  have hd (q : ℝ) (hq : q ∈ Icc 0 S) :
      HasDerivWithinAt (fun τ => K (x - Y τ))
        (fderiv ℝ K (x - Y q) (-(Y' q))) (Icc 0 S) q := by
    have hn : x - Y q ≠ 0 := norm_pos_iff.mp (hr.trans_le (hz q hq))
    have hk : DifferentiableAt ℝ K (x - Y q) :=
      (kernel_smooth_off_zero α hn).differentiableAt_iteratedFDeriv (by simp)
    exact hk.hasFDerivAt.comp_hasDerivWithinAt q ((hY q hq).const_sub x)
  have hm (q : ℝ) (hq : q ∈ Icc 0 S) :
      ‖fderiv ℝ K (x - Y q) (-(Y' q))‖ ≤ farKernelBound α r (n+1) * V := by
    refine ((fderiv ℝ K (x - Y q)).le_opNorm _).trans ?_
    rw [norm_neg, show ‖fderiv ℝ K (x - Y q)‖ =
      ‖iteratedFDeriv ℝ (n+1) (kernel α) (x - Y q)‖ from norm_fderiv_iteratedFDeriv]
    exact mul_le_mul (far_kernel_bound ha hb hr _ (hz q hq)) (hV q hq)
      (norm_nonneg _) (farKernelBound_nonneg _ hr _)
  exact (convex_Icc (0 : ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le hd hm ht hs

/-- The same forward flow transports every passive component. -/
theorem passive_forwardE (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    {F : Data} (hp : Passive S (pull F) (fun t => pull (φ t)) (pullVelocity u))
    (ht : t ∈ Icc 0 S) (y : E) : φ t ((physical ha hb h).forwardE t y) = F y := by
  simpa only [pull, SmoothField.forwardE, L.apply_symm_apply] using
    (physical ha hb h).forward_transport hp ht (L.symm y)

/-- Absolutely convergent integral over the initial labels. -/
theorem far_velocity_material (ha : 0 < α) (hb : α < 1) (hr : 0 < r) (n : ℕ)
    (h : Solves α f S θ u) {F : Data}
    (hp : Passive S (pull F) (fun t => pull (φ t)) (pullVelocity u))
    (ht : t ∈ Icc 0 S) (x : E) (hz : ∀ y, ‖x-y‖ < r → φ t y = 0) :
    Integrable (fun y => F y • iteratedFDeriv ℝ n (kernel α)
      (x - (physical ha hb h).forwardE t y)) ∧
    iteratedFDeriv ℝ n (velocity α (φ t)) x =
      ∫ y, F y • iteratedFDeriv ℝ n (kernel α) (x - (physical ha hb h).forwardE t y) := by
  let T := (physical ha hb h).forwardE t
  let g := fun y => φ t y • iteratedFDeriv ℝ n (kernel α) (x-y)
  have hT : MeasurePreserving T :=
    (physical ha hb h).forwardE_preserving (physical_div ha hb h) t
  have hi : Integrable g := far_velocity_integrable ha hb hr n (φ t) x hz
  have he : g ∘ T = fun y => F y • iteratedFDeriv ℝ n (kernel α) (x - T y) := by
    funext y
    simp only [Function.comp_apply, g, T, passive_forwardE ha hb h hp ht]
  rw [← he, far_velocity_integral ha hb hr n (φ t) x hz]
  refine ⟨hT.integrable_comp_of_integrable hi, ?_⟩
  calc
    _ = ∫ y, g y ∂(Measure.map T volume) := by rw [hT.map_eq]
    _ = _ := integral_map hT.measurable.aemeasurable (by
      rw [hT.map_eq]
      exact hi.aestronglyMeasurable)

/-- A uniform time estimate in terms of the mass of the passive component
and the initial speed bound of the entire solution. -/
theorem far_velocity_time_le (ha : 0 < α) (hb : α < 1) (hr : 0 < r) (n : ℕ)
    (h : Solves α f S θ u) (F : Data)
    (hp : Passive S (pull F) (fun t => pull (φ t)) (pullVelocity u))
    (x : E) (hz : ∀ q ∈ Icc 0 S, ∀ y, ‖x-y‖ < r → φ q y = 0)
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) :
    ‖iteratedFDeriv ℝ n (velocity α (φ s)) x - iteratedFDeriv ℝ n (velocity α (φ t)) x‖ ≤
      farKernelBound α r (n+1) * (∫ y, ‖F y‖) * datumSize α f * |s-t| := by
  let H := physical ha hb h
  let K := iteratedFDeriv ℝ n (kernel α)
  let B := farKernelBound α r (n+1) * datumSize α f * |s-t|
  have hm (y : E) : ‖F y • K (x - H.forwardE s y) - F y • K (x - H.forwardE t y)‖ ≤
      B * ‖F y‖ := by
    rw [← smul_sub, norm_smul, mul_comm]
    by_cases hy : F y = 0
    · rw [hy, norm_zero, mul_zero, mul_zero]
    have hsep (q : ℝ) (hq : q ∈ Icc 0 S) : r ≤ ‖x - H.forwardE q y‖ := by
      by_contra! hlt
      exact hy ((passive_forwardE ha hb h hp hq y).symm.trans (hz q hq _ hlt))
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact far_kernel_time ha hb hr n (H.forwardE_trajectory y)
      (fun q hq => physical_velocity_bound ha hb h hq _) x hsep hs ht
  obtain ⟨hi,he⟩ := far_velocity_material ha hb hr n h hp hs x (hz s hs)
  obtain ⟨hj,hj'⟩ := far_velocity_material ha hb hr n h hp ht x (hz t ht)
  rw [he, hj', ← integral_sub hi hj]
  refine (norm_integral_le_of_norm_le (F.integrable.norm.const_mul B)
    (Eventually.of_forall hm)).trans_eq ?_
  rw [integral_const_mul]
  unfold B
  ring

theorem far_velocity_time (ha : 0 < α) (hb : α < 1) (hr : 0 < r) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ} {f : Data} {θ : ScalarPath} {u : VectorPath}
      (_h : Solves α f S θ u) (F : Data) {φ : ScalarPath}
      (_hp : Passive S (pull F) (fun t => pull (φ t)) (pullVelocity u)) (x : E),
      (∀ t ∈ Icc 0 S, ∀ y, ‖x-y‖ < r → φ t y = 0) →
      ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
      ‖iteratedFDeriv ℝ n (velocity α (φ s)) x - iteratedFDeriv ℝ n (velocity α (φ t)) x‖ ≤
        C * (∫ y, ‖F y‖) * datumSize α f * |s-t| :=
  ⟨_, farKernelBound_nonneg α hr (n+1),
    fun {_ _ _ _} h F {_} hp x hz _ hs _ ht =>
      far_velocity_time_le ha hb hr n h F hp x hz hs ht⟩

end Gsqg.Plane.Local
