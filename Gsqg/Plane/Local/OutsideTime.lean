module

public import Gsqg.Plane.Local.OutsideBounds
public import Gsqg.Plane.Local.FarField

/-!
# Time estimates outside the moving core

The scalar agrees locally with its outer component. For the velocity, the
field of the core is estimated in material coordinates, and the outer part
is controlled by the weighted difference of the transported scalars. The
same constant works for all closed subintervals of the prescribed horizon.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Metric
open scoped Topology ContDiff

namespace Gsqg.Plane.Local

variable {α S t r δ B d A : ℝ} {F G f g : Data} {θ φ ψ : ScalarPath}
    {u : VectorPath} {x₀ : E} {m : ℕ}

/-- A weighted word bound controls the entire velocity tensor. -/
theorem AtMost.velocity_tensor (ha : 0 < α) (hb : α < 1) (hA : 0 ≤ A)
    (h : AtMost 2 m (pull f) A) (x : E) :
    ‖iteratedFDeriv ℝ m (velocity α f) x‖ ≤ Comparison.constant α * (2^m * A) := by
  apply ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (Comparison.constant_pos ha hb).le (by positivity))
  intro v
  rw [velocity_iterated ha hb, mul_assoc]
  apply Comparison.norm_velocity ha hb
  intro y
  rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ m f y).le_opNorm v)
    (Comparison.weight_pos y).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.physical_tensor hA le_rfl y) (by positivity)

/-- Pointwise difference of the scalar and velocity tensors at the same
order, expressed in terms of a single weighted scalar difference. -/
theorem AtMost.tensor_differences (ha : 0 < α) (hb : α < 1) (hA : 0 ≤ A)
    (h : AtMost 2 m (pull (f-g)) A) (x : E) :
    ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m g x‖ ≤ 2^m * A ∧
    ‖iteratedFDeriv ℝ m (velocity α f) x - iteratedFDeriv ℝ m (velocity α g) x‖ ≤
      Comparison.constant α * (2^m * A) := by
  constructor
  · rw [← iteratedFDeriv_sub_apply (f.smooth m).contDiffAt (g.smooth m).contDiffAt]
    exact (le_mul_of_one_le_left (norm_nonneg _) (Comparison.one_le_weight x)).trans
      (h.physical_tensor hA le_rfl x)
  · have hs (a : Data) : ContDiffAt ℝ m (velocity α a) x :=
      ((velocity_smooth ha hb a).of_le (by simp)).contDiffAt
    have he : velocity α (f-g) = velocity α f - velocity α g :=
      funext (Comparison.velocity_sub ha hb g f)
    rw [← iteratedFDeriv_sub_apply (hs _) (hs _), ← he]
    exact h.velocity_tensor ha hb hA x

/-- At a positive distance from the moving core the scalar germs coincide. -/
theorem outside_scalar_germ (ha : 0 < α) (hb : α < 1) (hd : 0 < d)
    (h : Solves α (F+G) S θ u) (hs : Separated S F G r δ B x₀ u)
    (hc : Passive S (pull F) (fun t => pull (φ t)) (pullVelocity u))
    (hp : Passive S (pull G) (fun t => pull (ψ t)) (pullVelocity u))
    (ht : t ∈ Icc 0 S) {x : E}
    (hx : r + d ≤ ‖x - (physical ha hb h).forwardE t x₀‖) :
    (∀ y, ‖x-y‖ < d → φ t y = 0) ∧ (θ t : E → ℝ) =ᶠ[𝓝 x] ψ t := by
  have hz (y : E) (hy : ‖x-y‖ < d) : φ t y = 0 := by
    apply separated_core ha hb h hs hc ht y
    linarith [norm_sub_le_norm_sub_add_norm_sub x y ((physical ha hb h).forwardE t x₀)]
  refine ⟨hz, ?_⟩
  filter_upwards [ball_mem_nhds x hd] with y hy
  have hy' : ‖x-y‖ < d := by rw [norm_sub_rev, ← dist_eq_norm]; exact hy
  rw [passive_sum ha hb h hc hp ht, add_apply, hz y hy', zero_add]

/-- The outer time coefficient is `A`. The other coefficient measures
the speed at which the inner component can change its far field. -/
def outsideTimeBound (α d : ℝ) (F G : Data) (m : ℕ) (A : ℝ) : ℝ :=
  max (2^m * A) (farKernelBound α d (m+1) * (∫ y, ‖F y‖) * datumSize α (F+G) +
    Comparison.constant α * (2^m * A))

theorem outsideTimeBound_nonneg (α d : ℝ) (F G : Data) (m : ℕ) (hA : 0 ≤ A) :
    0 ≤ outsideTimeBound α d F G m A :=
  le_max_of_le_left (by positivity)

/-- A bound at two times, using only the weighted outer difference at
those times and separation from the core along the intervening flow. -/
theorem outside_total_le (ha : 0 < α) (hb : α < 1) (hd : 0 < d) (hA : 0 ≤ A)
    (h : Solves α (F+G) S θ u) (hs : Separated S F G r δ B x₀ u)
    (hc : Passive S (pull F) (fun t => pull (φ t)) (pullVelocity u))
    (hp : Passive S (pull G) (fun t => pull (ψ t)) (pullVelocity u))
    (x : E) (hx : ∀ q ∈ Icc 0 S, r + d ≤ ‖x - (physical ha hb h).forwardE q x₀‖)
    {s : ℝ} (hsi : s ∈ Icc 0 S) (hti : t ∈ Icc 0 S)
    (hw : AtMost 2 m (pull (ψ s - ψ t)) (A * |s-t|)) :
    ‖iteratedFDeriv ℝ m (θ s) x - iteratedFDeriv ℝ m (θ t) x‖ ≤
      outsideTimeBound α d F G m A * |s-t| ∧
    ‖iteratedFDeriv ℝ m (u s) x - iteratedFDeriv ℝ m (u t) x‖ ≤
      outsideTimeBound α d F G m A * |s-t| := by
  have he (q : ℝ) (hq : q ∈ Icc 0 S) :=
    outside_scalar_germ ha hb hd h hs hc hp hq (hx q hq)
  obtain ⟨hθ, hv⟩ := hw.tensor_differences ha hb (mul_nonneg hA (abs_nonneg _)) x
  constructor
  · rw [((he s hsi).2.iteratedFDeriv ℝ m).eq_of_nhds,
      ((he t hti).2.iteratedFDeriv ℝ m).eq_of_nhds]
    rw [← mul_assoc] at hθ
    exact hθ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · have hi := far_velocity_time_le ha hb hd m h F hc x (fun q hq => (he q hq).1) hsi hti
    have hd' (g : Data) : ContDiffAt ℝ m (velocity α g) x :=
      ((velocity_smooth ha hb g).of_le (by simp)).contDiffAt
    rw [split_velocity ha hb h hc hp hsi, split_velocity ha hb h hc hp hti,
      iteratedFDeriv_add_apply (hd' _) (hd' _), iteratedFDeriv_add_apply (hd' _) (hd' _),
      add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add hi hv).trans ?_)
    rw [← mul_assoc (2^m : ℝ) A, ← mul_assoc (Comparison.constant α), ← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

/-- Uniform Lipschitz dependence in time, with a single constant for both
physical tensors and every separated observation point up to the horizon. -/
theorem outside_total {α r δ B T : ℝ} {F G : Data} {x₀ : E}
    (ha : 0 < α) (hb : α < 1) (hr : 0 < r) (hd : 0 < δ) (hB : 0 ≤ B)
    (hT : 0 < T) {d : ℝ} (hd' : 0 < d) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ} {θ : ScalarPath} {u : VectorPath}
      (h : Solves α (F+G) S θ u) (_hl : S ≤ T) (_hs : Separated S F G r δ B x₀ u) (x : E),
      (∀ t ∈ Icc 0 S, r + d ≤ ‖x - (physical ha hb h).forwardE t x₀‖) →
      ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
      ‖iteratedFDeriv ℝ m (θ s) x - iteratedFDeriv ℝ m (θ t) x‖ ≤ C * |s-t| ∧
      ‖iteratedFDeriv ℝ m (u s) x - iteratedFDeriv ℝ m (u t) x‖ ≤ C * |s-t| := by
  obtain ⟨A,hA,hm⟩ := outside_time (F := F) (G := G) (x₀ := x₀) ha hb hr hd hB hT 2 m
  refine ⟨_, outsideTimeBound_nonneg α d F G m hA, ?_⟩
  intro S θ u h hl hs x hx s hsi t hti
  obtain ⟨φ,_,hc⟩ := exists_passive_path ha hb h F
  obtain ⟨ψ,hψ,hp⟩ := exists_passive_path ha hb h G
  exact outside_total_le ha hb hd' hA h hs hc hp x hx hsi hti
    (hm h hl hs hp hψ s hsi t hti)

end Gsqg.Plane.Local
