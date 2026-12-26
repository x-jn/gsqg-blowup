module

public import Gsqg.Plane.Local.Separated
public import Gsqg.Plane.Local.Particle

/-!
# Estimates common to the inner and outer transported components

The decomposition refers to a single physical flow. The spatial gap
gives a useful alternative at each observation point. Either every
positive derivative of the outer scalar vanishes, or the core is
absent from a fixed disk around the point.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Gsqg.MixedDeriv
open scoped ContDiff Topology

namespace Gsqg.Plane.Local

variable {α S t A r δ B : ℝ} {F G f : Data} {x₀ : E} {θ φ ψ : ScalarPath}
    {u : VectorPath} {k m n : ℕ}

/-- Product coordinate bounds, with weights, control the true Euclidean
derivative tensors of the scalar. -/
theorem AtMost.physical_tensor (h : AtMost k m (pull f) A) (hA : 0 ≤ A)
    (hn : n ≤ m) (x : E) :
    (1 + ‖x‖^2)^k * ‖iteratedFDeriv ℝ n f x‖ ≤ 2^n * A := by
  have he : (f : E → ℝ) = pull f ∘ L.symm.toContinuousLinearMap := by
    funext z
    simp [pull]
  have hw := W_pos k (L.symm x)
  have hb := tensor_bound (smooth_pull f) n (L.symm x) (div_nonneg hA hw.le)
    (by
      intro p hp
      rw [Real.norm_eq_abs]
      exact (le_div_iff₀' hw).mpr (h p (hp.le.trans hn) _))
  have hd : ‖iteratedFDeriv ℝ n f x‖ ≤ ‖iteratedFDeriv ℝ n (pull f) (L.symm x)‖ := by
    conv_lhs => rw [he]
    rw [L.symm.toContinuousLinearMap.iteratedFDeriv_comp_right (smooth_pull f) x (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) Exterior.opNorm_L_symm
  rw [← mul_div_assoc] at hb
  have hh := (le_div_iff₀' hw).mp (hd.trans hb)
  rwa [W,Q_eq,L.apply_symm_apply] at hh

theorem passive_repr (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (hp : Passive S (pull G) (fun t => pull (ψ t)) (pullVelocity u))
    (ht : t ∈ Icc 0 S) :
    (ψ t : E → ℝ) = fun y => G ((physical ha hb h).backwardE t y) := by
  funext y
  have hi := congrFun ((physical ha hb h).pullback hp ht) (L.symm y)
  simpa only [pull,Function.comp_apply,L.apply_symm_apply,SmoothField.backwardE] using hi

theorem passive_sum (ha : 0 < α) (hb : α < 1) (h : Solves α (F+G) S θ u)
    (hc : Passive S (pull F) (fun t => pull (φ t)) (pullVelocity u))
    (hp : Passive S (pull G) (fun t => pull (ψ t)) (pullVelocity u))
    (ht : t ∈ Icc 0 S) : θ t = φ t + ψ t := by
  ext y
  rw [physical_backwardE ha hb h ht,add_apply,add_apply,passive_repr ha hb h hc ht,
    passive_repr ha hb h hp ht]

theorem split_velocity (ha : 0 < α) (hb : α < 1) (h : Solves α (F+G) S θ u)
    (hc : Passive S (pull F) (fun t => pull (φ t)) (pullVelocity u))
    (hp : Passive S (pull G) (fun t => pull (ψ t)) (pullVelocity u))
    (ht : t ∈ Icc 0 S) :
    u t = velocity α (φ t) + velocity α (ψ t) := by
  rw [(h.law t ht).eq_velocity, passive_sum ha hb h hc hp ht]
  funext y
  simp only [velocity,add_apply,add_smul,Pi.add_apply]
  exact integral_add (velocity_integrable ha hb _ _) (velocity_integrable ha hb _ _)

theorem outside_first (ha : 0 < α) (hb : α < 1) (h : Solves α (F+G) S θ u)
    (hs : Separated S F G r δ B x₀ u)
    (hp : Passive S (pull G) (fun t => pull (ψ t)) (pullVelocity u))
    (ht : t ∈ Icc 0 S) :
    AtMost 0 1 (pull (ψ t)) (max B (SchwartzMap.seminorm ℝ 0 0 G)) := by
  let p := physical ha hb h
  have hv (x : E) : ‖fderiv ℝ (ψ t) x‖ ≤ B := by
    rw [passive_repr ha hb h hp ht]
    exact (hs p t ht x).2.2
  have hg := grad_le ((norm_nonneg _).trans (hv 0)) hv
  intro w hw x
  rw [W_zero,one_mul]
  cases w with
  | nil =>
    rw [jet_nil,pull,← Real.norm_eq_abs,passive_repr ha hb h hp ht]
    exact (G.norm_le_seminorm ℝ _).trans (le_max_right ..)
  | cons i w =>
    have he : w = [] := by simpa using hw
    subst w
    exact (first_le_grad _ i _).trans (hg.trans (le_max_left ..))

theorem separated_core (ha : 0 < α) (hb : α < 1) (h : Solves α (F+G) S θ u)
    (hs : Separated S F G r δ B x₀ u)
    (hc : Passive S (pull F) (fun t => pull (φ t)) (pullVelocity u))
    (ht : t ∈ Icc 0 S) (x : E) (hx : r < ‖x - (physical ha hb h).forwardE t x₀‖) :
    φ t x = 0 := by
  rw [passive_repr ha hb h hc ht]
  exact (hs _ t ht x).1 hx

theorem outside_alternative (ha : 0 < α) (hb : α < 1) (h : Solves α (F+G) S θ u)
    (hs : Separated S F G r δ B x₀ u)
    (hc : Passive S (pull F) (fun t => pull (φ t)) (pullVelocity u))
    (hp : Passive S (pull G) (fun t => pull (ψ t)) (pullVelocity u))
    (ht : t ∈ Icc 0 S) (x : Point) :
    (∀ p : Word, 0 < p.length → jet p (pull (ψ t)) x = 0) ∨
    (∀ y : E, ‖L x-y‖ < δ → φ t y = 0) := by
  let X := (physical ha hb h).forwardE t x₀
  by_cases hx : ‖L x-X‖ < r + δ
  · left
    have he : pull (ψ t) =ᶠ[𝓝 x] fun _ => G x₀ := by
      have hl : Continuous (fun y => ‖L y-X‖) := (L.continuous.sub continuous_const).norm
      filter_upwards [(hl.tendsto x).eventually (gt_mem_nhds hx)] with y hy
      rw [pull,passive_repr ha hb h hp ht]
      exact (hs _ t ht _).2.1 hy
    intro p hp
    have hh := word_bound (smooth_pull (ψ t)) p x
    rw [(he.iteratedFDeriv ℝ p.length).eq_of_nhds,
      iteratedFDeriv_const_of_ne hp.ne',Pi.zero_apply,norm_zero] at hh
    exact norm_le_zero_iff.mp hh
  right
  intro y hy
  apply separated_core ha hb h hs hc ht y
  have ht' := norm_sub_le_norm_sub_add_norm_sub (L x) y X
  change r < ‖y-X‖
  linarith

end Gsqg.Plane.Local
