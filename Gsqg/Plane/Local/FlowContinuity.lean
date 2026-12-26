module

public import Gsqg.Plane.Local.PhysicalFlow
public import Gsqg.Plane.Local.Comparison
public import Gsqg.FlowContinuity

/-!
# Continuous dependence of the planar characteristics

A single reference Lipschitz bound controls perturbations in either
direction of time. Uniform convergence of the velocities on the whole
plane follows from the comparison of the scalar solutions.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped NNReal Topology

namespace Gsqg.Plane.Local

variable {α S t ε : ℝ} {v w : Velocity} {X : Type*} [TopologicalSpace X]

/-- For equal initial or terminal points the same Grönwall bound applies
to the forward and backward characteristic. -/
theorem SmoothField.dist_pair (h : SmoothField S v) (k : SmoothField S w)
    {D : ℝ≥0} (hD : ∀ r ∈ Icc 0 S, LipschitzWith D (v r))
    (hε : 0 ≤ ε) (he : ∀ r ∈ Icc 0 S, ∀ z, dist (v r z) (w r z) ≤ ε)
    (ht : t ∈ Icc 0 S) (x : Point) :
    dist (h.forward t x, h.backward t x) (k.forward t x, k.backward t x) ≤
      gronwallBound 0 D ε S := by
  rw [Prod.dist_eq]
  apply max_le
  · have hX := h.forward_trajectory x
    have hY := k.forward_trajectory x
    have hdist := dist_le_of_approx_trajectories_ODE_of_mem
      (f := fun r => h.forward r x) (g := fun r => k.forward r x)
      (f' := fun r => v r (h.forward r x)) (g' := fun r => w r (k.forward r x))
      (v := v) (s := fun _ => univ) (εf := 0) (εg := ε) (δ := 0)
      (fun r hr => (hD r (Ico_subset_Icc_self hr)).lipschitzOnWith)
      (HasDerivWithinAt.continuousOn hX)
      (fun r hr => (hX r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hr))
      (fun _ _ => (dist_self _).le) (fun _ _ => trivial)
      (HasDerivWithinAt.continuousOn hY)
      (fun r hr => (hY r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hr))
      (fun r hr => (dist_comm _ _).trans_le (he r (Ico_subset_Icc_self hr) _))
      (fun _ _ => trivial)
      (by rw [h.forward_zero, k.forward_zero, dist_self]) t ht
    rw [zero_add, sub_zero] at hdist
    exact hdist.trans (gronwallBound_mono le_rfl hε D.coe_nonneg ht.2)
  · have hd := Gsqg.FlowContinuity.backwards_bound ht
      (h.forward_trajectory (h.backward t x)) (k.forward_trajectory (k.backward t x))
      hD hε he
    rw [h.right_inverse t, k.right_inverse t, dist_self, h.forward_zero, k.forward_zero] at hd
    exact hd

private theorem small_bound (D S : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, gronwallBound 0 D δ S < ε := by
  have hc := (gronwallBound_continuous_ε 0 D S).continuousAt (x := 0)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  have he := hd (show dist (δ/2) 0 < δ by
    rw [Real.dist_0_eq_abs, abs_of_pos (by positivity)]
    linarith)
  rw [gronwallBound_ε0_δ0, Real.dist_0_eq_abs] at he
  exact ⟨δ/2, by positivity, (le_abs_self _).trans_lt he⟩

/-- Joint continuity requires no compactness assumption on the parameter. -/
theorem SmoothField.continuous_pair {V : X → Velocity} (h : ∀ a, SmoothField S (V a))
    (hu : ∀ a, ∀ δ > (0 : ℝ), ∀ᶠ b in 𝓝 a, ∀ r ∈ Icc 0 S, ∀ z,
      dist (V a r z) (V b r z) ≤ δ) :
    Continuous (fun p : X × Icc (0 : ℝ) S × Point =>
      ((h p.1).forward p.2.1 p.2.2, (h p.1).backward p.2.1 p.2.2)) := by
  let Y := X × Icc (0 : ℝ) S × Point
  let F := fun (a : X) (p : Y) =>
    ((h a).forward p.2.1 p.2.2, (h a).backward p.2.1 p.2.2)
  rw [continuous_iff_continuousAt]
  intro p
  let a := p.1
  obtain ⟨D,hD⟩ := (h a).lipschitz
  have hr : Continuous (F a) :=
    ((h a).forward_smooth.continuousOn.prodMk (h a).backward_smooth.continuousOn).comp_continuous
      (continuous_snd.fst.subtypeVal.prodMk continuous_snd.snd)
      (fun q => ⟨q.2.1.property,trivial⟩)
  change Tendsto (fun q : Y => F q.1 q) (𝓝 p) (𝓝 (F a p))
  apply (hr.tendsto p).congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := small_bound D S hε
  have hp : Tendsto (fun q : Y => q.1) (𝓝 p) (𝓝 a) := continuous_fst.tendsto p
  filter_upwards [hp.eventually (hu a δ hδ)] with q hq
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]
  exact ((h a).dist_pair (h q.1) hD hδ.le hq q.2.1.property q.2.2).trans_lt hb

section Physical
variable {f : X → Data} {θ : X → ScalarPath} {u : X → VectorPath}

/-- The comparison estimate in the product chart used by the flow. -/
theorem uniform_pullVelocity (ha : 0 < α) (hb : α < 1)
    (hf : Continuous f) (h : ∀ a, Solves α (f a) S (θ a) (u a)) (a : X)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b in 𝓝 a, ∀ t ∈ Icc 0 S, ∀ z,
      dist (pullVelocity (u a) t z) (pullVelocity (u b) t z) ≤ δ := by
  obtain ⟨η,hη,hlin⟩ := Metric.continuousAt_iff.mp
    (L.symm.continuous.continuousAt (x := 0)) δ hδ
  filter_upwards [uniform_values ha hb hf h a η hη] with b hb'
  intro t ht z
  have he := hlin (x := u b t (L z) - u a t (L z)) (by
    rw [dist_zero_right]
    exact (hb' t ht (L z)).2)
  rw [map_sub, map_zero, dist_zero_right, ← dist_eq_norm, dist_comm] at he
  exact he.le

theorem continuous_forward (ha : 0 < α) (hb : α < 1)
    (hf : Continuous f) (h : ∀ a, Solves α (f a) S (θ a) (u a)) :
    Continuous (fun p : X × Icc (0 : ℝ) S × Point =>
      (physical ha hb (h p.1)).forward p.2.1 p.2.2) :=
  (SmoothField.continuous_pair (fun a => physical ha hb (h a))
    (uniform_pullVelocity ha hb hf h)).fst

theorem continuous_backward (ha : 0 < α) (hb : α < 1)
    (hf : Continuous f) (h : ∀ a, Solves α (f a) S (θ a) (u a)) :
    Continuous (fun p : X × Icc (0 : ℝ) S × Point =>
      (physical ha hb (h p.1)).backward p.2.1 p.2.2) :=
  (SmoothField.continuous_pair (fun a => physical ha hb (h a))
    (uniform_pullVelocity ha hb hf h)).snd

/-- The chosen flows are clamped at both time faces, so their evaluation is
also jointly continuous in an unrestricted real time variable. -/
theorem continuous_flow_real (ha : 0 < α) (hb : α < 1)
    (hf : Continuous f) (h : ∀ a, Solves α (f a) S (θ a) (u a))
    (hS : 0 ≤ S) :
    Continuous (fun p : X × Z => ((physical ha hb (h p.1)).forward p.2.1 p.2.2,
      (physical ha hb (h p.1)).backward p.2.1 p.2.2)) := by
  let F : X × Z → X × Icc (0 : ℝ) S × Point :=
    fun p => (p.1,projIcc 0 S hS p.2.1,p.2.2)
  have hc : Continuous F := by unfold F; fun_prop
  refine (((continuous_forward ha hb hf h).prodMk
    (continuous_backward ha hb hf h)).comp hc).congr ?_
  intro p
  let v := physical ha hb (h p.1)
  let t := projIcc 0 S hS p.2.1
  change (v.forward t p.2.2, v.backward t p.2.2) =
    (v.forward p.2.1 p.2.2, v.backward p.2.1 p.2.2)
  rw [v.forward_eq t.property, v.backward_eq t.property]
  rfl

end Physical

end Gsqg.Plane.Local
