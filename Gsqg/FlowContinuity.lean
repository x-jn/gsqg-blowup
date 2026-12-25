module

public import Gsqg.Transport
public import Gsqg.OperatorBound
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

/-!
# Continuity of the backward characteristic in ou:local(ii) and ou:map

Only the reference velocity needs a Lipschitz estimate. Joint continuity
and periodicity give uniform velocity convergence on the entire slab. The
terminal point on the reference trajectory is evaluated at the perturbed
time before the backward Grönwall comparison.
-/

noncomputable section
open Set Filter Gsqg.Transport
open scoped NNReal Topology

namespace Gsqg.FlowContinuity

variable {S t α ε : ℝ} {K : ℝ≥0} {u v : Velocity} {X Y : ℝ → Point}

/-- A change of terminal time is permitted, including t = 0. -/
theorem backwards_bound (ht : t ∈ Icc 0 S) (hX : Trajectory S u X)
    (hY : Trajectory S v Y) (hK : ∀ r ∈ Icc 0 S, LipschitzWith K (u r))
    (hε : 0 ≤ ε) (he : ∀ r ∈ Icc 0 S, ∀ z, dist (u r z) (v r z) ≤ ε) :
    dist (X 0) (Y 0) ≤ gronwallBound (dist (X t) (Y t)) K ε S := by
  let F := fun r => X (t-r) - Y (t-r)
  let D := fun r => -(u (t-r) (X (t-r)) - v (t-r) (Y (t-r)))
  have hm : MapsTo (fun r => t-r) (Icc 0 t) (Icc 0 S) :=
    fun _ hr => ⟨sub_nonneg.mpr hr.2, (sub_le_self _ hr.1).trans ht.2⟩
  have hc : ContinuousOn F (Icc 0 t) :=
    ((HasDerivWithinAt.continuousOn hX).comp
      (continuousOn_const.sub continuousOn_id) hm).sub
    ((HasDerivWithinAt.continuousOn hY).comp
      (continuousOn_const.sub continuousOn_id) hm)
  have hd (r : ℝ) (hr : r ∈ Ico 0 t) : HasDerivWithinAt F (D r) (Ici r) r := by
    have hmem := hm (Ico_subset_Icc_self hr)
    have hsub := (hX _ hmem).sub (hY _ hmem)
    have hd' := hsub.scomp r (((hasDerivAt_id r).const_sub t).hasDerivWithinAt
      (s := Icc 0 t)) hm
    simp only [Function.comp_def, one_smul, neg_smul] at hd'
    exact hd'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr)
  have hb (r : ℝ) (hr : r ∈ Ico 0 t) : ‖D r‖ ≤ K * ‖F r‖ + ε := by
    have hp := hm (Ico_subset_Icc_self hr)
    unfold D F
    rw [norm_neg, ← dist_eq_norm, ← dist_eq_norm]
    exact (dist_triangle _ (u (t-r) (Y (t-r))) _).trans
      (add_le_add ((hK _ hp).dist_le_mul _ _) (he _ hp _))
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hd le_rfl hb t (right_mem_Icc.mpr ht.1)
  simp only [F,sub_self,sub_zero,← dist_eq_norm] at h
  exact h.trans (gronwallBound_mono dist_nonneg hε K.coe_nonneg ht.2)

theorem bound_continuous (K S : ℝ) :
    Continuous (fun p : ℝ × ℝ => gronwallBound p.1 K p.2 S) := by
  by_cases hK : K = 0
  · subst K
    simp only [gronwallBound_K0]
    fun_prop
  · simp only [gronwallBound_of_K_ne_0 hK]
    fun_prop

variable {P : Type*} [TopologicalSpace P]
variable {f : P → Field} {θ : P → Path} {U : P → Velocity}

/-- Joint continuity in the external parameter, terminal time and
terminal point. The external parameter space need not be compact. -/
theorem inverse_continuous (h : ∀ p, Solves α (f p) S (θ p) (U p))
    (hcont : Continuous fun p : (P × Icc 0 S) × Point => U p.1.1 p.1.2 p.2) :
    Continuous fun p : (P × Icc 0 S) × Point =>
      flow (h p.1.1) p.1.2 ⟨0,left_mem_Icc.mpr (h p.1.1).positive.le⟩ p.2 := by
  let _ : CompactSpace cell := isCompact_iff_compactSpace.mp Gradient.cell_compact
  let V : C(P × (Icc 0 S × cell), Point) :=
    ⟨fun p => U p.1 p.2.1 p.2.2, hcont.comp
      ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd.subtypeVal)⟩
  let W := V.curry
  have herr (p q : P) (r : ℝ) (hr : r ∈ Icc 0 S) (z : Point) :
      dist (U p r z) (U q r z) ≤ dist (W p) (W q) := by
    obtain ⟨x,hx,k,rfl⟩ := Quotient.exists_cell z
    rw [(h p).velocityPeriodic r hr, (h q).velocityPeriodic r hr]
    exact ContinuousMap.dist_apply_le_dist (f := W p) (g := W q) (⟨r,hr⟩,⟨x,hx⟩)
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨x,t⟩,z⟩
  obtain ⟨K,hK⟩ := uniform_lipschitz (h x)
  let X := tracePath (h x) t z
  have hx : Trajectory S (U x) X := trace_solves (h x) t z
  have hcx : Continuous fun s : Icc 0 S => X s :=
    continuousOn_iff_continuous_domRestrict.mp (HasDerivWithinAt.continuousOn hx)
  let D := fun p : (P × Icc 0 S) × Point => dist (X p.1.2) p.2
  let E := fun p : (P × Icc 0 S) × Point => dist (W x) (W p.1.1)
  have hD : Continuous D := (hcx.comp continuous_fst.snd).dist continuous_snd
  have hE : Continuous E := continuous_const.dist (W.continuous.comp continuous_fst.fst)
  have hlim := ((bound_continuous K S).comp (hD.prodMk hE)).tendsto ((x,t),z)
  simp only [Function.comp_apply, D, E, X, trace_start, dist_self,
    gronwallBound_ε0_δ0] at hlim
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hlim
  rintro ⟨⟨y,s⟩,w⟩
  rw [dist_comm]
  have hdist := backwards_bound s.property hx (trace_solves (h y) s w) hK
    dist_nonneg (herr x y)
  rw [trace_start] at hdist
  exact hdist

/-- If the family survives on the common slab as in ou:abs, uniform
closeness of initial values suffices for continuity of the velocity. The
comparison constant only involves the reference solution. -/
theorem velocity_continuous (hα : 0 < α) (h1 : α < 1)
    (h : ∀ p, Solves α (f p) S (θ p) (U p))
    (hf : Continuous fun p : P × Point => f p.1 p.2) :
    Continuous fun p : (P × Icc 0 S) × Point => U p.1.1 p.1.2 p.2 := by
  obtain ⟨C,_,hop⟩ := HeatBound.operator_bound hα h1
  let _ : CompactSpace cell := isCompact_iff_compactSpace.mp Gradient.cell_compact
  let F : C(P × cell, ℝ) :=
    ⟨fun p => f p.1 p.2, hf.comp (continuous_fst.prodMk continuous_snd.subtypeVal)⟩
  let W := F.curry
  have hm (x y : P) (z : Point) (hz : z ∈ cell) :
      |f x z - f y z| ≤ dist (W x) (W y) := by
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist (f := W x) (g := W y) ⟨z,hz⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨x,t⟩,z⟩
  obtain ⟨B,hB⟩ := Uniqueness.comparison_constant hop (h x)
  let D := fun p : (P × Icc 0 S) × Point =>
    C * (dist (W x) (W p.1.1) * Real.exp (B * p.1.2))
  let E := fun p : (P × Icc 0 S) × Point => dist (U x p.1.2 p.2) (U x t z)
  have hd : Continuous D := by unfold D; fun_prop
  have he : Continuous E := by
    have hu : Continuous (fun p : (P × Icc 0 S) × Point => U x p.1.2 p.2) :=
      (h x).velocitySmooth.continuousOn.comp_continuous
        (continuous_fst.snd.subtypeVal.prodMk continuous_snd) (fun p => ⟨p.1.2.property,trivial⟩)
    exact hu.dist continuous_const
  have ht := (hd.add he).tendsto ((x,t),z)
  simp only [Pi.add_apply,D,E,dist_self,zero_mul,mul_zero,zero_add] at ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ ht
  rintro ⟨⟨y,s⟩,w⟩
  refine (dist_triangle _ (U x s w) _).trans (add_le_add ?_ le_rfl)
  change dist (U y s w) (U x s w) ≤ C * (dist (W x) (W y) * Real.exp (B * s))
  obtain ⟨a,ha,k,rfl⟩ := Quotient.exists_cell w
  rw [(h y).velocityPeriodic s s.property, (h x).velocityPeriodic s s.property,
    dist_comm, dist_eq_norm]
  exact Uniqueness.velocity_bound hop (h x) (h y) s.property _
    (fun b _ => hB (h y) _ (hm x y) s s.property b) a ha

theorem inverse_of_initial (hα : 0 < α) (h1 : α < 1)
    (h : ∀ p, Solves α (f p) S (θ p) (U p))
    (hf : Continuous fun p : P × Point => f p.1 p.2) :
    Continuous fun p : (P × Icc 0 S) × Point =>
      flow (h p.1.1) p.1.2 ⟨0,left_mem_Icc.mpr (h p.1.1).positive.le⟩ p.2 :=
  inverse_continuous h (velocity_continuous hα h1 h hf)

/-- The passive profiles in the map of §6 share the inverse flow. -/
theorem passive_continuous (hα : 0 < α) (h1 : α < 1)
    (h : ∀ p, Solves α (f p) S (θ p) (U p))
    (hf : Continuous fun p : P × Point => f p.1 p.2)
    {q : P → Field} (hq : Continuous fun p : P × Point => q p.1 p.2) :
    Continuous fun p : (P × Icc 0 S) × Point => q p.1.1
      (flow (h p.1.1) p.1.2 ⟨0,left_mem_Icc.mpr (h p.1.1).positive.le⟩ p.2) :=
  hq.comp (continuous_fst.fst.prodMk (inverse_of_initial hα h1 h hf))

end Gsqg.FlowContinuity
