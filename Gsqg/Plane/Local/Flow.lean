module

public import Gsqg.Plane.Local.Basic
public import Gsqg.FlowSmooth

/-!
# Passive transport on a planar slab

The closed-slab characteristic construction of `Gsqg.FrozenTransport`
and `Gsqg.FlowSmooth` uses uniform bounds on the velocity and its spatial
derivative. Here those bounds are provided directly on the whole plane.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff NNReal

namespace Gsqg.Plane.Local

open Gsqg.Transport

variable {S t : ℝ} {v : Velocity} {f : Field} {X Y : ℝ → Point}

/-- A single Lipschitz constant works up to both time faces. -/
theorem spatial_lipschitz (hv : ContDiffOn ℝ ∞ v.uncurry (Slab S)) {M : ℝ}
    (hm : ∀ t ∈ Icc 0 S, ∀ x, ‖v t x‖ ≤ M ∧ ‖fderiv ℝ (v t) x‖ ≤ M) :
    ∀ r ∈ Icc 0 S, LipschitzWith M.toNNReal (v r) := by
  intro r hr
  refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) ?_ (fun x => ?_)
  · exact (hv.comp_contDiff ((contDiff_const (c := r)).prodMk contDiff_id)
      (fun _ => ⟨hr, trivial⟩)).differentiable (by simp)
  · exact (hm r hr x).2.trans (Real.le_coe_toNNReal M)

/-- A characteristic through a point at any time of the closed slab. -/
theorem trajectory (hS : 0 < S) (hv : ContDiffOn ℝ ∞ v.uncurry (Slab S)) {M : ℝ}
    (hm : ∀ t ∈ Icc 0 S, ∀ x, ‖v t x‖ ≤ M ∧ ‖fderiv ℝ (v t) x‖ ≤ M)
    (ht : t ∈ Icc 0 S) (x : Point) :
    ∃ X, Trajectory S v X ∧ X t = x := by
  let K := M.toNNReal
  have hp : IsPicardLindelof v ⟨t,ht⟩ x (K * S.toNNReal) 0 K K := by
    refine ⟨fun r hr => (spatial_lipschitz hv hm r hr).lipschitzOnWith,
      fun z _ => hv.continuousOn.uncurry_right z trivial,
      fun r hr z _ => (hm r hr z).1.trans (Real.le_coe_toNNReal M), ?_⟩
    change (K : ℝ) * max (S - t) (t - 0) ≤ (↑(K * S.toNNReal) : ℝ) - ↑(0 : ℝ≥0)
    rw [NNReal.coe_mul, Real.coe_toNNReal S hS.le, NNReal.coe_zero, sub_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ ht.1) ht.2) K.coe_nonneg
  obtain ⟨Z,hZ,hZ'⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨Z,hZ',hZ⟩

/-- Initial positions agree when two characteristics meet. -/
theorem initial_eq_of_meet {K : ℝ≥0} (hK : ∀ r ∈ Icc 0 S, LipschitzWith K (v r))
    (ht : t ∈ Icc 0 S) (hX : Trajectory S v X) (hY : Trajectory S v Y)
    (he : X t = Y t) : X 0 = Y 0 := by
  have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have hXt : Trajectory t v X := fun r hr => (hX r (hsub hr)).mono hsub
  have hYt : Trajectory t v Y := fun r hr => (hY r (hsub hr)).mono hsub
  have hd := inverse_distance ht.1 hXt hYt (continuousOn_const (c := (K : ℝ)))
    (fun _ _ => K.coe_nonneg) (fun r hr x y => by
      simpa only [dist_eq_norm] using (hK r (hsub hr)).dist_le_mul x y)
  simpa [he, sub_eq_zero] using hd

/-- Joint smoothness of a family of trajectories between any two smoothly
varying times. Only the value at the starting time must depend smoothly on
the parameter. No continuity hypothesis on the chosen trajectories is needed. -/
theorem flow_joint {u : Velocity} (hS : 0 < S) (hu : ContDiffOn ℝ ∞ u.uncurry (Slab S))
    {K : ℝ≥0} (hK : ∀ t ∈ Icc 0 S, LipschitzWith K (u t))
    {X : (ℝ × Point) → ℝ → Point} (hX : ∀ p ∈ Slab S, Trajectory S u (X p))
    {a b : (ℝ × Point) → ℝ} (ha : ContDiffOn ℝ ∞ a (Slab S))
    (hb : ContDiffOn ℝ ∞ b (Slab S)) (hai : MapsTo a (Slab S) (Icc 0 S))
    (hbi : MapsTo b (Slab S) (Icc 0 S))
    (hinit : ContDiffOn ℝ ∞ (fun p => X p (a p)) (Slab S)) :
    ContDiffOn ℝ ∞ (fun p => X p (b p)) (Slab S) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * (K : ℝ) * S) (show (1:ℝ) < 2 by norm_num)
  refine FlowSmooth.joint_dyadic hu hS hK hX ha hb hai hbi hinit n fun p hmem => ?_
  obtain ⟨ha₁, ha₂⟩ := hai hmem
  obtain ⟨hb₁, hb₂⟩ := hbi hmem
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    (by positivity : 0 ≤ 2 * (K : ℝ))).trans hn.le

/-- Select a characteristic through each space-time point, with a jointly
smooth map back to its initial position. -/
theorem backwards (hS : 0 < S) (hv : ContDiffOn ℝ ∞ v.uncurry (Slab S)) {M : ℝ}
    (hm : ∀ t ∈ Icc 0 S, ∀ x, ‖v t x‖ ≤ M ∧ ‖fderiv ℝ (v t) x‖ ≤ M) :
    ∃ Z : ℝ × Point → ℝ → Point,
      (∀ p ∈ Slab S, Trajectory S v (Z p)) ∧
      (∀ p ∈ Slab S, Z p p.1 = p.2) ∧
      ContDiffOn ℝ ∞ (fun p => Z p 0) (Slab S) := by
  classical
  have aux (p : ℝ × Point) : ∃ Z, p ∈ Slab S → Trajectory S v Z ∧ Z p.1 = p.2 := by
    by_cases hp : p ∈ Slab S
    · obtain ⟨Z,hZ⟩ := trajectory hS hv hm hp.1 p.2
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨0,fun hq => (hp hq).elim⟩
  choose Z hZ using aux
  have hX : ∀ p ∈ Slab S, Trajectory S v (Z p) := fun p hp => (hZ p hp).1
  have hend : ∀ p ∈ Slab S, Z p p.1 = p.2 := fun p hp => (hZ p hp).2
  refine ⟨Z,hX,hend,?_⟩
  exact flow_joint (a := Prod.fst) (b := fun _ => 0) hS hv (spatial_lipschitz hv hm) hX
    contDiffOn_fst contDiffOn_const (fun _ h => h.1)
    (fun _ _ => left_mem_Icc.mpr hS.le) (contDiffOn_snd.congr hend)

/-- The transport equation follows by differentiating the constant trace
along a characteristic through the target point, also at time zero. -/
theorem transport_of_constant {u : Velocity} {θ : Path} (hS : 0 < S)
    (hb : ContDiffOn ℝ ∞ θ.uncurry (Slab S)) (ht : t ∈ Icc 0 S)
    (hX : Trajectory S u X) (hc : ∀ r ∈ Icc 0 S, θ r (X r) = θ 0 (X 0)) :
    HasDerivWithinAt (fun r => θ r (X t)) (-(fderiv ℝ (θ t) (X t) (u t (X t)))) (Icc 0 S) t := by
  let D := fderivWithin ℝ θ.uncurry (Slab S) (t,X t)
  have hD : HasFDerivWithinAt θ.uncurry D (Slab S) (t,X t) :=
    (hb.differentiableOn (by simp) (t,X t) ⟨ht,trivial⟩).hasFDerivWithinAt
  have hspace : D (0,u t (X t)) = fderiv ℝ (θ t) (X t) (u t (X t)) := by
    have hp : HasFDerivAt (θ t)
        (D.comp ((0 : Point →L[ℝ] ℝ).prod (.id ℝ Point))) (X t) :=
      hD.comp_hasFDerivAt (X t)
        ((hasFDerivAt_const (𝕜 := ℝ) t (X t)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (X t)))
        (Eventually.of_forall fun _ => ⟨ht, trivial⟩)
    rw [hp.fderiv]
    rfl
  have hpath : HasDerivWithinAt (fun r => θ r (X r)) (D (1,u t (X t))) (Icc 0 S) t :=
    hD.comp_hasDerivWithinAt (l := θ.uncurry) (l' := D) (t := Slab S) t
      ((hasDerivWithinAt_id t (Icc 0 S)).prodMk (hX t ht)) (fun _ hr => ⟨hr,trivial⟩)
  have hz : D (1,u t (X t)) = 0 := by
    have hzero : HasDerivWithinAt (fun r => θ r (X r)) 0 (Icc 0 S) t :=
      (hasDerivWithinAt_const t (Icc 0 S) (θ 0 (X 0))).congr_of_mem hc ht
    exact (hpath.derivWithin (uniqueDiffOn_Icc hS _ ht)).symm.trans
      (hzero.derivWithin (uniqueDiffOn_Icc hS _ ht))
  rw [show (1,u t (X t)) = (1, (0:Point)) + ((0:ℝ),u t (X t)) by simp,
    map_add, hspace] at hz
  rw [← eq_neg_of_add_eq_zero_left hz]
  exact hD.comp_hasDerivWithinAt (l := θ.uncurry) (l' := D) (t := Slab S) t
    ((hasDerivWithinAt_id t (Icc 0 S)).prodMk (hasDerivWithinAt_const t (Icc 0 S) (X t)))
    (fun _ hr => ⟨hr,trivial⟩)

/-- Smooth passive transport on the entire plane for the whole time slab. -/
theorem passive (hS : 0 < S) (hf : ContDiff ℝ ∞ f)
    (hv : ContDiffOn ℝ ∞ v.uncurry (Slab S)) {M : ℝ}
    (hm : ∀ t ∈ Icc 0 S, ∀ x, ‖v t x‖ ≤ M ∧ ‖fderiv ℝ (v t) x‖ ≤ M) :
    ∃ b, Passive S f b v := by
  obtain ⟨Z,hZ,hend,hback⟩ := backwards hS hv hm
  let b : Path := fun r x => f (Z (r,x) 0)
  have hb : ContDiffOn ℝ ∞ b.uncurry (Slab S) := hf.comp_contDiffOn hback
  have hinit : b 0 = f := funext fun x =>
    congrArg f (hend (0,x) ⟨left_mem_Icc.mpr hS.le,trivial⟩)
  refine ⟨b, hS, hinit, hb, hv, fun r hr x => ?_⟩
  have ht := transport_of_constant hS hb hr (hZ (r,x) ⟨hr,trivial⟩) (fun s hs => by
    rw [hinit]
    exact congrArg f (initial_eq_of_meet (spatial_lipschitz hv hm) hs
      (hZ (s,Z (r,x) s) ⟨hs,trivial⟩) (hZ (r,x) ⟨hr,trivial⟩)
      (hend (s,Z (r,x) s) ⟨hs,trivial⟩)))
  have he : Z (r,x) r = x := hend (r,x) ⟨hr,trivial⟩
  rw [he] at ht
  exact ht

end Gsqg.Plane.Local
