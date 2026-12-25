module

public import Gsqg.PicardJets
public import Gsqg.JointSmooth

@[expose] public section

/-!
# Constructing the Picard family via frozen transport in ou:local

The sole flow regularity input here concerns the dependence of the initial
point of a trajectory on its terminal point and terminal time. Existence
of trajectories, agreement of their initial points, the transport identity
and the periodicity of each Picard iterate are proved below.
-/

noncomputable section
namespace Gsqg.FrozenTransport

open Gsqg.Transport Gsqg.PicardEnergy Gsqg.UniformDecay Set Filter
open scoped NNReal ContDiff Topology

variable {S t α : ℝ} {u : Velocity} {f : Field} {X Y : ℝ → Point}

abbrev slab (S : ℝ) := Icc 0 S ×ˢ (univ : Set Point)

/-- Only the backwards time-zero evaluation of an arbitrary family of
characteristics is needed for the scalar construction. -/
def SmoothBackwards (S : ℝ) : Prop :=
  ∀ u : Velocity, ContDiffOn ℝ ∞ u.uncurry (slab S) → (∀ r ∈ Icc 0 S, Periodic (u r)) →
    ∀ Z : ℝ × Point → ℝ → Point,
      (∀ p ∈ slab S, Trajectory S u (Z p)) →
      (∀ p ∈ slab S, Z p p.1 = p.2) →
      ContDiffOn ℝ ∞ (fun p => Z p 0) (slab S)

structure Frozen (S : ℝ) (u : Velocity) : Prop where
  positive : 0 < S
  smooth : ContDiffOn ℝ ∞ u.uncurry (slab S)
  periodic : ∀ r ∈ Icc 0 S, Periodic (u r)

theorem Frozen.lipschitz (h : Frozen S u) :
    ∃ K : ℝ≥0, ∀ r ∈ Icc 0 S, LipschitzWith K (u r) := by
  obtain ⟨K,hK⟩ := compact_bound (v := fun r => fderiv ℝ (u r))
    (ContDiffOn.fderiv_right (n := ∞) (f := u) isOpen_univ h.smooth).continuousOn
    (fun r hr => Quotient.periodic_fderiv (h.periodic r hr))
  refine ⟨K,fun r hr => lipschitzWith_of_nnNorm_fderiv_le ?_ (fun x => hK r hr x)⟩
  exact (h.smooth.comp_contDiff ((contDiff_const (c := r)).prodMk contDiff_id)
    (fun _ => ⟨hr, trivial⟩)).differentiable (by simp)

/-- A terminal time in the interior or at either endpoint is allowed. -/
theorem Frozen.trajectory (h : Frozen S u) (ht : t ∈ Icc 0 S) (x : Point) :
    ∃ X, Trajectory S u X ∧ X t = x := by
  obtain ⟨K,hK⟩ := h.lipschitz
  obtain ⟨L,hL⟩ := compact_bound h.smooth.continuousOn h.periodic
  have hp : IsPicardLindelof u ⟨t,ht⟩ x (L * S.toNNReal) 0 L K := by
    refine ⟨fun r hr => (hK r hr).lipschitzOnWith,
      fun z _ => h.smooth.continuousOn.uncurry_right z trivial,
      fun r hr z _ => hL r hr z, ?_⟩
    change (L : ℝ) * max (S - t) (t - 0) ≤ (↑(L * S.toNNReal) : ℝ) - ↑(0 : ℝ≥0)
    rw [NNReal.coe_mul, Real.coe_toNNReal S h.positive.le, NNReal.coe_zero, sub_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ ht.1) ht.2) L.coe_nonneg
  obtain ⟨Z,hZ,hZ'⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨Z,hZ',hZ⟩

theorem Frozen.family (h : Frozen S u) :
    ∃ Z : ℝ × Point → ℝ → Point, (∀ p ∈ slab S, Trajectory S u (Z p)) ∧
      (∀ p ∈ slab S, Z p p.1 = p.2) := by
  classical
  have aux (p : ℝ × Point) : ∃ Z, p ∈ slab S → Trajectory S u Z ∧ Z p.1 = p.2 := by
    by_cases hp : p ∈ slab S
    · obtain ⟨Z,hZ⟩ := h.trajectory hp.1 p.2
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨0,fun hq => (hp hq).elim⟩
  choose Z hZ using aux
  exact ⟨Z,fun p hp => (hZ p hp).1,fun p hp => (hZ p hp).2⟩

/-- It suffices to compare the initial points, even when the prescribed
common time is not the right endpoint of the slab. -/
theorem Frozen.initial_eq (h : Frozen S u) (ht : t ∈ Icc 0 S)
    (hX : Trajectory S u X) (hY : Trajectory S u Y) (he : X t = Y t) : X 0 = Y 0 := by
  obtain ⟨K,hK⟩ := h.lipschitz
  have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have hXt : Trajectory t u X := fun r hr => (hX r (hsub hr)).mono hsub
  have hYt : Trajectory t u Y := fun r hr => (hY r (hsub hr)).mono hsub
  have hd := inverse_distance ht.1 hXt hYt (continuousOn_const (c := (K:ℝ)))
    (fun _ _ => K.coe_nonneg) (fun r hr x y => by
      simpa only [dist_eq_norm] using (hK r (hsub hr)).dist_le_mul x y)
  simpa [he, sub_eq_zero] using hd

/-- The transport equation follows by differentiating the constant trace
along a characteristic through the target point, also at time zero. -/
theorem transport_of_constant {θ : Path} (h : Regular S θ) (ht : t ∈ Icc 0 S)
    (hX : Trajectory S u X) (hc : ∀ r ∈ Icc 0 S, θ r (X r) = θ 0 (X 0)) :
    HasDerivWithinAt (fun r => θ r (X t)) (-(fderiv ℝ (θ t) (X t) (u t (X t)))) (Icc 0 S) t := by
  let D := fderivWithin ℝ θ.uncurry (slab S) (t,X t)
  have hD : HasFDerivWithinAt θ.uncurry D (slab S) (t,X t) :=
    (h.smooth.differentiableOn (by simp) (t,X t) ⟨ht,trivial⟩).hasFDerivWithinAt
  have hspace : D (0,u t (X t)) = fderiv ℝ (θ t) (X t) (u t (X t)) := by
    have hp : HasFDerivAt (θ t)
        (D.comp ((0 : Point →L[ℝ] ℝ).prod (.id ℝ Point))) (X t) :=
      hD.comp_hasFDerivAt (X t)
        ((hasFDerivAt_const (𝕜 := ℝ) t (X t)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (X t)))
        (Eventually.of_forall fun _ => ⟨ht, trivial⟩)
    rw [hp.fderiv]
    rfl
  have hpath : HasDerivWithinAt (fun r => θ r (X r)) (D (1,u t (X t))) (Icc 0 S) t :=
    hD.comp_hasDerivWithinAt (l := θ.uncurry) (l' := D) (t := slab S) t
      ((hasDerivWithinAt_id t (Icc 0 S)).prodMk (hX t ht)) (fun _ hr => ⟨hr,trivial⟩)
  have hz : D (1,u t (X t)) = 0 := by
    have hzero : HasDerivWithinAt (fun r => θ r (X r)) 0 (Icc 0 S) t :=
      (hasDerivWithinAt_const t (Icc 0 S) (θ 0 (X 0))).congr_of_mem hc ht
    exact (hpath.derivWithin (uniqueDiffOn_Icc h.positive _ ht)).symm.trans
      (hzero.derivWithin (uniqueDiffOn_Icc h.positive _ ht))
  rw [show (1,u t (X t)) = (1, (0:Point)) + ((0:ℝ),u t (X t)) by simp,
    map_add, hspace] at hz
  rw [← eq_neg_of_add_eq_zero_left hz]
  exact hD.comp_hasDerivWithinAt (l := θ.uncurry) (l' := D) (t := slab S) t
    ((hasDerivWithinAt_id t (Icc 0 S)).prodMk (hasDerivWithinAt_const t (Icc 0 S) (X t)))
    (fun _ hr => ⟨hr,trivial⟩)

/-- Smooth periodic passive transport on the entire prescribed slab. -/
theorem passive (h : Frozen S u) (hf : SmoothPeriodic f) (hflow : SmoothBackwards S) :
    ∃ θ : Path, Regular S θ ∧ θ 0 = f ∧
      ∀ r ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun s => θ s x)
        (-(fderiv ℝ (θ r) x (u r x))) (Icc 0 S) r := by
  obtain ⟨Z,hZ,hend⟩ := h.family
  let θ : Path := fun r x => f (Z (r,x) 0)
  have htrace (r : ℝ) (hr : r ∈ Icc 0 S) {Y : ℝ → Point} (hY : Trajectory S u Y) :
      θ r (Y r) = f (Y 0) := by
    exact congrArg f (h.initial_eq hr (hZ (r,Y r) ⟨hr,trivial⟩) hY
      (hend (r,Y r) ⟨hr,trivial⟩))
  have hinit : θ 0 = f := by
    funext x
    exact congrArg f (hend (0,x) ⟨left_mem_Icc.mpr h.positive.le,trivial⟩)
  have hreg : Regular S θ := by
    refine ⟨h.positive, hf.1.comp_contDiffOn (hflow u h.smooth h.periodic Z hZ hend), ?_⟩
    intro r hr x k
    let W := Z (r,x)
    have hw : Trajectory S u W := hZ (r,x) ⟨hr,trivial⟩
    have hshift : Trajectory S u (fun s => W s + lattice k) := by
      intro s hs
      rw [h.periodic s hs]
      exact (hw s hs).add_const _
    have he : W r = x := hend (r,x) ⟨hr,trivial⟩
    have he' : θ r (W r + lattice k) = f (W 0 + lattice k) := htrace r hr hshift
    rw [he, hf.2] at he'
    exact he'
  refine ⟨θ,hreg,hinit,fun r hr x => ?_⟩
  have ht := transport_of_constant hreg hr (hZ (r,x) ⟨hr,trivial⟩) (fun s hs => by
    rw [hinit]
    exact htrace s hs (hZ (r,x) ⟨hr,trivial⟩))
  have he : Z (r,x) r = x := hend (r,x) ⟨hr,trivial⟩
  rw [he] at ht
  exact ht

/-- Fourier synthesis and passive transport produce the next iterate. -/
theorem exists_step {a : Path} (hα : α ≤ 1) (ha : Regular S a) (hf : SmoothPeriodic f)
    (hflow : SmoothBackwards S) :
    ∃ θ : Path, ∃ u : Velocity, Step α S f a θ u := by
  obtain ⟨v,hv,hp,hl,_⟩ := JointSmooth.exists_velocity hα ha
  obtain ⟨θ,hθ,hinit,he⟩ := passive (u := v) ⟨ha.positive,hv,hp⟩ hf hflow
  exact ⟨θ,v,ha.positive,hinit,fun _ ht => (ha.slice ht).1.continuous,hθ.smooth,
    hv,hθ.periodic,hp,hl,he⟩

/-- The iteration starts at the constant-in-time datum. After every step
the full regularity hypotheses needed for the next step have been restored. -/
theorem exists_family (hα : α ≤ 1) (hS : 0 < S) (hf : SmoothPeriodic f)
    (hflow : SmoothBackwards S) :
    ∃ w : ℕ → Path, ∃ v : ℕ → Velocity, (∀ n, Step α S f (w n) (w (n+1)) (v n)) ∧
      ∀ r ∈ Icc 0 S, w 0 r = f := by
  let R := {a : Path // Regular S a}
  have next_step (a : R) : ∃ b : R, ∃ v : Velocity, Step α S f a b v := by
    obtain ⟨θ,v,hθ⟩ := exists_step hα a.property hf hflow
    exact ⟨⟨θ,PicardJets.regular_step hθ⟩,v,hθ⟩
  choose next vel hn using next_step
  let start : R := ⟨fun _ => f, hS, (hf.1.comp contDiff_snd).contDiffOn, fun _ _ => hf.2⟩
  let seq : ℕ → R := fun n => next^[n] start
  refine ⟨fun n => (seq n).val, fun n => vel (seq n), fun n => ?_, fun _ _ => rfl⟩
  have hs : seq (n+1) = next (seq n) := Function.iterate_succ_apply' next n start
  change Step α S f (seq n).val (seq (n+1)).val (vel (seq n))
  rw [hs]
  exact hn (seq n)

/-- The resulting family enjoys bounds at all orders on a time interval
fixed by the first derivative of the datum alone. -/
theorem exists_bounded_family {C M : ℝ} (hα : α ≤ 1) (hS : 0 < S)
    (hf : SmoothPeriodic f) (hflow : SmoothBackwards S) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hb : Uniqueness.OperatorBound α C) (hg : (gradSup f).toReal ≤ M)
    (hs : S ≤ Picard.duration C M) :
    ∃ w : ℕ → Path, ∃ v : ℕ → Velocity, (∀ n, Step α S f (w n) (w (n+1)) (v n)) ∧
      (∀ r ∈ Icc 0 S, w 0 r = f) ∧
      ∀ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ n r, r ∈ Icc 0 S → ∀ p : List (Fin 2), p.length ≤ m →
        ∀ x, |MixedDeriv.jet p (w n r) x| ≤ A := by
  obtain ⟨w,v,h,h0⟩ := exists_family hα hS hf hflow
  exact ⟨w,v,h,h0,PicardJets.common_interval hC hM hb hf hg hs h h0⟩

end Gsqg.FrozenTransport
