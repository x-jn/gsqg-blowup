module

public import Gsqg.Plane.Local.Basic
public import Gsqg.PicardJets
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# The space-time derivative of a transported spatial jet

On the closed time slab the joint second derivative within the slab is
symmetric, since every point is in the closure of the interior. This yields
commutation of the time and space derivatives, with the endpoint values
included, for smooth functions on the whole plane.
-/

@[expose] public section
noncomputable section

open Set Filter Module
open scoped ContDiff

namespace Gsqg.Plane.Local

open Gsqg.MixedDeriv

variable {S t : ℝ} {v : Velocity} {f : Field} {b : Path}

private theorem slab_unique (hS : 0 < S) : UniqueDiffOn ℝ (Slab S) :=
  (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ

private theorem slab_closure (hS : 0 < S) : Slab S ⊆ closure (interior (Slab S)) := by
  have hs : Ioo 0 S ×ˢ (univ : Set Point) ⊆ interior (Slab S) :=
    interior_maximal (prod_mono_left Ioo_subset_Icc_self) (isOpen_Ioo.prod isOpen_univ)
  simpa only [closure_prod_eq, closure_Ioo hS.ne, closure_univ] using closure_mono hs

/-- Restriction of the derivative on the slab to a spatial slice. -/
theorem joint_space (hb : ContDiffOn ℝ ∞ b.uncurry (Slab S))
    (ht : t ∈ Icc 0 S) (x e : Point) :
    fderivWithin ℝ b.uncurry (Slab S) (t,x) (0,e) = fderiv ℝ (b t) x e := by
  let D := fderivWithin ℝ b.uncurry (Slab S) (t,x)
  have hD : HasFDerivWithinAt b.uncurry D (Slab S) (t,x) :=
    (hb.differentiableOn (by simp) (t,x) ⟨ht,trivial⟩).hasFDerivWithinAt
  have hp : HasFDerivAt (b t)
      (D.comp ((0 : Point →L[ℝ] ℝ).prod (.id ℝ Point))) x :=
    hD.comp_hasFDerivAt x
      ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
      (Eventually.of_forall fun _ => ⟨ht,trivial⟩)
  rw [hp.fderiv]
  rfl

/-- Spatial differentiation and the time component of the full derivative
commute at every point of the slab. -/
theorem time_spatial (hS : 0 < S) (hb : ContDiffOn ℝ ∞ b.uncurry (Slab S))
    (ht : t ∈ Icc 0 S) (x e : Point) :
    fderivWithin ℝ (fun q : Z => fderiv ℝ (b q.1) q.2 e) (Slab S) (t,x) (1,0) =
      fderiv ℝ (fun y => fderivWithin ℝ b.uncurry (Slab S) (t,y) (1,0)) x e := by
  let D := fderivWithin ℝ b.uncurry (Slab S)
  have hp : (t,x) ∈ Slab S := ⟨ht,trivial⟩
  have hu := slab_unique hS
  have hd : ContDiffOn ℝ ∞ D (Slab S) := hb.fderivWithin hu (by simp)
  have hd' := hd.differentiableOn (by simp) _ hp
  have he : EqOn (fun q : Z => fderiv ℝ (b q.1) q.2 e)
      (fun q => D q (0,e)) (Slab S) :=
    fun q hq => (joint_space hb hq.1 q.2 e).symm
  have hm := (hb (t,x) hp).isSymmSndFDerivWithinAt (by simp) hu (slab_closure hS hp) hp
  have htime : ContDiffOn ℝ ∞ (fun q => D q (1,0)) (Slab S) :=
    hd.clm_apply contDiffOn_const
  rw [fderivWithin_congr' he hp,
    ← joint_space (b := fun s y => D (s,y) (1,0)) htime ht x e]
  change fderivWithin ℝ (fun q => D q (0,e)) (Slab S) (t,x) (1,0) =
    fderivWithin ℝ (fun q => D q (1,0)) (Slab S) (t,x) (0,e)
  rw [fderivWithin_clm_apply (hu _ hp) hd' (differentiableWithinAt_const _),
    fderivWithin_clm_apply (hu _ hp) hd' (differentiableWithinAt_const _)]
  simpa [D] using hm.eq (1,0) (0,e)

/-- Spatial jets are jointly smooth on the slab. -/
theorem Passive.jet_smooth (h : Passive S f b v) (p : Word) :
    ContDiffOn ℝ ∞ (J p b).uncurry (Slab S) := by
  induction p with
  | nil => exact h.smooth
  | cons i p ih =>
    exact (ContDiffOn.fderiv_right (n := ∞) (f := J p b) isOpen_univ ih).clm_apply
      (contDiffOn_const (c := Basis.finTwoProd ℝ i))

/-- Time component of the derivative of a word of spatial derivatives. -/
theorem Passive.jet_time (h : Passive S f b v) (p : Word)
    (ht : t ∈ Icc 0 S) (x : Point) :
    fderivWithin ℝ (J p b).uncurry (Slab S) (t,x) (1,0) =
      -(jet p (PicardJets.adv (b t) (v t)) x) := by
  induction p generalizing x with
  | nil =>
    let D := fderivWithin ℝ b.uncurry (Slab S) (t,x)
    have hD : HasFDerivWithinAt b.uncurry D (Slab S) (t,x) :=
      (h.smooth.differentiableOn (by simp) (t,x) ⟨ht,trivial⟩).hasFDerivWithinAt
    have hd : HasDerivWithinAt (fun r => b r x) (D (1,0)) (Icc 0 S) t :=
      hD.comp_hasDerivWithinAt (l := b.uncurry) (l' := D) (t := Slab S) t
        ((hasDerivWithinAt_id t (Icc 0 S)).prodMk (hasDerivWithinAt_const t (Icc 0 S) x))
        (fun _ hr => ⟨hr,trivial⟩)
    exact (hd.derivWithin (uniqueDiffOn_Icc h.positive t ht)).symm.trans
      ((h.transport t ht x).derivWithin (uniqueDiffOn_Icc h.positive t ht))
  | cons i p ih =>
    let e := Basis.finTwoProd ℝ i
    have he : (fun y => fderivWithin ℝ (J p b).uncurry (Slab S) (t,y) (1,0)) =
        -jet p (PicardJets.adv (b t) (v t)) := funext ih
    change fderivWithin ℝ (fun q : Z => fderiv ℝ (J p b q.1) q.2 e) (Slab S) (t,x) (1,0) = _
    rw [time_spatial h.positive (h.jet_smooth p) ht x e, he, fderiv_neg]
    rfl

/-- Full Fréchet derivative, including one-sided time derivatives. -/
theorem Passive.jet_deriv (h : Passive S f b v) (p : Word)
    (ht : t ∈ Icc 0 S) (x : Point) :
    HasFDerivWithinAt (J p b).uncurry
      (assemble (-(jet p (PicardJets.adv (b t) (v t)) x))
        (J (0::p) b t x) (J (1::p) b t x)) (Slab S) (t,x) := by
  refine ((h.jet_smooth p).differentiableOn (by simp) (t,x)
    ⟨ht,trivial⟩).hasFDerivWithinAt.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro z
  let D := fderivWithin ℝ (J p b).uncurry (Slab S) (t,x)
  have hz : D z = z.1 • D (1,0) + D (0,z.2) := by
    rw [← map_smul, ← map_add]
    congr 1
    simp
  rw [hz, assemble_apply]
  unfold D
  rw [h.jet_time p ht x, joint_space (h.jet_smooth p) ht x z.2,
    EnergyUnique.gradient_components _ z.2]
  simp only [J, jet_cons, Basis.finTwoProd_zero, Basis.finTwoProd_one, smul_eq_mul, add_assoc]

/-- Following a trajectory of any comparison velocity produces the
difference of the two transport terms. -/
theorem Passive.jet_along (h : Passive S f b v) (p : Word)
    {w : Velocity} {X : ℝ → Point} (hX : Transport.Trajectory S w X)
    (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun s => J p b s (X s))
      (-(jet p (PicardJets.adv (b t) (v t)) (X t)) +
        PicardJets.adv (jet p (b t)) (w t) (X t)) (Icc 0 S) t := by
  have hd := (h.jet_deriv p ht (X t)).comp_hasDerivWithinAt (l := (J p b).uncurry)
    (t := Slab S) t ((hasDerivWithinAt_id t (Icc 0 S)).prodMk (hX t ht))
    (fun _ hr => ⟨hr,trivial⟩)
  refine hd.congr_deriv ?_
  rw [assemble_apply, PicardJets.adv, EnergyUnique.gradient_components _ (w t (X t))]
  simp only [J, jet_cons, Basis.finTwoProd_zero, Basis.finTwoProd_one, smul_eq_mul,
    one_mul, add_assoc]

end Gsqg.Plane.Local
