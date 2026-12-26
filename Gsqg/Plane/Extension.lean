module

public import Gsqg.CompactEmbedding
public import Gsqg.StripMap
public import Gsqg.Projection
public import Mathlib.Topology.TietzeExtension

/-!
# Extension of one ordinary strip from a closed family

A smooth output is specified by its values on the central cell. Extend
these real values by Tietze, then retract in L² to the compact convex
class of admissible periodic jets. The retraction fixes every original
jet, including all derivatives. It imposes no assumptions on a flow.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Successive

open Set MeasureTheory Metric StripSpace StripSpace.Parameters StripMap

/-- The artificial chart is used only to store initial profiles. -/
abbrev Chart := closedBall (0 : Point) Real.pi

theorem chart_eq_cell : (Chart : Set Point) = cell := by
  ext z
  rw [Chart, mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs,
    Real.norm_eq_abs, max_le_iff, abs_le, abs_le, cell, Icc_prod_eq]
  rfl

variable {b : Parameters} {n : ℕ}

def readProfile (p : b.later n) : C(Chart,ℝ) :=
  ⟨fun z => value p.val z,
    (smooth_value p.property.1).continuous.comp continuous_subtypeVal⟩

theorem continuous_readProfile : Continuous (readProfile (b := b) (n := n)) := by
  let i : C(Chart,Point) := ⟨Subtype.val,continuous_subtypeVal⟩
  let t : C(Tensor 0,ℝ) := ⟨base,base.continuous⟩
  exact (ContinuousMap.continuous_postcomp t).comp
    ((ContinuousMap.continuous_precomp i).comp
      ((continuous_apply 0).comp continuous_subtypeVal))

/-- The cell determines a periodic profile, and a smooth value determines all jets. -/
theorem profile_ext {p q : b.later n}
    (he : ∀ z ∈ cell, value p.val z = value q.val z) : p = q := by
  have h : value p.val = value q.val := by
    funext z
    obtain ⟨y,hy,k,rfl⟩ := Gsqg.Quotient.exists_cell z
    rw [p.property.2.1 y k,q.property.2.1 y k,he y hy]
  apply Subtype.ext
  funext k
  apply ContinuousMap.ext
  intro z
  have hk := congrArg (iteratedFDeriv ℝ k) h
  rw [value_derivatives p.property.1, value_derivatives q.property.1] at hk
  exact congrFun hk z

theorem readProfile_injective : Function.Injective (readProfile (b := b) (n := n)) := by
  intro p q h
  exact profile_ext fun z hz => DFunLike.congr_fun h ⟨z,by rwa [chart_eq_cell]⟩

theorem convex_readProfile : Convex ℝ (range (readProfile (b := b) (n := n))) := by
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ s t hs ht hst
  refine ⟨⟨s • p.val + t • q.val,convex_profiles _ _ _ p.property q.property hs ht hst⟩,?_⟩
  exact ContinuousMap.ext fun z => value_add_smul s t p.val q.val z

theorem continuous_of_values {X : Type*} [TopologicalSpace X] {q : X → b.later n}
    (h : ∀ z ∈ cell, Continuous fun x => value (q x).val z) : Continuous q := by
  let : CompactSpace (b.later n) := isCompact_iff_compactSpace.mp (compact_profiles _ _ _)
  let i := fun p : b.later n => fun z : Chart => readProfile p z
  have hi : Continuous i := continuous_pi fun z => continuous_readProfile.eval_const z
  have hinj : Function.Injective i := fun _ _ e =>
    readProfile_injective (ContinuousMap.ext fun z => congrFun e z)
  exact (hi.isClosedEmbedding hinj).isEmbedding.continuous_iff.mpr
    (continuous_pi fun z => h _ (chart_eq_cell ▸ z.property))

theorem profile_retraction (hne : (b.later n).Nonempty) :
    ∃ P : C(C(Chart,ℝ),b.later n), ∀ p, P (readProfile p) = p := by
  let μ : Measure Chart := volume.comap ((↑) : Chart → Point)
  let : IsFiniteMeasureOnCompacts μ :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtypeVal
      (MeasurableEmbedding.subtypeVal isClosed_closedBall.measurableSet)
  let : μ.IsOpenPosMeasure := Projection.closedBall_openPos volume (0 : Point) Real.pi_pos
  let : CompactSpace (b.later n) := isCompact_iff_compactSpace.mp (compact_profiles _ _ _)
  let : Nonempty (b.later n) := hne.to_subtype
  obtain ⟨P,hP,hfix,_⟩ := Projection.nearest_L2 μ (readProfile (b := b) (n := n))
    continuous_readProfile readProfile_injective convex_readProfile
  exact ⟨⟨_,hP.continuous.comp (ContinuousMap.toLp 2 μ ℝ).continuous⟩,hfix⟩

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {A : Set X}

/-- Exact extension into a single compact strip factor. -/
theorem extend_profile (hA : IsClosed A) (hne : (b.later n).Nonempty)
    (q : A → b.later n) (hq : ∀ z ∈ cell, Continuous fun x => value (q x).val z) :
    ∃ Q : C(X,b.later n), ∀ x : A, Q x = q x := by
  let f : C(A,C(Chart,ℝ)) := ⟨_,continuous_readProfile.comp (continuous_of_values hq)⟩
  let e := Prod.map ((↑) : A → X) (id : Chart → Chart)
  have he : Topology.IsClosedEmbedding e :=
    hA.isClosedEmbedding_subtypeVal.prodMap Topology.IsClosedEmbedding.id
  obtain ⟨g,hg⟩ := f.uncurry.exists_extension he
  obtain ⟨P,hfix⟩ := profile_retraction hne
  refine ⟨P.comp g.curry, fun x => ?_⟩
  have h : g.curry x.val = readProfile (q x) :=
    ContinuousMap.ext fun z => DFunLike.congr_fun hg (x,z)
  exact (congrArg P h).trans (hfix _)

/-- A scalar extension can be clipped without changing any prescribed value. -/
theorem extend_amplitude (hA : IsClosed A) (hne : (b.amps n).Nonempty)
    (f : A → ℝ) (hf : Continuous f) (hm : ∀ x, f x ∈ b.amps n) :
    ∃ F : C(X,ℝ), (∀ x, F x ∈ b.amps n) ∧ ∀ x : A, F x = f x := by
  obtain ⟨g,hg⟩ := (⟨f,hf⟩ : C(A,ℝ)).exists_restrict_eq hA
  let l := Real.exp (-b.C * b.L n)
  let r := Real.exp (-b.c * b.L n)
  have hlr : l ≤ r := nonempty_Icc.mp hne
  refine ⟨⟨fun x => min r (max l (g x)),continuous_const.min (continuous_const.max
    g.continuous)⟩,fun x => ⟨le_min hlr (le_max_left ..),min_le_left ..⟩,?_⟩
  intro x
  have h : g x = f x := DFunLike.congr_fun hg x
  change min r (max l (g x)) = f x
  rw [h,max_eq_right (hm x).1,min_eq_right (hm x).2]

/-- The ordinary strip solver gives the original derivative bounds.
They also hold in the enlarged box used to prove nonemptiness. -/
theorem plane_enlarge {q : Field} (h : PlaneResult b n q) :
    PlaneResult b.enlarge n q :=
  ⟨h.smooth,h.even,h.range,h.one,h.support,
    fun k z => (h.fixed k z).trans (le_max_left _ _),
    fun m hm k hk z => (h.common m hm k hk z).trans (le_max_left _ _)⟩

/-- Use (S3) and the value part of (S5) only on the family already
satisfying the amplitude equation. -/
theorem extend_output {c C : ℝ} (hr : Ready b c C) (hA : IsClosed A)
    (hne : (b.enlarge.later n).Nonempty) (q : A → Field)
    (hq : ∀ x, PlaneResult b n (q x)) (hc : ∀ z ∈ cell, Continuous fun x => q x z) :
    ∃ Q : C(X,b.enlarge.later n), ∀ (x : A) z, z ∈ cell → value (Q x).val z = q x z := by
  let p : A → b.enlarge.later n := fun x =>
    ⟨_,(plane_enlarge (hq x)).mem (hr.threshold n) (hr.radius_lt n)⟩
  have he (x : A) (z : Point) (hz : z ∈ cell) : value (p x).val z = q x z :=
    periodize_cell (hr.radius_lt n) (hq x).norm hz
  obtain ⟨Q,hQ⟩ := extend_profile hA hne p (fun z hz =>
    (hc z hz).congr (fun x => (he x z hz).symm))
  exact ⟨Q,fun x z hz => by rw [hQ x]; exact he x z hz⟩

end Gsqg.Plane.Successive
