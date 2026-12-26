module

public import Gsqg.Plane.Core.General.Embedding

/-!
# Extending both coordinates of a moving strip

The scalar is extended on the spatial chart. The path is extended
on the time interval. Nearest-point retractions in the respective
L² spaces recover the prescribed values on the closed subset.
-/

@[expose] public section
noncomputable section

open Set Function MeasureTheory Metric

namespace Gsqg.Plane.Core.General

open Successive (Chart)
open StripSpace (Parameters value)
open RealStrip (Offset)

set_option maxHeartbeats 1050000
set_option maxRecDepth 15000

variable {p : Plan} {a : Parameters} {n : ℕ} {A : Set (Space p a)}

theorem profile_continuous (hr : p.Ready a) {q : A → profiles a n}
    (hc : ∀ z : Point, Continuous fun x => value (q x).val z) : Continuous q := by
  let : CompactSpace (profiles a n) := isCompact_iff_compactSpace.mp (compact_profiles _ _)
  let i := fun v : profiles a n => fun z : Chart => readProfile v z
  have hi : Continuous i := continuous_pi fun z => continuous_readProfile.eval_const z
  have hinj : Injective i := fun _ _ e =>
    readProfile_injective hr (ContinuousMap.ext fun z => congrFun e z)
  exact (hi.isClosedEmbedding hinj).isEmbedding.continuous_iff.mpr
    (continuous_pi fun z => hc z.val)

private theorem profile_retraction (hr : p.Ready a) :
    ∃ P : C(C(Chart,ℝ),profiles a n), ∀ q, P (readProfile q) = q := by
  let μ : Measure Chart := volume.comap ((↑) : Chart → Point)
  let : IsFiniteMeasureOnCompacts μ :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtypeVal
      (MeasurableEmbedding.subtypeVal isClosed_closedBall.measurableSet)
  let : μ.IsOpenPosMeasure := Projection.closedBall_openPos volume (0 : Point) Real.pi_pos
  let : CompactSpace (profiles a n) := isCompact_iff_compactSpace.mp (compact_profiles _ _)
  let : Nonempty (profiles a n) := ⟨(hr.nonempty_space.some n).2.1⟩
  obtain ⟨P,hP,hfix,_⟩ := Projection.nearest_L2 μ (readProfile (a := a) (n := n))
    continuous_readProfile (readProfile_injective hr) convex_readProfile
  exact ⟨⟨_,hP.continuous.comp (ContinuousMap.toLp 2 μ ℝ).continuous⟩,hfix⟩

theorem extend_profile (hr : p.Ready a) (hA : IsClosed A)
    (q : A → profiles a n) (hq : ∀ z : Point, Continuous fun x => value (q x).val z) :
    ∃ Q : C(Space p a,profiles a n), ∀ x : A, Q x = q x := by
  let : CompactSpace (Space p a) := hr.compact_space
  let f : C(A,C(Chart,ℝ)) :=
    ⟨_,continuous_readProfile.comp (profile_continuous hr hq)⟩
  let e := Prod.map ((↑) : A → Space p a) (id : Chart → Chart)
  have he : Topology.IsClosedEmbedding e :=
    hA.isClosedEmbedding_subtypeVal.prodMap Topology.IsClosedEmbedding.id
  obtain ⟨g,hg⟩ := f.uncurry.exists_extension he
  obtain ⟨P,hfix⟩ := profile_retraction (n := n) hr
  refine ⟨P.comp g.curry,fun x => ?_⟩
  have h : g.curry x.val = readProfile (q x) :=
    ContinuousMap.ext fun z => DFunLike.congr_fun hg (x,z)
  exact (congrArg P h).trans (hfix _)

section Path

variable {T l : ℝ}

private def embed : C(Point,E) := ⟨Local.L,Local.L.continuous⟩

private def readPath (h : Offset T l) : C(Icc (0:ℝ) T,E) :=
  embed.comp h.val

private theorem path_retraction (hT : 0 < T) (l : ℝ) :
    ∃ P : C(C(Icc (0:ℝ) T,E),Offset T l), ∀ h, P (readPath h) = h := by
  let μ : Measure (Icc (0:ℝ) T) := volume.comap ((↑) : Icc (0:ℝ) T → ℝ)
  let : IsFiniteMeasureOnCompacts μ :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtypeVal
      (MeasurableEmbedding.subtypeVal isClosed_Icc.measurableSet)
  let : μ.IsOpenPosMeasure := by
    unfold μ
    rw [Real.Icc_eq_closedBall]
    exact Projection.closedBall_openPos volume _ (half_pos (sub_pos.mpr hT))
  let : CompactSpace (Offset T l) := isCompact_iff_compactSpace.mp (compact_offsets _ _)
  let : Nonempty (Offset T l) := by
    refine ⟨⟨0,?_,?_⟩⟩
    · intro t
      rw [zero_apply,norm_zero]
      exact (Real.exp_pos _).le
    · intro t u
      rw [zero_apply,zero_apply,sub_self,norm_zero]
      positivity
  have hc : Continuous (readPath (T := T) (l := l)) :=
    (ContinuousMap.continuous_postcomp embed).comp continuous_subtypeVal
  have hi : Injective (readPath (T := T) (l := l)) := by
    intro u v he
    exact Subtype.ext (ContinuousMap.ext fun t => Local.L.injective (DFunLike.congr_fun he t))
  have hv : Convex ℝ (range (readPath (T := T) (l := l))) := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ s t hs ht hst
    refine ⟨⟨_,convex_offsets T l u.property v.property hs ht hst⟩,?_⟩
    apply ContinuousMap.ext
    intro r
    change Local.L (s • u.val r + t • v.val r) =
      s • Local.L (u.val r) + t • Local.L (v.val r)
    rw [map_add,map_smul,map_smul]
  obtain ⟨P,hP,hfix,_⟩ := Projection.nearest_L2 μ readPath hc hi hv
  exact ⟨⟨_,hP.continuous.comp (ContinuousMap.toLp 2 μ ℝ).continuous⟩,hfix⟩

theorem extend_offset (hr : p.Ready a) (hA : IsClosed A)
    (h : C(A,Offset p.T l)) : ∃ H : C(Space p a,Offset p.T l), ∀ x : A, H x = h x := by
  let : CompactSpace (Space p a) := hr.compact_space
  let f : C(A,C(p.I,Point)) := ⟨_,h.continuous.subtypeVal⟩
  let e := Prod.map ((↑) : A → Space p a) (id : p.I → p.I)
  have he : Topology.IsClosedEmbedding e :=
    hA.isClosedEmbedding_subtypeVal.prodMap Topology.IsClosedEmbedding.id
  obtain ⟨g,hg⟩ := f.uncurry.exists_extension he
  obtain ⟨P,hfix⟩ := path_retraction hr.time l
  refine ⟨P.comp (embed.comp g).curry,fun x => ?_⟩
  have heq : (embed.comp g).curry x.val = readPath (h x) :=
    ContinuousMap.ext fun t => congrArg Local.L (DFunLike.congr_fun hg (x,t))
  exact (congrArg P heq).trans (hfix _)

end Path

end Gsqg.Plane.Core.General
