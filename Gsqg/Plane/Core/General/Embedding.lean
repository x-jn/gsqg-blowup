module

public import Gsqg.Plane.Core.General.Compact

/-!
# Reading planar jets and moving offsets in a normed space

Only the values of the planar profile on a fixed chart and the
continuous path itself enter each normed coordinate. The compact
topology then recovers all spatial derivatives.
-/

@[expose] public section
noncomputable section

open Set Function Metric
open scoped BoundedContinuousFunction

namespace Gsqg.Plane.Core.General

open Successive (Chart)
open CompactEmbedding (weighted_coordinates pullback)
open StripSpace (Parameters value Tensor base)

set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p : Plan} {a : Parameters} {n : ℕ}

def readProfile (q : profiles a n) : C(Chart,ℝ) :=
  ⟨fun z => value q.val z,(StripSpace.smooth_value q.property.1).continuous.comp
    continuous_subtypeVal⟩

theorem continuous_readProfile : Continuous (readProfile (a := a) (n := n)) := by
  let i : C(Chart,Point) := ⟨Subtype.val,continuous_subtypeVal⟩
  let t : C(Tensor 0,ℝ) := ⟨base,base.continuous⟩
  exact (ContinuousMap.continuous_postcomp t).comp
    ((ContinuousMap.continuous_precomp i).comp
      ((continuous_apply 0).comp continuous_subtypeVal))

theorem profile_ext {u v : profiles a n} (he : value u.val = value v.val) : u = v := by
  apply Subtype.ext
  funext k
  apply ContinuousMap.ext
  intro z
  have hk := congrArg (iteratedFDeriv ℝ k) he
  rw [StripSpace.value_derivatives u.property.1, StripSpace.value_derivatives v.property.1] at hk
  exact congrFun hk z

theorem readProfile_injective (hr : p.Ready a) :
    Injective (readProfile (a := a) (n := n)) := by
  intro u v he
  apply profile_ext
  funext z
  by_cases hz : z ∈ Chart
  · exact DFunLike.congr_fun he ⟨z,hz⟩
  have hz' (q : profiles a n) : value q.val z = 0 := by
    by_contra hn
    apply hz
    rw [Successive.Chart,mem_closedBall_zero_iff,Prod.norm_def,
      Real.norm_eq_abs,Real.norm_eq_abs]
    exact (max_le_max (q.property.2.2.2 z hn).1 (q.property.2.2.2 z hn).2).trans
      (hr.storage.radius_lt n).le
  rw [hz' u,hz' v]

theorem convex_readProfile : Convex ℝ (range (readProfile (a := a) (n := n))) := by
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ s t hs ht hst
  refine ⟨⟨_,convex_profiles _ _ u.property v.property hs ht hst⟩,?_⟩
  exact ContinuousMap.ext fun z => StripSpace.value_add_smul s t u.val v.val z

abbrev Coordinate (p : Plan) := ℝ × C(Chart,ℝ) × C(p.I,Point)

def coordinate (p : Plan) (a : Parameters) (n : ℕ) : C(Space p a,Coordinate p) where
  toFun x := (amplitude x n,readProfile (x n).2.1,(offset x n).val)
  continuous_toFun :=
    (continuous_apply n).fst.subtypeVal.prodMk
      ((continuous_readProfile.comp (continuous_apply n).snd.fst).prodMk
        (continuous_apply n).snd.snd.subtypeVal)

theorem coordinates_separate (hr : p.Ready a) {x y : Space p a}
    (h : ∀ n, coordinate p a n x = coordinate p a n y) : x = y := by
  funext n
  refine Prod.ext (Subtype.ext (congrArg Prod.fst (h n))) (Prod.ext ?_ ?_)
  · exact readProfile_injective hr (congrArg Prod.fst (congrArg Prod.snd (h n)))
  · exact Subtype.ext (congrArg Prod.snd (congrArg Prod.snd (h n)))

def mix (x y : Space p a) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t = 1) :
    Space p a :=
  fun n =>
    (⟨_,convex_Icc _ _ (x n).1.property (y n).1.property hs ht hst⟩,
     ⟨_,convex_profiles _ _ (x n).2.1.property (y n).2.1.property hs ht hst⟩,
     ⟨_,convex_offsets _ _ (x n).2.2.property (y n).2.2.property hs ht hst⟩)

theorem coordinate_mix (x y : Space p a) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s+t = 1) (n : ℕ) :
    coordinate p a n (mix x y hs ht hst) =
      s • coordinate p a n x + t • coordinate p a n y := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact ContinuousMap.ext fun z =>
    StripSpace.value_add_smul s t (x n).2.1.val (y n).2.1.val z

theorem fixed (hr : p.Ready a) (f : C(Space p a,Space p a)) : ∃ x, IsFixedPt f x := by
  let : CompactSpace (Space p a) := hr.compact_space
  obtain ⟨x₀⟩ := hr.nonempty_space
  obtain ⟨w,B,hw,hB,hread,_⟩ := weighted_coordinates (coordinate p a)
  have hinj : Injective B := by
    intro x y h
    apply coordinates_separate hr
    intro j
    apply (smul_right_inj (hw j).ne').mp
    rw [← hread,← hread,h]
  have hcv : Convex ℝ (range B) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ s t hs ht hst
    refine ⟨mix x y hs ht hst,?_⟩
    apply BoundedContinuousFunction.ext
    intro j
    change B _ j = s • B x j + t • B y j
    rw [hread,hread,hread,coordinate_mix x y hs ht hst,smul_add,
      smul_comm (w j) s,smul_comm (w j) t]
  let e := (hB.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  exact pullback e (fun g => TauCeti.schauderFixedPoint_compactConvex
    (isCompact_range hB) hcv ⟨_,(e x₀).property⟩ g) f

end Gsqg.Plane.Core.General
