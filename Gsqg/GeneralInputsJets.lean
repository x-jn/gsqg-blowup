module

public import Gsqg.GeneralInputs

@[expose] public section

/-!
# Spatial derivatives and the data topology of Proposition 5.1

A field on the closed box gives one admissible jet at each time.
All derivatives are taken within the box, including on its corners.
Conversely the lowest coordinate of a jet recovers the field, and its
actual derivatives recover the whole jet. Joint continuity on the two
compact domains is precisely the uniform topology at each order.
-/

noncomputable section
namespace Gsqg.GeneralInputs

open Set Filter MeasureTheory MovingFrame
open Compactness (box fieldClass fieldBounds PlaneJet grad rep rep_of_mem)
open StripProjection (Vec coord encode decode word within unique_box)
open scoped Topology ContDiff

set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

variable {s : Params} {X : Type*} [TopologicalSpace X]
  {V : X → Point → Point}

/-- The full closed-box interpretation of H3. Outside the square all
representatives with the same restriction give the same spatial jet. -/
structure H3 (s : Params) (V : X → Point → Point) : Prop where
  smooth : ∀ x, ContDiffOn ℝ ∞ (V x) (box s.R)
  joint : ∀ w : List (Fin 2), Continuous fun z : X × box s.R =>
    within s.R w (V z.1) z.2
  bounds : ∀ x, ∀ w : List (Fin 2), ∀ y ∈ box s.R,
    Kernel.radius (within s.R w (V x) y) ≤ fieldBounds s.α s.D s.CV s.d w.length
  odd : ∀ x, ∀ y ∈ box s.R, V x (-y) = -V x y
  div : ∀ x, ∀ y ∈ box s.R,
    (fderivWithin ℝ (V x) (box s.R) y (1,0)).1 +
    (fderivWithin ℝ (V x) (box s.R) y (0,1)).2 = 0

namespace H3
variable (h : H3 s V)
include h in
theorem smooth_word (x : X) (w : List (Fin 2)) :
    ContDiffOn ℝ ∞ (within s.R w (V x)) (box s.R) := by
  induction w with
  | nil => exact h.smooth x
  | cons i w ih =>
    exact (ih.fderivWithin (unique_box s.R_pos) (m := ∞) (by simp)).clm_apply contDiffOn_const

def jet (x : X) : PlaneJet (box s.R) Vec :=
  fun w => ⟨fun z => encode (within s.R (word w) (V x) z),
    encode.continuous.comp ((h.joint (word w)).comp (continuous_const.prodMk continuous_id))⟩

theorem jet_continuous : Continuous h.jet := by
  apply continuous_pi
  intro w
  exact (⟨_,encode.continuous.comp (h.joint (word w))⟩ :
    C(X × box s.R,Vec)).curry.continuous

private theorem expand (L : Point →L[ℝ] Vec) (u : Point) :
    L u = u.1 • L (1,0) + u.2 • L (0,1) := by
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp

theorem derivative (x : X) (w : List Bool) (y : Point) (hy : y ∈ box s.R) :
    HasFDerivWithinAt (rep (h.jet x w)) (rep (grad w (h.jet x)) y) (box s.R) y := by
  let L := encode.comp (fderivWithin ℝ (within s.R (word w) (V x)) (box s.R) y)
  have hh := (h.smooth_word x (word w)).differentiableOn (by simp) y hy
  have hd := encode.hasFDerivAt.comp_hasFDerivWithinAt y hh.hasFDerivWithinAt
  have hL : rep (grad w (h.jet x)) y = L := by
    apply ContinuousLinearMap.ext
    intro u
    rw [rep_of_mem _ hy,Compactness.grad_apply,expand L u]
    simp [jet,word,StripProjection.index,within,L]
  rw [hL]
  apply hd.congr
  · intro z hz
    rw [rep_of_mem _ hz]
    rfl
  · rw [rep_of_mem _ hy]
    rfl

theorem mem (x : X) :
    h.jet x ∈ fieldClass (box s.R) (fieldBounds s.α s.D s.CV s.d) := by
  refine ⟨⟨?_,h.derivative x⟩,?_,?_⟩
  · intro w z
    change ‖encode (within s.R (word w) (V x) z)‖ ≤ _
    rw [StripProjection.norm_encode]
    simpa only [word,List.length_map] using h.bounds x (word w) z z.property
  · intro y z hz
    change encode (V x z) = -encode (V x y)
    rw [hz,h.odd x y y.property,map_neg]
  · intro y
    simpa [jet,word,StripProjection.index,within] using h.div x y y.property

def pack : C(X,s.Field) :=
  ⟨fun x => ⟨_,h.mem x⟩,h.jet_continuous.subtype_mk _⟩

theorem read (x : X) : EqOn (coord (h.pack x) []) (V x) (box s.R) := by
  intro y hy
  rw [coord,rep_of_mem _ hy]
  exact StripProjection.decode_encode _

end H3

/-- Every continuous family of valid jets has the full regularity of H3. -/
theorem of_field {p : X → s.Field} (hp : Continuous p) :
    H3 s (fun x => coord (p x) []) where
  smooth x := StripProjection.coord_smooth s.R_pos _ _
  bounds x := StripProjection.within_bound s.R_pos (p x)
  odd x := StripProjection.coord_odd (p x)
  div x := StripProjection.coord_div s.R_pos (p x)
  joint w := by
    have hc : Continuous (fun z : X × box s.R =>
        (p z.1).val (w.map StripProjection.axis) z.2) :=
      (((continuous_apply _).comp hp.subtypeVal).comp continuous_fst).eval continuous_snd
    refine (decode.continuous.comp hc).congr ?_
    intro z
    rw [StripProjection.within_eq s.R_pos (p z.1) w z.2.property, coord, rep_of_mem _ z.2.property]
    rfl

theorem field_continuous_iff {p : X → s.Field} :
    Continuous p ↔ ∀ w : List (Fin 2), Continuous fun z : X × box s.R =>
      within s.R w (coord (p z.1) []) z.2 := by
  refine ⟨fun h => (of_field h).joint,fun joint => ?_⟩
  have h : H3 s (fun x => coord (p x) []) :=
    ⟨fun x => StripProjection.coord_smooth s.R_pos _ _,joint,
      fun x => StripProjection.within_bound s.R_pos (p x),
      fun x => StripProjection.coord_odd (p x),
      fun x => StripProjection.coord_div s.R_pos (p x)⟩
  apply h.pack.continuous.congr
  intro x
  apply Subtype.ext
  apply Compactness.planeClass_ext (unique_box s.R_pos) (h.pack x).property.1 (p x).property.1
  apply ContinuousMap.ext
  intro z
  have he := h.read x z.property
  rw [coord,coord,rep_of_mem _ z.property,rep_of_mem _ z.property] at he
  simpa only [StripProjection.encode_decode] using congrArg encode he

/-- The product subspace topology is precisely the four input topologies
of S5. Joint continuity in compact time and space is the exponential
law form of uniform convergence on the corresponding domains. -/
theorem continuous_iff {u : X → Datum s} :
    Continuous u ↔
      (Continuous fun z : X × s.I => (u z.1).M z.2) ∧
      (Continuous fun z : X × s.Ip => (u z.1).b₀ z.2) ∧
      (∀ w : List (Fin 2), Continuous fun z : (X × s.I) × box s.R =>
        within s.R w (coord ((u z.1.1).p z.1.2) []) z.2) ∧
      (Continuous fun z : X × s.I => (u z.1).θ z.2) := by
  constructor
  · intro hu
    have h : Continuous fun z : X × s.I => (u z.1,z.2) :=
      (hu.comp continuous_fst).prodMk continuous_snd
    exact ⟨(continuous_M s).comp h,
      (continuous_b₀ s).comp ((hu.comp continuous_fst).prodMk continuous_snd),
      field_continuous_iff.mp ((continuous_p s).comp h),(continuous_θ s).comp h⟩
  · rintro ⟨hM,hb,hp,hθ⟩
    have h₁ : Continuous fun x => (u x).val.1 :=
      ContinuousMap.continuous_of_continuous_uncurry _ (hM.congr fun z => (u z.1).M_apply z.2)
    have h₂ : Continuous fun x => (u x).val.2.1 :=
      ContinuousMap.continuous_of_continuous_uncurry _ (hb.congr fun z => (u z.1).b₀_apply z.2)
    have h₃ : Continuous fun x => (u x).p :=
      ContinuousMap.continuous_of_continuous_uncurry _ (field_continuous_iff.mpr hp)
    have h₄ : Continuous fun x => (u x).θ :=
      ContinuousMap.continuous_of_continuous_uncurry _ hθ
    exact (h₁.prodMk (h₂.prodMk (h₃.prodMk h₄))).subtype_mk (fun x => (u x).property)


open Metric

/-- The definition of H3 does not depend on the choice of an extension
of a field across a side or a corner. -/
theorem H3.congr {W : X → Point → Point} (h : H3 s V)
    (he : ∀ x, EqOn (W x) (V x) (box s.R)) : H3 s W := by
  have eq (x : X) (w : List (Fin 2)) :
      EqOn (within s.R w (W x)) (within s.R w (V x)) (box s.R) := by
    induction w with
    | nil => exact he x
    | cons i w ih =>
      intro y hy
      simp only [within, fderivWithin_congr ih (ih hy)]
  refine ⟨fun x => (h.smooth x).congr (fun _ hy => he x hy),
    fun w => (h.joint w).congr (fun z => (eq z.1 w z.2.property).symm),?_,?_,?_⟩
  · intro x w y hy
    rw [eq x w hy]
    exact h.bounds x w y hy
  · intro x y hy
    have hn : -y ∈ box s.R := by
      rw [mem_closedBall_zero_iff,norm_neg]
      exact mem_closedBall_zero_iff.mp hy
    rw [he x hn,he x hy,h.odd x y hy]
  · intro x y hy
    rw [fderivWithin_congr (he x) (he x hy)]
    exact h.div x y hy

open FrameExistence (Fundamental axis)
open ExteriorGaussian (Source Rough)

/-- H1 and H2 evaluated on the literal fundamental matrix. -/
structure Stretch (s : Params) (M : C(s.I, Mat)) (b : C(s.Ip,ℝ)) (Y : ℝ → Mat) : Prop where
  lower : Real.exp (s.c*s.l) ≤ FrameExistence.length (Y s.T (1,0))
  upper : FrameExistence.length (Y s.T (1,0)) ≤ Real.exp (s.C*s.l)
  growth : ∀ u ∈ s.I, ∀ t ∈ Icc u s.T,
    FrameExistence.length (Y u (1,0)) ≤ s.l * FrameExistence.length (Y t (1,0))
  last : TimeChange.H2 (s.T-s.τ*s.l^40/s.Hp) s.T s.c s.C s.Hp s.l
    (fun t => chi (rep M t) (axis (Y t (1,0)))) (rep b)
    (fun t => shear (rep M t) (axis (Y t (1,0))))

/-- These conditions are expressed directly on the four physical inputs.
No auxiliary choices appear in the data. -/
structure Physical (s : Params) (M : C(s.I,Mat)) (b : C(s.Ip,ℝ))
    (V : s.I → Point → Point) (θ : C(s.I,Source)) : Prop where
  trace : ∀ t ∈ s.I, traceless (rep M t)
  bound : ∀ t ∈ s.I, FirstStretch.Box (rep M t) (s.C*s.Hp)
  strain : ∀ Y, Fundamental s.T (rep M) Y → Stretch s M b Y
  H₃ : H3 s V
  rough : ∀ t, Rough s.R s.γ s.c₁ s.L (θ t)
  even : ∀ t, ∀ᵐ y ∂volume, θ t (-y) = θ t y

/-- Every physical datum is represented, independently of any family
constructed for the outer iteration, and every represented datum meets
the physical conditions. -/
theorem represents_iff (hs : Valid s) (M : C(s.I,Mat)) (b : C(s.Ip,ℝ))
    (v : s.I → Point → Point) (θ : C(s.I,Source)) :
    (∃ x : Datum s, x.val.1 = M ∧ x.val.2.1 = b ∧ x.θ = θ ∧
      ∀ t, EqOn (coord (x.p t) []) (v t) (box s.R)) ↔
    Physical s M b v θ := by
  constructor
  · rintro ⟨x,rfl,rfl,rfl,hv⟩
    refine ⟨x.trace,x.box,?_,(of_field x.p.continuous).congr (fun t => (hv t).symm),
      x.rough,x.even⟩
    intro Y hY
    have hg (t) (ht : t ∈ s.I) : x.frame.g t = FrameExistence.length (Y t (1,0)) :=
      (FrameExistence.frame_eq x.continuous hY x.frame ht).1
    have he (t) (ht : t ∈ s.Ip) : x.frame.e t = axis (Y t (1,0)) :=
      (FrameExistence.frame_eq x.continuous hY x.frame ⟨hs.start.trans ht.1,ht.2⟩).2
    have hT := hg s.T (right_mem_Icc.mpr hs.time.le)
    refine ⟨x.lower.trans_eq hT,hT.symm.trans_le x.data.size,?_,?_⟩
    · intro u hu t ht
      rw [← hg u hu,← hg t ⟨hu.1.trans ht.1,ht.2⟩]
      exact x.data.growth u hu t ht
    · refine ⟨?_,?_,?_,x.data.h2.lip,x.data.h2.derivative⟩
      · intro t ht
        rw [← he t ht]
        exact x.data.h2.strain t ht
      · intro t ht
        rw [← he t ht]
        exact x.data.h2.shear t ht
      · intro t ht
        rw [← he t ht]
        exact x.data.h2.error t ht
  · intro h
    have hc : ContinuousOn (rep M) s.I :=
      continuousOn_iff_continuous_domRestrict.mpr
        (M.continuous.congr (fun t => (rep_of_mem M t.property).symm))
    obtain ⟨Y,hY,_⟩ := FrameExistence.exists_unique hs.time.le hc
    have hS := h.strain Y hY
    have hd : Admissible s (M,b,h.H₃.pack,θ) :=
      ⟨h.bound,⟨hY.frame h.trace,hS.lower,hs.scale,hs.height,hs.limit,hs.window,
        hS.upper,hS.growth,hS.last⟩,h.rough,h.even⟩
    exact ⟨⟨_,hd⟩,rfl,rfl,rfl,h.H₃.read⟩

/-- The four physical paths uniquely determine the datum. Values of a
representative outside its time interval or spatial box play no role. -/
theorem Datum.ext {x y : Datum s} (hM : EqOn x.M y.M s.I)
    (hb : EqOn x.b₀ y.b₀ s.Ip)
    (hv : ∀ t, EqOn (coord (x.p t) []) (coord (y.p t) []) (Compactness.box s.R))
    (hθ : x.θ = y.θ) : x = y := by
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ hθ))
  · apply ContinuousMap.ext
    intro t
    rw [← x.M_apply,← y.M_apply]
    exact hM t.property
  · apply ContinuousMap.ext
    intro t
    rw [← x.b₀_apply,← y.b₀_apply]
    exact hb t.property
  · change x.p = y.p
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    apply Compactness.planeClass_ext (unique_box s.R_pos) (x.p t).property.1 (y.p t).property.1
    apply ContinuousMap.ext
    intro z
    have he := hv t z.property
    rw [coord,coord,rep_of_mem _ z.property,rep_of_mem _ z.property] at he
    simpa only [StripProjection.encode_decode] using congrArg encode he

end Gsqg.GeneralInputs
