module

public import Gsqg.FirstSourceParameters

@[expose] public section

/-! # Physical-time exterior families for the first source operator
The time translation is an isometry on continuous cell-source paths.
Its inverse recovers the same representative in the physical interval. -/

noncomputable section
open Set MeasureTheory Real
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.FirstSourceFamily

open FirstRemainder (Scale)
open FirstNonlinear.Parameters (Allowed)
open ExteriorRescaling (CellSource)
open StripSpace (Parameters)
open StripSource (Admissible firstRegion Family)

variable (s : Scale) {b : Parameters} {γ c₁ : ℝ}

def physical : C(s.I,Icc (0:ℝ) s.T) :=
  ⟨fun t => ⟨(t:ℝ)+s.T,by
      have h : -s.T ≤ (t:ℝ) := t.property.1
      have h' : (t:ℝ) ≤ 0 := t.property.2
      exact ⟨by linarith,by linarith⟩⟩,by fun_prop⟩

def shifted : C(Icc (0:ℝ) s.T,s.I) :=
  ⟨fun t => ⟨(t:ℝ)-s.T,by
      have h : 0 ≤ (t:ℝ) := t.property.1
      have h' : (t:ℝ) ≤ s.T := t.property.2
      exact ⟨by linarith,by linarith⟩⟩,by fun_prop⟩

@[simp] theorem left (t : s.I) : shifted s (physical s t) = t :=
  Subtype.ext (add_sub_cancel_right _ _)

@[simp] theorem right (t : Icc (0:ℝ) s.T) : physical s (shifted s t) = t :=
  Subtype.ext (sub_add_cancel _ _)

theorem translate_isometry :
    Isometry (fun q : C(Icc (0:ℝ) s.T,CellSource) => q.comp (physical s)) := by
  apply Isometry.of_dist_eq
  intro q q'
  refine le_antisymm ((ContinuousMap.dist_le dist_nonneg).mpr
    (fun t => ContinuousMap.dist_apply_le_dist (physical s t))) ?_
  refine (ContinuousMap.dist_le dist_nonneg).mpr fun t => ?_
  have h := ContinuousMap.dist_apply_le_dist (f := q.comp (physical s))
    (g := q'.comp (physical s)) (shifted s t)
  simpa only [ContinuousMap.comp_apply,right] using h

structure Data (s : Scale) (γ c₁ : ℝ)
    (u : b.space × Icc (0:ℝ) s.T → Field) where
  original : C(b.space,C(Icc (0:ℝ) s.T,CellSource))
  agree : ∀ x t, original x t =ᵐ[volume.restrict cell] u (x,t)
  allowed : ∀ x, Allowed s.L s.l γ c₁ s.m ((original x).comp (physical s))

theorem from_admissible {u : b.space × Icc (0:ℝ) s.T → Field}
    (h : Admissible (volume.restrict cell) (firstRegion γ (s.l/s.m))
      (exp (-(c₁*s.L))) u) : Nonempty (Data s γ c₁ u) := by
  obtain ⟨Q,hQ,hq⟩ := FirstExteriorParity.admissible h (physical s)
  exact ⟨Q,hQ,fun x => ⟨(hq x).1,(hq x).2.1,(hq x).2.2⟩⟩

variable {s} {u : b.space × Icc (0:ℝ) s.T → Field} (a : Data s γ c₁ u)

def Data.path : C(b.space,C(s.I,CellSource)) :=
  ⟨fun x => (a.original x).comp (physical s),
    (translate_isometry s).continuous.comp a.original.continuous⟩

theorem Data.dist (x y : b.space) :
    dist (a.path x) (a.path y) = dist (a.original x) (a.original y) :=
  (translate_isometry s).dist_eq _ _

theorem Data.physical_time (x : b.space) (t : Icc (0:ℝ) s.T) :
    a.path x (shifted s t) = a.original x t :=
  congrArg (a.original x) (right s t)

theorem Data.shifted_agree (x : b.space) (t : s.I) :
    a.path x t =ᵐ[volume.restrict cell] u (x,physical s t) :=
  a.agree x (physical s t)

def Data.full (x : b.space) (t : ℝ) : CellSource :=
  if ht : t ∈ Icc (0:ℝ) s.T then a.original x ⟨t,ht⟩ else 0

theorem Data.full_agree (x : b.space) (t : Icc (0:ℝ) s.T) :
    a.full x t =ᵐ[volume.restrict cell] u (x,t) := by
  rw [full,dite_eq_left t.property]
  exact a.agree x t

theorem Data.full_shift (x : b.space) (t : s.I) :
    a.full x ((t:ℝ)+s.T) = a.path x t := by
  have ht : (t:ℝ)+s.T ∈ Icc (0:ℝ) s.T := (physical s t).property
  rw [full,dite_eq_left ht]
  rfl

theorem of_first {s : Scale} (v : Family b s.T)
    (hd : b.δ = s.l / s.m)
    (hv : Admissible (volume.restrict cell) (firstRegion γ b.δ)
      (exp (-c₁*s.L)) (v.firstSource γ)) :
    Nonempty (Data s γ c₁ (v.firstSource γ)) := by
  apply from_admissible
  rwa [hd,neg_mul] at hv

theorem of_family {s : Scale} (v : Family b s.T)
    (hd : b.δ = s.l / s.m) (hL : b.L 0 = s.L)
    (ha : b.α ≤ 1) (h : StripData.Conclusions b)
    (hc : Continuous (Function.uncurry v.back)) {C : ℝ}
    (hs : StripSource.Small b C) (γ : ℝ) :
    Nonempty (Data s γ (b.c/2) (v.firstSource γ)) := by
  exact of_first v hd (by simpa only [hL] using v.first_admissible ha h hc hs γ)

end Gsqg.FirstSourceFamily
