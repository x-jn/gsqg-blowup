module

public import Gsqg.TimeChange
public import Gsqg.FirstStretch
public import Gsqg.StripProjection
public import Gsqg.ExteriorGaussian
public import Mathlib.Topology.Metrizable.ContinuousMap

@[expose] public section

/-!
# The full input space for Proposition 5.1

At a fixed set of scales we use the subspace topology of the four
continuous path spaces. The matrix and reference shear have different
time domains. The smooth field is represented by the tower of its actual
coordinate derivatives on the closed square. The rough field takes
values in real L¹ and can have either sign.

The normalized first column is recovered from the matrix. No frame
or additional choice of solution is a coordinate of the input.
-/

noncomputable section
namespace Gsqg.GeneralInputs

open Set Filter Real MeasureTheory MovingFrame
open Compactness (box rep rep_of_mem)
open StripProjection (Class coord)
open ExteriorGaussian (Source Rough)
open scoped Topology ContDiff

set_option maxRecDepth 8000
set_option maxHeartbeats 750000

/-- All scalar parameters fixed while the four paths vary. -/
structure Params where
  α : ℝ
  c : ℝ
  C : ℝ
  τ : ℝ
  CV : ℝ
  c₁ : ℝ
  γ : ℝ
  CM : ℝ
  c₀ : ℝ
  l : ℝ
  Hp : ℝ
  T : ℝ
  w : ℝ

namespace Params

variable (s : Params)

abbrev L := StripTimes.nextScale s.l
abbrev Q := StripTimes.q s.l
abbrev H := s.Q * s.Hp
abbrev D := exp (s.α/100*√s.l)
abbrev M := s.Q ^ s.CM
abbrev d := s.D/(100*s.M)
abbrev R := s.D * s.Q ^ (1000 : ℕ)
abbrev I := Icc (0:ℝ) s.T
abbrev Ip := Icc (s.T-s.τ*s.l^40/s.Hp) s.T
abbrev Field := Class s.α s.D s.CV s.d s.R

theorem D_pos : 0 < s.D := exp_pos _
theorem Q_pos : 0 < s.Q := exp_pos _
theorem M_pos : 0 < s.M := Real.rpow_pos_of_pos s.Q_pos _
theorem d_pos : 0 < s.d := div_pos s.D_pos (mul_pos (by norm_num) s.M_pos)
set_option maxRecDepth 40000 in
theorem R_pos : 0 < s.R := by
  unfold R
  exact mul_pos s.D_pos (pow_pos s.Q_pos _)

end Params

/-- The open lower cutoff on l is strengthened by the eventual scale estimates. -/
structure Valid (s : Params) : Prop where
  alpha : 0 < s.α
  upper : s.α < 1
  hc : 0 < s.c
  hc' : s.c ≤ 1
  hC : 1 ≤ s.C
  ht : 0 < s.τ
  ht' : s.τ ≤ 1
  hV : 1 ≤ s.CV
  hc₁ : 0 < s.c₁
  hc₁' : s.c₁ ≤ 1
  hg : 0 < s.γ
  hg' : s.γ ≤ 1/16
  hM : 1 ≤ s.CM
  hc₀ : 0 < s.c₀
  hc₀' : s.c₀ ≤ s.c₁/16
  hl : 0 < s.l
  scale : 1 ≤ s.Hp
  height : s.H ≤ s.Q^3
  time : 0 < s.T
  limit : s.T ≤ s.L^40
  window : s.τ*s.l^40/s.Hp ≤ s.T
  hw : 0 < s.w

variable {s : Params}

theorem Valid.start (h : Valid s) : 0 ≤ s.T-s.τ*s.l^40/s.Hp :=
  sub_nonneg.mpr h.window

/-- Uniform time topology on all four paths. The topology of the third
factor is the full countable product of the uniform spatial jet topologies
restricted to the H3 class. -/
abbrev Paths (s : Params) :=
  C(s.I,Mat) × C(s.Ip,ℝ) × C(s.I,s.Field) × C(s.I,Source)

/-- H3 is encoded by the field class in the third coordinate. H1 includes
the matrix box and the lower bound on the final length in addition to the
parts needed by the clock estimates. H4 is imposed a.e. at each time. -/
structure Admissible (s : Params) (x : Paths s) : Prop where
  box : ∀ t ∈ s.I, FirstStretch.Box (rep x.1 t) (s.C*s.Hp)
  flow : ∃ F : Frame s.T (rep x.1), exp (s.c*s.l) ≤ F.g s.T ∧
    TimeChange.Data s.T s.Hp s.c s.C s.τ s.l s.L s.Q F (rep x.2.1)
  rough : ∀ t, Rough s.R s.γ s.c₁ s.L (x.2.2.2 t)
  even : ∀ t, ∀ᵐ y ∂volume, x.2.2.2 t (-y) = x.2.2.2 t y

abbrev Datum (s : Params) := {x : Paths s // Admissible s x}

namespace Datum

variable (x : Datum s)

def M := rep x.val.1
def b₀ := rep x.val.2.1
def p : C(s.I,s.Field) := x.val.2.2.1
def θ : C(s.I,Source) := x.val.2.2.2

def frame : Frame s.T x.M := x.property.flow.choose

theorem lower : exp (s.c*s.l) ≤ x.frame.g s.T :=
  x.property.flow.choose_spec.1

theorem data : TimeChange.Data s.T s.Hp s.c s.C s.τ s.l s.L s.Q x.frame x.b₀ :=
  x.property.flow.choose_spec.2

theorem box : ∀ t ∈ s.I, FirstStretch.Box (x.M t) (s.C*s.Hp) := x.property.box
theorem trace : ∀ t ∈ s.I, traceless (x.M t) := x.frame.trace

theorem M_apply (t : s.I) : x.M t = x.val.1 t := rep_of_mem _ t.property
theorem b₀_apply (t : s.Ip) : x.b₀ t = x.val.2.1 t := rep_of_mem _ t.property

theorem continuous : ContinuousOn x.M s.I :=
  continuousOn_iff_continuous_domRestrict.mpr
    (x.val.1.continuous.congr (fun t => (x.M_apply t).symm))

theorem reference : ContinuousOn x.b₀ s.Ip :=
  continuousOn_iff_continuous_domRestrict.mpr
    (x.val.2.1.continuous.congr (fun t => (x.b₀_apply t).symm))

theorem rough : ∀ t, Rough s.R s.γ s.c₁ s.L (x.θ t) := x.property.rough
theorem even : ∀ t, ∀ᵐ y ∂volume, x.θ t (-y) = x.θ t y := x.property.even

/-- The frame in the estimates is the length and direction of the first
column of the unique fundamental matrix on the physical time interval. -/
theorem fundamental (h : Valid s) :
    ∃ Y, FrameExistence.Fundamental s.T x.M Y ∧
      (∀ Z, FrameExistence.Fundamental s.T x.M Z → EqOn Z Y s.I) ∧
      ∀ t ∈ s.I, (Y t).det = 1 ∧
        x.frame.g t = FrameExistence.length (Y t (1,0)) ∧
        x.frame.e t = FrameExistence.axis (Y t (1,0)) := by
  obtain ⟨Y,hY,hu⟩ := FrameExistence.exists_unique h.time.le x.continuous
  exact ⟨Y,hY,hu,fun t ht =>
    ⟨hY.det x.trace ht,FrameExistence.frame_eq x.continuous hY x.frame ht⟩⟩

end Datum

theorem continuous_M (s : Params) :
    Continuous fun z : Datum s × s.I => z.1.M z.2 :=
  by
    have hp : Continuous (fun z : Datum s × s.I => z.1.val.1) := continuous_fst.subtypeVal.fst
    exact (hp.eval continuous_snd).congr
      (fun z => (z.1.M_apply z.2).symm)

theorem continuous_b₀ (s : Params) :
    Continuous fun z : Datum s × s.Ip => z.1.b₀ z.2 :=
  by
    have hp : Continuous (fun z : Datum s × s.Ip => z.1.val.2.1) := continuous_fst.subtypeVal.snd.fst
    exact (hp.eval continuous_snd).congr
      (fun z => (z.1.b₀_apply z.2).symm)

theorem path_p (s : Params) : Continuous (fun x : Datum s => x.p) :=
  continuous_subtypeVal.snd.snd.fst

theorem path_θ (s : Params) : Continuous (fun x : Datum s => x.θ) :=
  continuous_subtypeVal.snd.snd.snd

theorem continuous_p (s : Params) :
    Continuous fun z : Datum s × s.I => z.1.p z.2 :=
  ((path_p s).comp continuous_fst).eval continuous_snd

theorem continuous_θ (s : Params) :
    Continuous fun z : Datum s × s.I => z.1.θ z.2 :=
  ((path_θ s).comp continuous_fst).eval continuous_snd

open TopologicalSpace
open scoped Uniformity

theorem field_metrizable (s : Params) : MetrizableSpace s.Field := by
  have : IsCountablyGenerated (𝓤 (Compactness.PlaneJet (box s.R) StripProjection.Vec)) :=
    inferInstance
  let : MetrizableSpace (Compactness.PlaneJet (box s.R) StripProjection.Vec) :=
    PseudoMetrizableSpace.toMetrizableSpace
  exact MetrizableSpace.subtype _

instance firstCountable (s : Params) : FirstCountableTopology (Datum s) := by
  let : MetrizableSpace s.Field := field_metrizable s
  let : MetrizableSpace (Paths s) := by unfold Paths; infer_instance
  let : MetrizableSpace (Datum s) := MetrizableSpace.subtype {x : Paths s | Admissible s x}
  infer_instance

end Gsqg.GeneralInputs
