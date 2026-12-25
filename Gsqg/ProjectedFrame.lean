module

public import Gsqg.TerminalMatrix
public import Gsqg.ClockContinuity

@[expose] public section

/-! The inductive frame in the strip map. The compact interval carries
the actual retracted matrix. Outside the interval the extension by zero
is used only to express derivatives within the interval. -/

noncomputable section
namespace Gsqg.Outer.Prediction

open Set StripMatrix MovingFrame FrameExistence StripSpace
open scoped NNReal

variable {a : Parameters} {T : ℝ}
  (p : Prediction a T) (v : StripSource.Family a T) (j : ℕ)
  (hα : 0 < a.α) (h1 : a.α < 1) (hd : StripData.Conclusions a)

def path : C(a.space × Icc 0 T, Mat) :=
  ⟨fun z => operator (p.projected v j hα h1 hd z.1) z.2,
    by
      have h : Continuous fun z : a.space × Icc 0 T =>
          (p.projected v j hα h1 hd z.1,z.2) :=
        ((p.continuous_projected v j hα h1 hd).comp continuous_fst).prodMk continuous_snd
      have q := continuous_operator.comp h
      exact q⟩

theorem path_trace (z : a.space × Icc 0 T) :
    traceless (p.path v j hα h1 hd z) :=
  operator_trace (p.projected_trace v j hα h1 hd z.1) z.2

def coefficient (x : a.space) (t : ℝ) : Mat :=
  if ht : t ∈ Icc 0 T then p.path v j hα h1 hd (x,⟨t,ht⟩) else 0

theorem coefficient_on (x : a.space) (t : Icc 0 T) :
    p.coefficient v j hα h1 hd x t = p.path v j hα h1 hd (x,t) :=
  dite_eq_left t.property

theorem joint : Continuous fun z : a.space × Icc 0 T =>
    p.coefficient v j hα h1 hd z.1 z.2 :=
  (p.path v j hα h1 hd).continuous.congr fun z =>
    (p.coefficient_on v j hα h1 hd z.1 z.2).symm

variable (hT : 0 ≤ T)

def frame (x : a.space) : Frame T (p.coefficient v j hα h1 hd x) :=
  let F := (exists_unique hT (matrix_slice (p.joint v j hα h1 hd) x)).choose_spec.1
  F.frame fun t ht => by
    rw [coefficient,dite_eq_left ht]
    exact p.path_trace v j hα h1 hd _

theorem regular : ContinuousFrame (p.frame v j hα h1 hd hT) :=
  frame_continuous hT (p.joint v j hα h1 hd) _

def stretch : C(a.space,ℝ) :=
  ⟨fun x => (p.frame v j hα h1 hd hT x).g T,
    by
      let t : Icc 0 T := ⟨T,hT,le_rfl⟩
      have q : Continuous fun x : a.space => (x,t) := continuous_id.prodMk continuous_const
      have h := (p.regular v j hα h1 hd hT).g.comp q
      exact h⟩

theorem stretch_pos (x : a.space) : 0 < p.stretch v j hα h1 hd hT x :=
  (p.frame v j hα h1 hd hT x).positive _ ⟨hT,le_rfl⟩

def direction : C(a.space × Icc 0 T,Point) :=
  ⟨fun z => (p.frame v j hα h1 hd hT z.1).e z.2, (p.regular v j hα h1 hd hT).e⟩

def rate (H : ℝ) : C(a.space × Icc 0 T,ℝ) :=
  ⟨fun z => ClockContinuity.vel a.α H (p.frame v j hα h1 hd hT) z.1 z.2,
    (ClockContinuity.fields (F := p.frame v j hα h1 hd hT) (f := 1)
      (α := a.α) (H := H) hT (p.joint v j hα h1 hd)).speed⟩

theorem rate_terminal (H : ℝ) (x : a.space) :
    p.rate v j hα h1 hd hT H (x,⟨T,hT,le_rfl⟩) = H := by
  change H * (p.stretch v j hα h1 hd hT x / p.stretch v j hα h1 hd hT x) ^ a.α = H
  rw [div_self (p.stretch_pos v j hα h1 hd hT x).ne', Real.one_rpow, mul_one]

/-- Build the next uncorrected matrix from the previous assigned
matrix and the new strip's central derivative. -/
def successor (H : ℝ) (A : C(a.space × Icc 0 T,Mat)) (hA : ∀ z, traceless (A z))
    (r : Radius a T) (t₀ : Icc 0 T) (ρ L : ℝ≥0) : Prediction a T where
  radius := r
  start := t₀
  tolerance := ρ
  lip := L
  predicted := encode (prediction (p.path v j hα h1 hd) A (p.direction v j hα h1 hd hT)
    (p.rate v j hα h1 hd hT H))
  trace := encode_trace _ (prediction_trace _ _ _ _ (p.path_trace v j hα h1 hd) hA)

theorem successor_eq (H : ℝ) (A : C(a.space × Icc 0 T,Mat)) (hA : ∀ z, traceless (A z))
    (r : Radius a T) (t₀ : Icc 0 T) (ρ L : ℝ≥0) (x : a.space) (t : Icc 0 T) :
    let e := (p.frame v j hα h1 hd hT x).e t
    operator ((p.successor v j hα h1 hd hT H A hA r t₀ ρ L).predicted x) t =
      p.coefficient v j hα h1 hd x t +
      p.rate v j hα h1 hd hT H (x,t) •
        (rotation e).comp ((A (x,t)).comp (transpose e)) := by
  rw [p.coefficient_on v j hα h1 hd x t]
  exact encode_operator _ x t

end Gsqg.Outer.Prediction
