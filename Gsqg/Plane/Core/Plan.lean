module

public import Gsqg.Plane.Core.Start
public import Gsqg.Plane.Core.Widths
public import Gsqg.Plane.Core.Matrix.Clock
public import Gsqg.GeneralInputs

/-!
# Fixed numerical choices and the normalized physical family

All ordinary levels use the same constants. The general strip solver
uses the original width sequence. The compact coordinates and the
actual transported scalars are kept separate.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core

open MovingFrame
open StripSpace (Parameters)

structure Plan where
  b : ℝ
  τ : ℝ
  γ : ℝ
  c : ℝ
  C : ℝ
  cA : ℝ
  CA : ℝ
  lo : ℝ
  hi : ℝ
  β : ℝ
  c₀ : ℝ
  CV : ℝ
  Cw : ℝ

namespace Plan

abbrev T (p : Plan) := p.b^40
abbrev I (p : Plan) := Icc (0 : ℝ) p.T

def params (p : Plan) (a : Parameters) (n : ℕ) : GeneralInputs.Params where
  α := a.α
  c := p.c
  C := p.C
  τ := p.τ
  CV := p.CV
  c₁ := a.c / 2
  γ := p.γ
  CM := p.Cw + 6
  c₀ := p.c₀
  l := Scales.L p.b n
  Hp := Scales.H p.b n
  T := p.T
  w := a.width n

structure Ready (p : Plan) (a : Parameters) : Prop where
  box : Box a
  storage : StripMap.Ready a p.c p.C
  scale : a.L = Scales.L p.b
  lower : a.c = a.α * p.c / 2
  upper : a.C = 2 * a.α * p.C
  small : StripSource.Small a.enlarge p.C
  base : 4 ≤ p.b
  budget : 2 * PredictionRate.bound p.CA ≤ p.b
  widths : WidthScale p.γ p.b
  cpos : 0 < p.c
  cle : p.c ≤ 1
  Cle : 1 ≤ p.C
  γle : p.γ ≤ 1/16
  τpos : 0 < p.τ
  τle : p.τ ≤ 1/2
  cv : 1 ≤ p.CV
  cw : 2 ≤ p.Cw
  c₀pos : 0 < p.c₀
  c₀le : p.c₀ ≤ (a.c/2)/16
  first : Matrix.First p.cA p.CA p.lo p.hi p.c p.C p.τ p.b
  transition : ∀ n, LaterStretch.Transition a.α p.τ p.c₀ p.β p.cA p.CA p.lo p.hi p.c p.C
    (Scales.L p.b n)

namespace Ready

variable {p : Plan} {a : Parameters} (h : p.Ready a)
include h

theorem large : 1 < p.b := lt_of_lt_of_le (by norm_num : (1:ℝ) < 4) h.base
theorem time : 0 < p.T := pow_pos h.widths.base _
theorem window : p.τ ≤ 1 := h.τle.trans (by norm_num)

theorem scale_large (n : ℕ) : 4 ≤ Scales.L p.b n :=
  h.base.trans (Scales.initial_le_L h.large.le n)

theorem p_bound (n : ℕ) : Scales.p p.b n ≤ 2 :=
  Scales.p_bound h.widths.log h.widths.base n

theorem valid (n : ℕ) : GeneralInputs.Valid (p.params a n) := by
  have hv := Scales.interface_bounds h.large.le n
  have hw := Scales.window_le_final h.widths.log h.widths.base h.τpos.le h.window n
  have he : a.c / 2 ≤ 1 := by
    rw [h.lower]
    have := (mul_le_of_le_one_left h.cpos.le h.box.αlt.le).trans h.cle
    linarith
  exact ⟨h.box.αpos,h.box.αlt,h.cpos,h.cle,h.Cle,h.τpos,h.window,h.cv,
    half_pos h.box.cpos,he,h.widths.positive,h.γle,
    show 1 ≤ p.Cw+6 by linarith [h.cw],h.c₀pos,h.c₀le,
    Scales.L_pos h.widths.base n,hv.1,hv.2.2.1,h.time,hv.2.2.2,
    hw.1.trans hw.2,Real.exp_pos _⟩

end Ready
end Plan

/-- A normalized realization of the particular compact family. -/
structure Scene (p : Plan) (a : Parameters) where
  K : ℝ
  R : ℝ
  σ : ℝ
  η : ℝ
  q : Field
  kernel : 1 ≤ K
  seed : Seed R q
  scale : 0 < σ
  contraction : σ ≤ 1
  small : η ∈ Ioc (0 : ℝ) 1
  family : Family a.α K η p.T (normalizedTrial a q σ)

namespace Scene

variable {p : Plan} {a : Parameters} (d : Scene p a)

def M (n : ℕ) (x : a.enlarge.space) : ℝ → Mat :=
  observe a.α (prefixField a d.q d.σ x n) (d.family.Ψ x) (d.family.V x)

theorem bounded (h : Box a) (x : a.enlarge.space) :
    ∃ B : ℝ, ∀ n, ‖d.M n x p.T‖ ≤ B :=
  h.terminal d.seed d.scale x (d.family.flow x) (d.family.background x)

/-- A fixed finite prefix uses the actual flow and all its old plateaux.
Only the frame and reference have to be chosen jointly. -/
structure Stage (n : ℕ) (A : Set a.enlarge.space) where
  frame : ∀ x : A, Frame p.T (d.M n x.val)
  reference : A → ℝ → ℝ
  member : ∀ x, LaterStretch.Member p.c p.C p.τ (Scales.L p.b n) (Scales.H p.b n)
    (Scales.p p.b n) (frame x) (reference x)
  continuous : Continuous fun z : A × p.I => reference z.1 z.2.val
  recovered : ∀ x : A, ∃ r, Separated a d.q d.σ p.γ p.b x.val
    (d.family.Ψ x.val) n r (frame x)

end Scene

end Gsqg.Plane.Core
