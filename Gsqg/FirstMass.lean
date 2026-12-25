module

public import Gsqg.FirstLinear
public import Gsqg.StripLinearNorm
public import Gsqg.Mixed

@[expose] public section

/-!
# First-strip graph and source masses, Proposition 5.13, Step 4

All frequencies below are indexed by integers. The map to the physical
frequency is j ↦ j/m. Each integer contributes one atom. The two summands
of the source are the jet and the vertical constant, respectively.
-/

noncomputable section
open MeasureTheory Set
open Gsqg.Weighted (Front both)
open Gsqg.VerticalJet (Jet)
open Gsqg.FirstAnalytic (fv)
open Gsqg.FirstLinearSplit (fi)
open Gsqg.FirstLinear (freq Raw)
open Gsqg.StripLinearNorm (discount loss constant)
open scoped Gsqg.GraphFront ENNReal ComplexConjugate

namespace Gsqg.FirstMass

variable {F : Front} {L l : ℝ} {m : ℕ}

abbrev Family (F : Front) := ℤ → ℝ → Jet (both F) 1
abbrev Scalar := ℤ → ℝ → ℂ

def p (m : ℕ) (j : ℤ) := |freq m j|

def size (L l k : ℝ) (f : ℝ → Jet (both F) 1) :=
  let T := L^40
  let μ := T⁻¹
  let r := (L^78)⁻¹
  (1+k) * (discount L μ k * fv l T k r f + fi l T k r μ 0 f + fi l T k r μ 1 f)

def nm (L l : ℝ) (m : ℕ) (x : Family F) : ℝ≥0∞ :=
  ∑' j : ℤ, ENNReal.ofReal (size L l (p m j) (x j))

def cost (L : ℝ) (m : ℕ) (V V₀ V₁ : ℤ → ℝ) : ℝ≥0∞ :=
  ∑' j : ℤ, ENNReal.ofReal ((1+p m j) *
    (loss L (L^40)⁻¹ (p m j) * V j + (L^37)⁻¹ * (V₀ j + V₁ j)))

def factor (C Z D : ℝ) := ENNReal.ofReal (7 * constant C Z (D/4) 1)

/-- The data entering the graph equation on the closed time interval.
The negative coefficients are determined by the positive ones. -/
structure Admissible (L l : ℝ) (m : ℕ) (x : Family F) : Prop where
  cont : ∀ j, ContinuousOn (x j) (Icc (-(L^40)) 0)
  outside : ∀ j, ∀ t ∉ Icc (-(L^40)) (0:ℝ), x j t = 0
  zero : x 0 = 0
  real : ∀ j : ℤ, 0 < j → x (-j) = StripLinearHigh.reflect (x j)
  odd : ∀ j : ℤ, 0 < j → ∀ t ∈ Icc (-(L^40)) (0:ℝ), ∀ y ∈ both F,
    GraphEnergy.toFun F 1 (x j t) (-y) = -conj (GraphEnergy.toFun F 1 (x j t) y)
  ball : nm L l m x ≤ ENNReal.ofReal (L^250)⁻¹

structure Symmetric (L : ℝ) (N : Family F) (z : Scalar) : Prop where
  real : ∀ j : ℤ, 0 < j → N (-j) = StripLinearHigh.reflect (N j)
  scalar : ∀ j : ℤ, 0 < j → z (-j) = StripLinearHigh.scalar (z j)
  even : ∀ j : ℤ, 0 < j → ∀ t ∈ Icc (-(L^40)) (0:ℝ), ∀ y ∈ both F,
    GraphEnergy.toFun F 1 (N j t + GraphDuhamel.constant F (z j t)) (-y) =
      conj (GraphEnergy.toFun F 1 (N j t + GraphDuhamel.constant F (z j t)) y)

/-- Source controls before the selection. There is no condition on the
assembled source at j = 0. In particular, an input average is retained
through composition with the graph. -/
structure Control (L l : ℝ) (m : ℕ) (N : Family F) (z : Scalar)
    (V V₀ V₁ : ℤ → ℝ) : Prop where
  zero : V 0 = 0 ∧ V₀ 0 = 0 ∧ V₁ 0 = 0
  raw : ∀ j : ℤ, j ≠ 0 → Raw l (L^40) (p m j) (L^78)⁻¹ (L^40)⁻¹
    (V j) (V₀ j) (V₁ j) (N j) (z j)

def Small (L l : ℝ) (m : ℕ) (C Z D : ℝ) (N : Family F) (z : Scalar) (b : ℝ≥0∞) :=
  ∃ V V₀ V₁, Control L l m N z V V₀ V₁ ∧ factor C Z D * cost L m V V₀ V₁ ≤ b

/-- Input needed from the nonlinear estimates. No bounds on any
solution or on the inverse of the differential operator are assumed. -/
structure Source (L l : ℝ) (m : ℕ) (C Z D : ℝ) (N : Family F → Family F)
    (z : Family F → Scalar) : Prop where
  symm : ∀ x, Admissible L l m x → Symmetric L (N x) (z x)
  controls : ∀ x, Admissible L l m x → ∃ V V₀ V₁, Control L l m (N x) (z x) V V₀ V₁
  base : Small L l m C Z D (N 0) (z 0) (ENNReal.ofReal ((L^250)⁻¹/4))
  diff : ∀ x y, Admissible L l m x → Admissible L l m y →
    Small L l m C Z D (N x - N y) (z x - z y) (nm L l m (x-y)/4)

def onGrid (m : ℕ) (hm : 0 < m) (a : ℤ → ℝ≥0∞) (k : ℝ) : ℝ≥0∞ := by
  classical
  exact if h : k ∈ range (Mixed.firstGrid m hm) then a h.choose else 0

theorem integral (hm : 0 < m) (a : ℤ → ℝ≥0∞) :
    (∫⁻ k, onGrid m hm a k ∂Mixed.first m hm) = ∑' j, a j := by
  rw [Mixed.first, Mixed.atoms, lintegral_sum_measure]
  refine tsum_congr fun j => ?_
  rw [lintegral_dirac]
  have h : Mixed.firstGrid m hm j ∈ range (Mixed.firstGrid m hm) := ⟨j,rfl⟩
  rw [onGrid,dite_eq_left h,(Mixed.firstGrid m hm).injective h.choose_spec]

theorem nm_integral (hm : 0 < m) (x : Family F) :
    nm L l m x = ∫⁻ k, onGrid m hm
      (fun j => ENNReal.ofReal (size L l (p m j) (x j))) k ∂Mixed.first m hm :=
  (integral hm _).symm

end Gsqg.FirstMass
