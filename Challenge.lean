module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Finite maximal smooth lifetime for the generalized SQG equation

Fix an exponent strictly between zero and one. The scalar is transported
without forcing or dissipation by the rotated gradient of a fractional
inverse Laplacian on the square torus of period 2π. The asserted initial
datum is smooth, real, centrally even, mean zero and flat to every
positive order at its unique maximum. The second theorem permits any
prescribed positive real lifetime. These statements do not locate the
singularity or determine its profile.

The definitions below reproduce the frozen specification. Only the last
two declarations are comparison targets. Their bodies are intentionally
left open in this independent statement file. The solution imports the
proofs from a separate module.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal
namespace Gsqg

/-- Cartesian coordinates on the universal cover of the square torus. -/
abbrev Point := ℝ × ℝ
/-- Integer wave vector for the torus of period 2π in each coordinate. -/
abbrev Mode := ℤ × ℤ
/-- A real scalar on the plane, with periodicity imposed separately. -/
abbrev Field := Point → ℝ
/-- A time-dependent scalar field. Only the specified times are used. -/
abbrev Path := ℝ → Field
/-- A time-dependent vector field on the plane. -/
abbrev Velocity := ℝ → Point → Point

/-- The period vector corresponding to an integer pair. -/
def lattice (k : Mode) : Point := (2 * Real.pi * k.1, 2 * Real.pi * k.2)
/-- The closed square from −π to π in each coordinate. Its boundary has area zero. -/
def cell : Set Point := Icc (-Real.pi, -Real.pi) (Real.pi, Real.pi)

/-- The field descends to the quotient by the full period lattice. -/
def Periodic {E : Type*} (f : Point → E) : Prop :=
  ∀ x k, f (x + lattice k) = f x

/-- All orders of real differentiability on the cover, together with periodicity. -/
def SmoothPeriodic (f : Field) : Prop := ContDiff ℝ ∞ f ∧ Periodic f

/-- The integral over one fundamental square divided by its area. -/
def mean (f : Field) : ℝ := ((2 * Real.pi) ^ 2)⁻¹ * ∫ x in cell, f x

/-- The normalized coefficient at k, with the negative sign in the exponential. -/
def fourier (f : Field) (k : Mode) : ℂ :=
  (((2 * Real.pi) ^ 2)⁻¹ : ℝ) •
    ∫ x in cell, (f x : ℂ) * Complex.exp
      (-Complex.I * (((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2 : ℝ) : ℂ))

/-- Fourier multiplier of the scalar potential. Its zero mode vanishes. -/
def symbol (α : ℝ) (k : Mode) : ℝ :=
  if k = 0 then 0 else ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ (-1 + α / 2)

/-- The two real components have Fourier coefficients i Jk m(k) θ̂(k),
where J sends a pair (a,b) to (−b,a) and m is the scalar symbol. -/
def VelocityLaw (α : ℝ) (f : Field) (v : Point → Point) : Prop :=
  ∀ k : Mode,
    fourier (fun x => (v x).1) k = -(k.2 : ℂ) * Complex.I * symbol α k * fourier f k ∧
    fourier (fun x => (v x).2) k = (k.1 : ℂ) * Complex.I * symbol α k * fourier f k

/-- Closed smooth solutions, including the one-sided time equations.
The values of the total functions off the time interval are irrelevant. -/
structure Solves (α : ℝ) (f : Field) (S : ℝ) (θ : Path) (u : Velocity) : Prop where
  positive : 0 < S
  initial : θ 0 = f
  smooth : ContDiffOn ℝ ∞ (Function.uncurry θ) (Icc 0 S ×ˢ (univ : Set Point))
  velocitySmooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 S ×ˢ (univ : Set Point))
  periodic : ∀ t ∈ Icc 0 S, Periodic (θ t)
  velocityPeriodic : ∀ t ∈ Icc 0 S, Periodic (u t)
  law : ∀ t ∈ Icc 0 S, VelocityLaw α (θ t) (u t)
  transport : ∀ t ∈ Icc 0 S, ∀ x,
    HasDerivWithinAt (fun r => θ r x) (-(fderiv ℝ (θ t) x (u t x))) (Icc 0 S) t

/-- A smooth solution on the entire closed time interval from zero to S. -/
def ExistsThrough (α : ℝ) (f : Field) (S : ℝ) : Prop := ∃ θ u, Solves α f S θ u

/-- Supremum of all smooth solution lengths, allowing infinite lifetime. -/
def lifetime (α : ℝ) (f : Field) : ℝ≥0∞ :=
  ⨆ S : ℝ, ⨆ (_ : ExistsThrough α f S), ENNReal.ofReal S

/-- Includes strict extension through each regular endpoint and uniqueness
of the scalar and the associated velocity on every common interval. -/
structure Maximal (α : ℝ) (f : Field) (θ : Path) (u : Velocity) : Prop where
  positive : 0 < lifetime α f
  solves : ∀ S : ℝ, 0 < S → ENNReal.ofReal S < lifetime α f → Solves α f S θ u
  extendible : ∀ S : ℝ, ExistsThrough α f S → ENNReal.ofReal S < lifetime α f
  unique : ∀ S ψ v, Solves α f S ψ v →
    EqOn ψ θ (Icc 0 S) ∧ EqOn v u (Icc 0 S)

/-- Euclidean length of the spatial gradient at a point. -/
def gradSize (f : Field) (x : Point) : ℝ :=
  Real.sqrt ((fderiv ℝ f x (1, 0)) ^ 2 + (fderiv ℝ f x (0, 1)) ^ 2)

/-- Supremum of the spatial gradient length over one period cell. -/
def gradSup (f : Field) : ℝ≥0∞ := ⨆ x ∈ cell, ENNReal.ofReal (gradSize f x)

/-- The integral of the gradient supremum from zero up to but excluding T is infinite. -/
def Diverges (θ : Path) (T : ℝ) : Prop :=
  (∫⁻ t in Ico 0 T, gradSup (θ t)) = ⊤

/-- Maximal smooth solutions and the continuation criterion for arbitrary smooth periodic data. -/
def LocalTheory (α : ℝ) : Prop :=
  ∀ f, SmoothPeriodic f → ∃ θ u, Maximal α f θ u ∧
    ∀ T : ℝ, lifetime α f = ENNReal.ofReal T → Diverges θ T

/-- One smooth mean-zero datum has central symmetry, a unique strict maximum
modulo the full period lattice, and every positive-order derivative zero there. -/
structure Datum (f : Field) : Prop where
  regular : SmoothPeriodic f
  mean_zero : mean f = 0
  even : ∀ x, f (-x) = f x
  strict : ∀ x, x ∉ range lattice → f x < f 0
  flat : ∀ n : ℕ, 0 < n → iteratedFDeriv ℝ n f 0 = 0

/-- All datum properties, a positive finite maximal lifetime T and divergence
of the gradient integral for the same solution. -/
def BlowupAt (α T : ℝ) (f : Field) : Prop :=
  Datum f ∧ 0 < T ∧ lifetime α f = ENNReal.ofReal T ∧
    ∃ θ u, Maximal α f θ u ∧ Diverges θ T

/-- The existential assertion of Theorem 1.1. A real witness T is finite. -/
def MainStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∃ (f : Field) (T : ℝ), BlowupAt α T f

/-- The separate prescribed lifetime assertion following Theorem 1.1. -/
def PrescribedStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ T : ℝ, 0 < T → ∃ f : Field, BlowupAt α T f

/-- For each exponent strictly between zero and one, some datum has a finite
positive maximal smooth lifetime and a divergent gradient integral. -/
theorem main : MainStatement := by
  sorry

/-- At each such exponent every prescribed positive real lifetime is attained
by a datum with the same qualitative properties. -/
theorem prescribed : PrescribedStatement := by
  sorry

end Gsqg
