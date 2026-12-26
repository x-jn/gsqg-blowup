module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Finite maximal smooth lifetime for the generalized SQG equation

Fix an exponent strictly between zero and one. The scalar is transported
without forcing or dissipation by the rotated gradient of a fractional
inverse Laplacian on the square torus of period 2π. The asserted initial
datum is smooth, real, centrally even, mean zero and flat to every
positive order at its unique maximum. The second theorem permits any
prescribed positive real lifetime. These two statements leave the location
and profile of the singularity unspecified.

The original torus definitions and both comparison targets are retained.
The remaining sections specify the plane, the periodic covering, local
insertion, and density with prescribed frequencies on both domains. Each theorem here specifies an independent comparison target.
All proofs are supplied separately. No proof module imports this file.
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

-- Keep the proof carried by polymorphic numerals independent of the
-- order in which the torus and plane declarations were compiled.
local instance Gsqg.Plane.twoAtLeastTwo : Nat.AtLeastTwo 2 := inferInstance

/-! ## Continuous frequencies and the planar transport equation -/

open Filter
open scoped FourierTransform RealInnerProductSpace Topology

namespace Gsqg.Plane

/-- The Euclidean plane with its standard metric and volume. -/
abbrev E := EuclideanSpace ℝ (Fin 2)
/-- Real Schwartz functions on the plane. -/
abbrev Data := SchwartzMap E ℝ
/-- Weighted Fourier representatives, identified almost everywhere. -/
abbrev Spectrum := Lp ℂ 2 (volume : Measure E)
abbrev ScalarPath := ℝ → Data
abbrev VectorPath := ℝ → E → E

/-- Inclusion of the real scalar into the complex Schwartz space. -/
def complexify (f : Data) : SchwartzMap E ℂ := f.postcompCLM Complex.ofRealCLM

/-- Mathlib uses cycles per unit length. The external argument ξ of
`fourier` is the angular wave vector, so the phase is exp(-i x·ξ). -/
def fourier (f : Data) (ξ : E) : ℂ :=
  (𝓕 (complexify f)) ((2 * Real.pi)⁻¹ • ξ)

/-- Use cycles as the integration variable, with angular frequency 2πζ.
This convention incorporates the Plancherel normalization. -/
def weighted (s : ℝ) (f : Data) (ζ : E) : ℂ :=
  ((1 + (2 * Real.pi * ‖ζ‖) ^ 2) ^ (s / 2) : ℝ) • (𝓕 (complexify f)) ζ

/-- Membership is explicit. No default value of an ill-defined integral
or infinite seminorm can certify smallness. -/
def Represents (s : ℝ) (f : Data) (F : Spectrum) : Prop :=
  (F : E → ℂ) =ᵐ[volume] weighted s f

def Small (s ε : ℝ) (f : Data) : Prop :=
  ∃ F : Spectrum, Represents s f F ∧ ‖F‖ < ε

/-- Central inversion about the origin. -/
def Central (f : Data) : Prop := ∀ x, f (-x) = f x

/-- Setting the flag to false imposes no condition. -/
def Parity (symmetric : Bool) (f : Data) : Prop := symmetric = true → Central f

/-- Completion of the indicated real test space in the inhomogeneous H^s norm,
realized in complex L² by the weighted Fourier transform. -/
def Hs (symmetric : Bool) (s : ℝ) : Set Spectrum :=
  closure {F | ∃ f : Data, Parity symmetric f ∧ Represents s f F}

def Compact (f : Data) : Prop := HasCompactSupport (f : E → ℝ)

def monomial (k : ℕ × ℕ) (x : E) : ℝ := x 0 ^ k.1 * x 1 ^ k.2

/-- Absolute convergence and vanishing through total degree m, including the mass. -/
def Moments (m : ℕ) (f : Data) : Prop :=
  ∀ k : ℕ × ℕ, k.1 + k.2 ≤ m →
    Integrable (fun x => monomial k x * f x) ∧ (∫ x, monomial k x * f x) = 0

/-- Pointwise vanishing on the closed angular-frequency ball. -/
def Gap (K : ℝ) (f : Data) : Prop := ∀ ξ : E, ‖ξ‖ ≤ K → fourier f ξ = 0

def rot (x : E) : E := !₂[-x 1, x 0]

def rieszConstant (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (α - 2) * Real.Gamma (α / 2) / (Real.pi * Real.Gamma (1 - α / 2))

/-- The locally integrable kernel J∇(cα |x|^(-α)), with an irrelevant
assigned value at the origin. -/
def kernel (α : ℝ) (x : E) : E :=
  (-α * rieszConstant α * ‖x‖ ^ (-2 - α)) • rot x

/-- The velocity is given by an absolutely convergent convolution at every point. -/
def Law (α : ℝ) (f : Data) (u : E → E) : Prop :=
  ∀ x : E, Integrable (fun y => f y • kernel α (x-y)) ∧
    u x = ∫ y, f y • kernel α (x-y)

/-- Joint smoothness includes one-sided time derivatives at both faces. -/
structure Solves (α : ℝ) (f : Data) (S : ℝ) (θ : ScalarPath) (u : VectorPath) : Prop where
  positive : 0 < S
  initial : θ 0 = f
  decay : ContinuousOn θ (Icc 0 S)
  smooth : ContDiffOn ℝ ∞ (fun p : ℝ × E => θ p.1 p.2) (Icc 0 S ×ˢ univ)
  velocitySmooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 S ×ˢ univ)
  law : ∀ t ∈ Icc 0 S, Law α (θ t) (u t)
  transport : ∀ t ∈ Icc 0 S, ∀ x : E,
    HasDerivWithinAt (fun r => θ r x)
      (-(fderiv ℝ (θ t : E → ℝ) x (u t x))) (Icc 0 S) t

def ExistsThrough (α : ℝ) (f : Data) (S : ℝ) : Prop := ∃ θ u, Solves α f S θ u

/-- Supremum of the endpoints of smooth closed-interval solutions. -/
def lifetime (α : ℝ) (f : Data) : ℝ≥0∞ :=
  ⨆ S : ℝ, ⨆ (_ : ExistsThrough α f S), ENNReal.ofReal S

/-- Compatibility, extendibility and uniqueness on each smooth closed interval. -/
structure Maximal (α : ℝ) (f : Data) (θ : ScalarPath) (u : VectorPath) : Prop where
  positive : 0 < lifetime α f
  solves : ∀ S : ℝ, 0 < S → ENNReal.ofReal S < lifetime α f → Solves α f S θ u
  extendible : ∀ S : ℝ, ExistsThrough α f S → ENNReal.ofReal S < lifetime α f
  unique : ∀ S ψ v, Solves α f S ψ v → EqOn ψ θ (Icc 0 S) ∧ EqOn v u (Icc 0 S)

def Short (α τ : ℝ) (g : Data) : Prop :=
  lifetime α g < ENNReal.ofReal τ ∧ ∃ θ u, Maximal α g θ u

/-- One nonnegative datum with a unique strict maximum flat to all orders. -/
structure Peak (g : Data) : Prop where
  compact : Compact g
  even : Central g
  nonneg : ∀ x, 0 ≤ g x
  nonzero : g ≠ 0
  strict : ∀ x : E, x ≠ 0 → g x < g 0
  flat : ∀ n : ℕ, 0 < n → iteratedFDeriv ℝ n (g : E → ℝ) 0 = 0

def AStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ P : ℝ, 0 < P →
    ∃ g : Data, Peak g ∧ lifetime α g = ENNReal.ofReal P ∧ ∃ θ u, Maximal α g θ u

def BStatement (symmetric : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Data, Parity symmetric f →
    ∀ s : ℝ, s < 1 + α → ∀ ε τ : ℝ, 0 < ε → 0 < τ → ∀ m : ℕ,
      ∃ b : Data, Parity symmetric b ∧ Compact b ∧ Moments m b ∧
        Small s ε b ∧ Short α τ (f + b)

def CStatement (symmetric : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Data, Parity symmetric f →
    ∀ s : ℝ, s < 1 + α → ∀ ε τ : ℝ, 0 < ε → 0 < τ → ∀ K : ℝ, 0 < K →
      ∃ b : Data, Parity symmetric b ∧ Gap K b ∧ Small s ε b ∧ Short α τ (f + b)

def DensityStatement (symmetric : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ s : ℝ, s < 1 + α → ∀ τ : ℝ, 0 < τ →
    ∀ F ∈ Hs symmetric s, ∀ ε : ℝ, 0 < ε →
      ∃ g : Data, Parity symmetric g ∧ Short α τ g ∧
        ∃ G : Spectrum, Represents s g G ∧ dist G F < ε

def DStatement : Prop := BStatement false ∧ CStatement false ∧ DensityStatement false

/-- The inhomogeneous Hölder norm is bounded by twice ε. -/
def HolderSmall (β ε : ℝ) (q : Data) : Prop :=
  (∀ x, |q x| < ε) ∧ ∀ x y, |q y - q x| ≤ ε * ‖y - x‖ ^ β

def LocalB (p : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Data, Parity p f →
    ∀ s β : ℝ, s < 1 + α → 0 < β → β < α → ∀ ε τ r : ℝ, 0 < ε → 0 < τ → 0 < r →
    ∀ m : ℕ, ∃ b : Data, Parity p b ∧ Compact b ∧
      tsupport (b : E → ℝ) ⊆ Metric.ball 0 r ∧ Moments m b ∧
      Small s ε b ∧ HolderSmall β ε b ∧ Short α τ (f + b)

def JointC (p : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Data, Parity p f →
    ∀ s β : ℝ, s < 1 + α → 0 < β → β < α → ∀ ε τ K : ℝ, 0 < ε → 0 < τ → 0 < K →
    ∃ b : Data, Parity p b ∧ Gap K b ∧
      Small s ε b ∧ HolderSmall β ε b ∧ Short α τ (f + b)

/-- A compact nonnegative peak with prescribed maximal lifetime. -/
theorem compact_peak : AStatement := by
  sorry

/-- Small even insertion in a disk with finitely many moments zero. -/
theorem local_moments : LocalB true := by
  sorry

/-- Small even insertion with a closed Fourier gap, in both norms. -/
theorem joint_gap : JointC true := by
  sorry

/-- The compact perturbation preserves the prescribed moments of the background. -/
theorem moments : BStatement true := by
  sorry

/-- The even perturbation vanishes in frequency on a prescribed ball. -/
theorem frequency_gap : CStatement true := by
  sorry

/-- Short-lived Schwartz data are dense among real centrally even targets. -/
theorem dense : DensityStatement true := by
  sorry

namespace Amplitude

/-- The operator norm here is the Euclidean length of the scalar gradient.
The supremum uses the whole plane. -/
def gradSup (f : Data) : ℝ≥0∞ :=
  ⨆ x : E, ENNReal.ofReal ‖fderiv ℝ (f : E → ℝ) x‖

end Amplitude

def weight (s : ℝ) (x : E) : ℝ :=
  (1 + (2 * Real.pi * ‖x‖) ^ 2) ^ (s / 2)

/-- A representative of the unweighted spectrum in angular coordinates.
Only its almost everywhere equivalence class is used. -/
def angularRepresentative (s : ℝ) (F : Spectrum) (ξ : E) : ℂ :=
  (weight s ((2 * Real.pi)⁻¹ • ξ))⁻¹ • F ((2 * Real.pi)⁻¹ • ξ)

/-- One positive tolerance for three quantities, with a strict budget
for their sum. -/
def JointSmall (s β ε : ℝ) (b : Data) : Prop :=
  ∃ d : ℝ, 0 < d ∧ 3 * d < ε ∧ Small s d b ∧ HolderSmall β d b

/-- Divergence of the gradient integral for the same maximal solution,
also at every power q ≥ α. -/
def Breakdown (α T : ℝ) (g : Data) : Prop :=
  0 < T ∧ lifetime α g = ENNReal.ofReal T ∧
    ∃ θ u, Maximal α g θ u ∧
      (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t)) = ⊤ ∧
      (∀ q : ℝ, α ≤ q → (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t) ^ q) = ⊤) ∧
      Tendsto (fun t => (Amplitude.gradSup (θ t)).toReal) (𝓝[<] T) atTop

def Early (α τ : ℝ) (g : Data) : Prop :=
  ∃ T : ℝ, T < τ ∧ Breakdown α T g

def PeakResult : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ P : ℝ, 0 < P →
    ∀ s β : ℝ, s < 1 + α → 0 < β → β < α →
    ∀ ε r : ℝ, 0 < ε → 0 < r → ∃ g : Data, Peak g ∧
      tsupport (g : E → ℝ) ⊆ Metric.ball 0 r ∧ JointSmall s β ε g ∧ Breakdown α P g

def MomentResult (p : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Data, Parity p f →
    ∀ s β : ℝ, s < 1 + α → 0 < β → β < α →
    ∀ ε τ r : ℝ, 0 < ε → 0 < τ → 0 < r → ∀ m : ℕ,
      ∃ b : Data, b ≠ 0 ∧ lifetime α (f+b) < lifetime α f ∧
        Parity p b ∧ Compact b ∧ tsupport (b : E → ℝ) ⊆ Metric.ball 0 r ∧
        Moments m b ∧ JointSmall s β ε b ∧ Early α τ (f + b)

def GapResult (p : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Data, Parity p f →
    ∀ s β : ℝ, s < 1 + α → 0 < β → β < α →
    ∀ ε τ K : ℝ, 0 < ε → 0 < τ → 0 < K →
      ∃ b : Data, b ≠ 0 ∧ lifetime α (f+b) < lifetime α f ∧
        Parity p b ∧ Gap K b ∧ (∀ m, Moments m b) ∧
        EqOn (fourier (f + b)) (fourier f) (Metric.closedBall 0 K) ∧
        JointSmall s β ε b ∧ Early α τ (f + b)

def PrescribedResult (p : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ P : ℝ, 0 < P →
    ∀ s β : ℝ, s < 1 + α → 0 < β → β < α → ∀ ε : ℝ, 0 < ε →
      (∀ r : ℝ, 0 < r → ∀ m : ℕ, ∃ b : Data, Parity p b ∧ Compact b ∧
        tsupport (b : E → ℝ) ⊆ Metric.ball 0 r ∧ Moments m b ∧
        JointSmall s β ε b ∧ Breakdown α P b) ∧
      (∀ K : ℝ, 0 < K → ∃ b : Data, Parity p b ∧ Gap K b ∧
        (∀ m, Moments m b) ∧ JointSmall s β ε b ∧ Breakdown α P b)

/-- An affine constraint requires agreement almost everywhere with a fixed smooth spectrum. -/
def ApproximationResult (p : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ s : ℝ, s < 1 + α → ∀ τ : ℝ, 0 < τ →
    ∀ F ∈ Hs p s, ∀ ε : ℝ, 0 < ε →
      (∃ g : Data, Parity p g ∧ Compact g ∧ Early α τ g ∧
        ∃ G : Spectrum, Represents s g G ∧ dist G F < ε) ∧
      ∀ K : ℝ, 0 < K → ∀ f₀ : Data, Parity p f₀ →
        angularRepresentative s F =ᵐ[volume.restrict (Metric.closedBall (0 : E) K)] fourier f₀ →
        ∃ g : Data, Parity p g ∧ Early α τ g ∧
          EqOn (fourier g) (fourier f₀) (Metric.closedBall 0 K) ∧
          ∃ G : Spectrum, Represents s g G ∧ dist G F < ε

/-- A local theory statement that uses only quantities in the problem. -/
def RegularityResult : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ, 0 < C ∧ ∀ g : Data,
    (∃ θ u, Maximal α g θ u) ∧
    (∀ S : ℝ, ExistsThrough α g S ↔ 0 < S ∧ ENNReal.ofReal S < lifetime α g) ∧
    ∀ T : ℝ, 0 < T → lifetime α g = ENNReal.ofReal T →
      Breakdown α T g ∧ ∀ θ u, Maximal α g θ u → ∀ t ∈ Ico 0 T,
        1 ≤ C * (SchwartzMap.seminorm ℝ 0 0 g) ^ (1 - α) *
          (Amplitude.gradSup (θ t)).toReal ^ α * (T - t)

/-- Local theory, uniqueness and the gradient lower bound for any finite lifetime. -/
theorem regularity : RegularityResult := by
  sorry

/-- Prescribe time, support radius and size for a single flat peak. -/
theorem theoremA : PeakResult := by
  sorry

/-- A nonzero compact moment correction strictly shortens the even background's life. -/
theorem theoremB : MomentResult true := by
  sorry

/-- Even insertion preserving the closed Fourier ball and every polynomial moment. -/
theorem theoremC : GapResult true := by
  sorry

/-- Even data at zero background with an exact lifetime, in either constraint class. -/
theorem prescribed_even : PrescribedResult true := by
  sorry

/-- Even approximation by compact data or with specified low frequencies. -/
theorem density_even : ApproximationResult true := by
  sorry

end Gsqg.Plane

/-! ## Prescribed-time periodic data with a high-frequency gap -/

namespace Gsqg.Replica

/-- Angular Fourier contribution to the squared inhomogeneous Sobolev
norm, with normalized Lebesgue measure on the square torus. -/
def energy (s : ℝ) (f : Field) (k : Mode) : ℝ :=
  (1 + (k.1 : ℝ)^2 + (k.2 : ℝ)^2) ^ s * ‖fourier f k‖ ^ 2

/-- A single datum has a prescribed lifetime, a Fourier gap containing the
requested closed ball, small supremum and Sobolev norms, and a finite grid
of infinitely flat global maxima. Summability is explicit. We use the
unnormalized Lebesgue Sobolev norm, hence the prefactor (2π)². -/
def Statement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ s : ℝ, s < α → ∀ T ε K : ℝ, 0 < T → 0 < ε → 0 < K →
    ∃ f : Field, SmoothPeriodic f ∧ mean f = 0 ∧ (∀ x, f (-x) = f x) ∧
      (∃ C : ℝ, C < ε ∧ ∀ x, |f x| ≤ C) ∧
      Summable (energy s f) ∧ (2 * Real.pi)^2 * (∑' k, energy s f k) < ε ^ 2 ∧
      (∀ k : Mode, (k.1 : ℝ)^2 + (k.2 : ℝ)^2 ≤ K ^ 2 → fourier f k = 0) ∧
      (∃ n : ℕ, K < n ∧ ∀ x : Point,
        ((n : ℝ) • x ∈ range lattice → f x = f 0 ∧
          ∀ j : ℕ, 0 < j → iteratedFDeriv ℝ j f x = 0) ∧
        ((n : ℝ) • x ∉ range lattice → f x < f 0)) ∧
      lifetime α f = ENNReal.ofReal T ∧ ∃ θ u, Maximal α f θ u ∧ Diverges θ T

/-- Periodic covering construction for s < α, including all the lifted maxima. -/
theorem small : Statement := by
  sorry

end Gsqg.Replica

/-! ## Arbitrary backgrounds and spatial localization -/

open scoped ComplexConjugate Real
namespace Gsqg.Plane

/-- Moment insertion, spectral insertion and density without symmetry. -/
theorem theoremD : DStatement := by
  sorry

/-- Compact insertion about zero for an arbitrary Schwartz background. -/
theorem unrestricted_moments : MomentResult false := by
  sorry

/-- Preserve a full low-frequency ball for any Schwartz background. -/
theorem unrestricted_gap : GapResult false := by
  sorry

/-- Unrestricted zero-background alternatives with prescribed lifetime. -/
theorem prescribed_all : PrescribedResult false := by
  sorry

/-- Compact and affine approximation in the whole real Sobolev space. -/
theorem density_all : ApproximationResult false := by
  sorry

namespace Multiplier

/-- Phase of the inverse transform in angular coordinates. -/
def phase (x ξ : E) : ℂ := Complex.exp (↑(ξ 0 * x 0 + ξ 1 * x 1) * Complex.I)

end Multiplier

open Multiplier

/-- The angular-frequency symbol of the `j`-th velocity component. -/
def velocitySymbol (α : ℝ) (j : Fin 2) (ξ : E) : ℂ :=
  Complex.I * (rot ξ j : ℂ) * (↑(‖ξ‖ ^ (α - 2) : ℝ) : ℂ)

/-- The angular Fourier transform of one component of the velocity. -/
def velocitySpectrum (α : ℝ) (f : Data) (j : Fin 2) (ξ : E) : ℂ :=
  velocitySymbol α j ξ * fourier f ξ

/-- Inversion as an equality of absolutely convergent integrals.
This is an exact prescription at each point, without a free vector field. -/
def FourierLaw (α : ℝ) (f : Data) (u : E → E) : Prop :=
  ∀ (x : E) (j : Fin 2),
    Integrable (fun ξ => phase x ξ * velocitySpectrum α f j ξ) ∧
    (u x j : ℂ) = ((2 * π) ^ 2 : ℝ)⁻¹ • ∫ ξ, phase x ξ * velocitySpectrum α f j ξ

/-- Equivalence of the normalized kernel and angular Fourier prescriptions. -/
theorem law_iff_fourierLaw {α : ℝ} (ha : 0 < α) (hu : α < 1) (f : Data) (u : E → E) :
    Law α f u ↔ FourierLaw α f u := by
  sorry

namespace Frequency

/-- A compactly supported Schwartz function with a spectral gap must vanish. -/
theorem compact_gap_zero {K : ℝ} (hK : 0 < K) {f : Data} (hc : Compact f) (hf : Gap K f) :
    f = 0 := by
  sorry

end Frequency

namespace Spatial.Translation

def EvenAt (a : E) (f : Data) : Prop := ∀ x : E, f (a - x) = f (a + x)

end Spatial.Translation

namespace Tests

variable {ι : Type}

/-- The integrals against all prescribed tests exist absolutely and vanish. -/
def Vanishes (φ : ι → E → ℝ) (f : Data) : Prop :=
  ∀ i, Integrable (fun x => φ i x * f x) ∧ (∫ x, φ i x * f x) = 0

end Tests

/-- Vanishing on the entire real line in each direction, including the origin. -/
def LineGaps (D : Finset E) (f : Data) : Prop :=
  ∀ v ∈ D, ∀ t : ℝ, fourier f (t • v) = 0

namespace Local

open Metric

/-- Pointwise supremum of the differential norm on any spatial set. -/
def gradOn (A : Set E) (f : Data) : ℝ≥0∞ :=
  ⨆ x ∈ A, ENNReal.ofReal ‖fderiv ℝ f x‖

/-- Identify the product chart with the Euclidean plane, preserving the ordered coordinates. -/
def L : Point ≃L[ℝ] E :=
  ({
    toFun := fun x => !₂[x.1, x.2]
    invFun := fun y => (y 0, y 1)
    left_inv := fun _ => rfl
    right_inv := by intro y; ext i; fin_cases i <;> rfl
    map_add' := by intro x y; ext i; fin_cases i <;> rfl
    map_smul' := by intro c x; ext i; fin_cases i <;> rfl
  } : Point ≃ₗ[ℝ] E).toContinuousLinearEquiv

/-- Limits of positions where gradients diverge as time approaches T from below. -/
def singularSet (T : ℝ) (θ : ScalarPath) : Set E :=
  {x | ∃ t : ℕ → ℝ, ∃ z : ℕ → E, (∀ n, t n ∈ Ico 0 T) ∧
    Tendsto t atTop (𝓝[<] T) ∧ Tendsto z atTop (𝓝 x) ∧
    Tendsto (fun n => ‖fderiv ℝ (θ (t n)) (z n)‖) atTop atTop}

/-- Concentration includes the Lebesgue essential suprema. The bound
off the prescribed set is pointwise. -/
def Concentrated (α T B : ℝ) (θ : ScalarPath) (A : Set E) : Prop :=
  (∀ t ∈ Ico 0 T, ∀ x ∉ A, ‖fderiv ℝ (θ t) x‖ ≤ B) ∧
  Tendsto (fun t => gradOn A (θ t)) (𝓝[<] T) (𝓝 ⊤) ∧
  (∫⁻ t in Ico 0 T, eLpNorm (fun x => ‖fderiv ℝ (θ t) x‖) ⊤ (volume.restrict A)) = ⊤ ∧
  ∀ q : ℝ, α ≤ q →
    (∫⁻ t in Ico 0 T, eLpNorm (fun x => ‖fderiv ℝ (θ t) x‖) ⊤ (volume.restrict A) ^ q) = ⊤

/-- Smooth exterior trace, uniform with an error linear in remaining time at each order. -/
def SmoothLimit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → E → V) (T : ℝ) (A : Set E) : Prop :=
  ∃ (W : Set E) (g : E → V), IsOpen W ∧ A ⊆ W ∧ ContDiffOn ℝ ∞ g W ∧
    TendstoUniformlyOn f g (𝓝[<] T) W ∧ ∀ n : ℕ,
      TendstoUniformlyOn (fun t => iteratedFDeriv ℝ n (f t))
        (iteratedFDeriv ℝ n g) (𝓝[<] T) W ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T, ∀ x ∈ W,
        ‖iteratedFDeriv ℝ n (f t) x - iteratedFDeriv ℝ n g x‖ ≤ C * (T-t)

-- Give the scalar action in the trajectory derivative the same stable
-- name in the two independently elaborated statement environments.
local instance trajectoryContinuousSMul : ContinuousSMul ℝ E := inferInstance

/-- One disk about a limiting particle contains the nonempty compact singular set. -/
def Confined (T : ℝ) (x₀ : E) (Ω : Set E) (θ : ScalarPath) (u : VectorPath) : Prop :=
  (singularSet T θ).Nonempty ∧ IsCompact (singularSet T θ) ∧
    ∃ (X : ℝ → E) (x : E) (r : ℝ), 0 < r ∧ X 0 = x₀ ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt X (u t (X t)) (Ico 0 T) t) ∧
      Tendsto X (𝓝[<] T) (𝓝 x) ∧ singularSet T θ ⊆ closedBall x r ∧
      closedBall x r ⊆ Ω

def Localized (α : ℝ) (x₀ : E) (Ω : Set E) (g : Data) : Prop :=
  ∃ (T : ℝ) (θ : ScalarPath) (u : VectorPath), 0 < T ∧
    lifetime α g = ENNReal.ofReal T ∧ Maximal α g θ u ∧
    (∃ B : ℝ, 0 ≤ B ∧ Concentrated α T B θ Ω) ∧
    SmoothLimit (fun t => (θ t : E → ℝ)) T Ωᶜ ∧
    SmoothLimit u T Ωᶜ ∧ Confined T x₀ Ω θ u

end Local

open Spatial

def AtCenter (p : Bool) (a : E) (f : Data) : Prop :=
  p = true → Translation.EvenAt a f

/-- Common conclusions for one perturbation of one background. -/
def Placed (p : Bool) (α s β ε τ : ℝ) (a : E) (Ω : Set E) (f b : Data) : Prop :=
  b ≠ 0 ∧ lifetime α (f+b) < lifetime α f ∧ AtCenter p a b ∧
    JointSmall s β ε b ∧ Early α τ (f+b) ∧ Local.Localized α a Ω (f+b)

/-- Each alternative has its own witness. All demands within an alternative are simultaneous. -/
def PlacementResult (p : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Data, ∀ a : E, AtCenter p a f →
    ∀ Ω : Set E, IsOpen Ω → a ∈ Ω →
    ∀ s β : ℝ, s < 1 + α → 0 < β → β < α →
    ∀ ε τ : ℝ, 0 < ε → 0 < τ →
    (∀ r : ℝ, 0 < r → ∀ m : ℕ, ∀ (ι : Type) [Fintype ι] (φ : ι → E → ℝ),
      (∀ i, AnalyticAt ℝ (φ i) a) →
        ∃ b : Data, Placed p α s β ε τ a Ω f b ∧ Compact b ∧
          tsupport (b : E → ℝ) ⊆ Metric.ball a r ∧ Moments m b ∧ Tests.Vanishes φ b) ∧
    (∀ r : ℝ, 0 < r → ∀ m : ℕ, ∀ D : Finset E,
      ∃ b : Data, Placed p α s β ε τ a Ω f b ∧ Compact b ∧
        tsupport (b : E → ℝ) ⊆ Metric.ball a r ∧ Moments m b ∧ LineGaps D b) ∧
    (∀ K : ℝ, 0 < K → ∃ b : Data, Placed p α s β ε τ a Ω f b ∧
      Gap K b ∧ (∀ m, Moments m b) ∧
        EqOn (fourier (f+b)) (fourier f) (Metric.closedBall 0 K))

def LocalPeakResult : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ P : ℝ, 0 < P →
    ∀ Ω : Set E, IsOpen Ω → 0 ∈ Ω → ∀ s β : ℝ, s < 1+α → 0 < β → β < α →
    ∀ ε r : ℝ, 0 < ε → 0 < r → ∃ g : Data, Peak g ∧
      tsupport (g : E → ℝ) ⊆ Metric.ball 0 r ∧ JointSmall s β ε g ∧
        Breakdown α P g ∧ Local.Localized α 0 Ω g

/-- Confine all singular points of the prescribed-time flat peak to a chosen neighborhood. -/
theorem placed_peak : LocalPeakResult := by
  sorry

/-- Insert about the symmetry center while confining the singular set. -/
theorem placed_even : PlacementResult true := by
  sorry

/-- Insert at any chosen center, with separate compact and spectral alternatives. -/
theorem placed : PlacementResult false := by
  sorry

/-- All conditions concern a single nonzero datum on the plane. -/
def PrescribedPlaced (p : Bool) (α s β ε P : ℝ) (a : E) (Ω : Set E) (b : Data) : Prop :=
  b ≠ 0 ∧ AtCenter p a b ∧ JointSmall s β ε b ∧ Breakdown α P b ∧ Local.Localized α a Ω b

/-- The support ball and the open set confining the singularities are
independent. The last option preserves the full closed frequency ball. -/
def PrescribedPlacementResult (p : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ P : ℝ, 0 < P →
    ∀ a : E, ∀ Ω : Set E, IsOpen Ω → a ∈ Ω →
    ∀ s β : ℝ, s < 1 + α → 0 < β → β < α → ∀ ε : ℝ, 0 < ε →
    (∀ r : ℝ, 0 < r → ∀ m : ℕ, ∀ (ι : Type) [Fintype ι] (φ : ι → E → ℝ),
      (∀ i, AnalyticAt ℝ (φ i) a) →
        ∃ b : Data, PrescribedPlaced p α s β ε P a Ω b ∧ Compact b ∧
          tsupport (b : E → ℝ) ⊆ Metric.ball a r ∧ Moments m b ∧ Tests.Vanishes φ b) ∧
    (∀ r : ℝ, 0 < r → ∀ m : ℕ, ∀ D : Finset E,
      ∃ b : Data, PrescribedPlaced p α s β ε P a Ω b ∧ Compact b ∧
        tsupport (b : E → ℝ) ⊆ Metric.ball a r ∧ Moments m b ∧ LineGaps D b) ∧
    (∀ K : ℝ, 0 < K → ∃ b : Data, PrescribedPlaced p α s β ε P a Ω b ∧
      Gap K b ∧ ∀ m, Moments m b)

/-- Prescribe the time and neighborhood while retaining central symmetry. -/
theorem prescribed_placed_even : PrescribedPlacementResult true := by
  sorry

/-- Prescribe the time and neighborhood with no symmetry requirement. -/
theorem prescribed_placed : PrescribedPlacementResult false := by
  sorry

/-- One point works simultaneously for every neighborhood and every power q ≥ α. -/
theorem singular_point (α : ℝ) (ha : 0 < α) (hu : α < 1) (f : Data)
    (θ : ScalarPath) (u : VectorPath) (hm : Maximal α f θ u)
    (T : ℝ) (ht : 0 < T) (he : lifetime α f = ENNReal.ofReal T) :
    IsCompact (Local.singularSet T θ) ∧
      ∃ x ∈ Local.singularSet T θ, ∀ U : Set E, IsOpen U → x ∈ U → ∀ q : ℝ, α ≤ q →
        (∫⁻ t in Ico 0 T, eLpNorm (fun y => ‖fderiv ℝ (θ t) y‖) ⊤ (volume.restrict U) ^ q) = ⊤ := by
  sorry

end Gsqg.Plane

/-! ## Periodic insertion and affine density -/

namespace Gsqg.Decay

def weight (k : Mode) : ℝ := 1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|

end Gsqg.Decay

namespace Gsqg.Synthesis

abbrev weight := Decay.weight

def Moments (a : Mode → ℂ) : Prop :=
  ∀ n : ℕ, Summable (fun k => weight k ^ n * ‖a k‖)

def Symmetric (a : Mode → ℂ) : Prop := ∀ k, conj (a k) = a (-k)

end Gsqg.Synthesis

namespace Gsqg.Plane.Torus

open Local

/-- The open metric disk on the torus, pulled back to the periodic cover. -/
def InBall (c : Point) (r : ℝ) (x : Point) : Prop :=
  ∃ k : Mode, ‖Local.L (x-c-lattice k)‖ < r

def region (c : Point) (r : ℝ) : Set Point := cell ∩ {x | InBall c r x}

def localGradient (c : Point) (r : ℝ) (f : Field) : ℝ≥0∞ :=
  eLpNorm (Gsqg.gradSize f) ⊤ (volume.restrict (region c r))

def singularSet (T : ℝ) (θ : Path) : Set Point :=
  {x | ∃ t : ℕ → ℝ, ∃ z : ℕ → Point, (∀ n, t n ∈ Ico 0 T) ∧
    Tendsto t atTop (𝓝[<] T) ∧ Tendsto z atTop (𝓝 x) ∧
    Tendsto (fun n => Gsqg.gradSize (θ (t n)) (z n)) atTop atTop}

/-- Hölder seminorm bound on the universal cover in Euclidean distance. -/
def Oscillation (β ε : ℝ) (b : Field) : Prop :=
  ∀ x y, ‖b y - b x‖ ≤ ε * ‖L (y-x)‖ ^ β

/-- All integer points on the real span of each mode, including nonprimitive directions. -/
def LineGap (F : Finset Mode) (b : Field) : Prop :=
  ∀ k ∈ F, ∀ j : Mode, ∀ t : ℝ,
    ((j.1 : ℝ), (j.2 : ℝ)) = t • ((k.1 : ℝ), (k.2 : ℝ)) → Gsqg.fourier b j = 0

def lineModes (F : Finset Mode) : Set Mode :=
  {j | ∃ k ∈ F, ∃ t : ℝ,
    ((j.1 : ℝ), (j.2 : ℝ)) = t • ((k.1 : ℝ), (k.2 : ℝ))}

/-- One strict budget for the Sobolev norm, the uniform norm and the Hölder seminorm. -/
def SmallBoth (s β ε : ℝ) (b : Field) : Prop :=
  ∃ d : ℝ, 0 < d ∧ 3*d < ε ∧ (∀ x, ‖b x‖ < d) ∧ Oscillation β d b ∧
    Summable (Replica.energy s b) ∧ (2 * π)^2 * (∑' k, Replica.energy s b k) < d^2

def spectralEnergy (s : ℝ) (a : Mode → ℂ) (k : Mode) : ℝ :=
  (1 + (k.1 : ℝ)^2 + (k.2 : ℝ)^2)^s * ‖a k‖^2

/-- Angular character in the Fourier series, with the positive sign for inversion. -/
def torusPhase (k : Mode) (x : Point) : ℂ :=
  Complex.exp (↑((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2) * Complex.I)

/-- Conjugate symmetry, optional evenness about c and finite Sobolev energy. -/
structure CenteredHs (e : Bool) (c : Point) (s : ℝ) (a : Mode → ℂ) : Prop where
  real : Synthesis.Symmetric a
  even : e = true → ∀ k, a (-k) * torusPhase (-k) c = a k * torusPhase k c
  finite : Summable (spectralEnergy s a)

/-- The retained coefficients, extended by zero, have every absolute polynomial moment. -/
def RapidOn (K : Set Mode) (a : Mode → ℂ) : Prop :=
  Synthesis.Moments (K.indicator a)

/-- Periodic gradient blowup inside the disk and a uniform bound off it. -/
def Located (α τ : ℝ) (c : Point) (r : ℝ) (F : Field) : Prop :=
  ∃ T : ℝ, 0 < T ∧ T < τ ∧ Gsqg.lifetime α F = ENNReal.ofReal T ∧
    ∃ θ u, Gsqg.Maximal α F θ u ∧ Gsqg.Diverges θ T ∧
      Tendsto (fun t => Gsqg.gradSup (θ t)) (𝓝[<] T) (𝓝 ⊤) ∧
      (∃ M : ℝ, ∀ t ∈ Ico 0 T, ∀ x, ¬ InBall c r x → Gsqg.gradSize (θ t) x ≤ M) ∧
      (∫⁻ t in Ico 0 T, localGradient c r (θ t)) = ⊤ ∧
      Tendsto (fun t => localGradient c r (θ t)) (𝓝[<] T) (𝓝 ⊤) ∧
      IsCompact (cell ∩ singularSet T θ) ∧ (cell ∩ singularSet T θ).Nonempty ∧
      ∀ x ∈ singularSet T θ, InBall c r x

def PlacedStatement (e : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Field, SmoothPeriodic f → ∀ c : Point,
    (e = true → ∀ z, f (c-z) = f (c+z)) →
    ∀ s β : ℝ, s < 1 + α → 0 < β → β < α → ∀ ε τ r : ℝ, 0 < ε → 0 < τ → 0 < r →
    ∀ F : Finset Mode, ∃ b : Field, b ≠ 0 ∧ SmoothPeriodic b ∧
      (e = true → ∀ z, b (c-z) = b (c+z)) ∧
      (∀ x ∈ tsupport b, InBall c r x) ∧ LineGap F b ∧
      (∀ k ∈ lineModes F, Gsqg.fourier (f+b) k = Gsqg.fourier f k) ∧
      SmallBoth s β ε b ∧ Gsqg.lifetime α (f+b) < Gsqg.lifetime α f ∧
      Located α τ c r (f+b)

def PlacedApprox (e : Bool) (α s ε τ r : ℝ) (c : Point) (a : Mode → ℂ) (K : Set Mode) : Prop :=
  ∃ g : Field, SmoothPeriodic g ∧ (e = true → ∀ z, g (c-z) = g (c+z)) ∧
    CenteredHs e c s (Gsqg.fourier g) ∧ (∀ k ∈ K, Gsqg.fourier g k = a k) ∧
    Summable (spectralEnergy s (Gsqg.fourier g - a)) ∧
    (2 * π)^2 * (∑' k, spectralEnergy s (Gsqg.fourier g - a) k) < ε^2 ∧
    Located α τ c r g

/-- The infinite interpolation set is symmetric and lies on finitely many lines. -/
def PlacedDensityStatement (e : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ s : ℝ, s < 1 + α →
    ∀ c : Point, ∀ a : Mode → ℂ, CenteredHs e c s a →
    ∀ ε τ r : ℝ, 0 < ε → 0 < τ → 0 < r → ∀ F : Finset Mode,
      PlacedApprox e α s ε τ r c a F ∧
      ∀ K : Set Mode, (∀ k, -k ∈ K ↔ k ∈ K) → K ⊆ lineModes F →
        (RapidOn K a ↔ PlacedApprox e α s ε τ r c a K)

/-- Periodic insertion preserving symmetry, all selected lattice lines and localization. -/
theorem even_placed : PlacedStatement true := by
  sorry

/-- Periodic insertion on an arbitrary smooth background at a chosen center. -/
theorem placed : PlacedStatement false := by
  sorry

/-- Periodic approximation preserving symmetry and prescribed spectral data. -/
theorem even_placed_density : PlacedDensityStatement true := by
  sorry

/-- Real periodic approximation with exact prescribed modes and localized breakdown. -/
theorem density_all : PlacedDensityStatement false := by
  sorry

/-- The lifetime is exactly the prescribed positive real number. The
additional cutoff in `Located` records localization of this same blowup. -/
def PrescribedStatement (e : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ c : Point,
    ∀ s β : ℝ, s < 1 + α → 0 < β → β < α → ∀ ε r P : ℝ, 0 < ε → 0 < r → 0 < P →
    ∀ F : Finset Mode, ∃ b : Field, b ≠ 0 ∧ SmoothPeriodic b ∧
      (e = true → ∀ z, b (c-z) = b (c+z)) ∧
      (∀ x ∈ tsupport b, InBall c r x) ∧ LineGap F b ∧
      SmallBoth s β ε b ∧ Gsqg.lifetime α b = ENNReal.ofReal P ∧
      Located α (P+1) c r b

/-- Prescribed time with central symmetry and vanishing coefficients on lattice lines. -/
theorem prescribed_placed_even : PrescribedStatement true := by
  sorry

/-- Prescribed time with local support and vanishing coefficients on lattice lines. -/
theorem prescribed_placed : PrescribedStatement false := by
  sorry

end Gsqg.Plane.Torus
