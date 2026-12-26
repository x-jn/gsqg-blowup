module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Gsqg.Spec

/-!
# Statements about the plane and periodic insertions

The data, solutions and regularity classes are specified here before the
construction. The torus convention is imported from Gsqg.Spec. The
independent Challenge checks the same claims against Mathlib alone.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal

-- Keep the proof carried by polymorphic numerals independent of the
-- order in which the torus and plane declarations were compiled.
local instance Gsqg.Plane.twoAtLeastTwo : Nat.AtLeastTwo 2 := inferInstance

/-! ## Continuous frequencies and the planar transport equation -/

open Filter
open scoped FourierTransform RealInnerProductSpace Topology

namespace Gsqg.Plane

abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev Data := SchwartzMap E ℝ
abbrev Spectrum := Lp ℂ 2 (volume : Measure E)
abbrev ScalarPath := ℝ → Data
abbrev VectorPath := ℝ → E → E

/-- Mathlib uses cycles per unit length. The external argument ξ of
`fourier` is the angular wave vector, so the phase is exp(-i x·ξ). -/
def complexify (f : Data) : SchwartzMap E ℂ := f.postcompCLM Complex.ofRealCLM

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

def Central (f : Data) : Prop := ∀ x, f (-x) = f x

def Parity (symmetric : Bool) (f : Data) : Prop := symmetric = true → Central f

/-- Completion of the indicated real test space in the inhomogeneous H^s norm,
realized in complex L² by the weighted Fourier transform. -/
def Hs (symmetric : Bool) (s : ℝ) : Set Spectrum :=
  closure {F | ∃ f : Data, Parity symmetric f ∧ Represents s f F}

def Compact (f : Data) : Prop := HasCompactSupport (f : E → ℝ)

def monomial (k : ℕ × ℕ) (x : E) : ℝ := x 0 ^ k.1 * x 1 ^ k.2

def Moments (m : ℕ) (f : Data) : Prop :=
  ∀ k : ℕ × ℕ, k.1 + k.2 ≤ m →
    Integrable (fun x => monomial k x * f x) ∧ (∫ x, monomial k x * f x) = 0

def Gap (K : ℝ) (f : Data) : Prop := ∀ ξ : E, ‖ξ‖ ≤ K → fourier f ξ = 0

def rot (x : E) : E := !₂[-x 1, x 0]

def rieszConstant (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (α - 2) * Real.Gamma (α / 2) / (Real.pi * Real.Gamma (1 - α / 2))

/-- The locally integrable kernel J∇(cα |x|^(-α)), with an irrelevant
assigned value at the origin. -/
def kernel (α : ℝ) (x : E) : E :=
  (-α * rieszConstant α * ‖x‖ ^ (-2 - α)) • rot x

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

def lifetime (α : ℝ) (f : Data) : ℝ≥0∞ :=
  ⨆ S : ℝ, ⨆ (_ : ExistsThrough α f S), ENNReal.ofReal S

structure Maximal (α : ℝ) (f : Data) (θ : ScalarPath) (u : VectorPath) : Prop where
  positive : 0 < lifetime α f
  solves : ∀ S : ℝ, 0 < S → ENNReal.ofReal S < lifetime α f → Solves α f S θ u
  extendible : ∀ S : ℝ, ExistsThrough α f S → ENNReal.ofReal S < lifetime α f
  unique : ∀ S ψ v, Solves α f S ψ v → EqOn ψ θ (Icc 0 S) ∧ EqOn v u (Icc 0 S)

def Short (α τ : ℝ) (g : Data) : Prop :=
  lifetime α g < ENNReal.ofReal τ ∧ ∃ θ u, Maximal α g θ u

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

end Gsqg.Replica

open scoped Real
namespace Gsqg.Plane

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

namespace Tests

variable {ι : Type}

/-- The integrals against all prescribed tests exist absolutely and vanish. -/
def Vanishes (φ : ι → E → ℝ) (f : Data) : Prop :=
  ∀ i, Integrable (fun x => φ i x * f x) ∧ (∫ x, φ i x * f x) = 0

end Tests

namespace Local

open Metric

/-- Pointwise supremum of the differential norm on any spatial set. -/
def gradOn (A : Set E) (f : Data) : ℝ≥0∞ :=
  ⨆ x ∈ A, ENNReal.ofReal ‖fderiv ℝ f x‖

/-- Concentration includes the Lebesgue essential suprema. The bound
off the prescribed set is pointwise. -/
def Concentrated (α T B : ℝ) (θ : ScalarPath) (A : Set E) : Prop :=
  (∀ t ∈ Ico 0 T, ∀ x ∉ A, ‖fderiv ℝ (θ t) x‖ ≤ B) ∧
  Tendsto (fun t => gradOn A (θ t)) (𝓝[<] T) (𝓝 ⊤) ∧
  (∫⁻ t in Ico 0 T, eLpNorm (fun x => ‖fderiv ℝ (θ t) x‖) ⊤ (volume.restrict A)) = ⊤ ∧
  ∀ q : ℝ, α ≤ q →
    (∫⁻ t in Ico 0 T, eLpNorm (fun x => ‖fderiv ℝ (θ t) x‖) ⊤ (volume.restrict A) ^ q) = ⊤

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

end Local

namespace Torus

open Local

/-- Hölder seminorm bound on the universal cover in Euclidean distance. -/
def Oscillation (β ε : ℝ) (b : Field) : Prop :=
  ∀ x y, ‖b y - b x‖ ≤ ε * ‖L (y-x)‖ ^ β

/-- One strict budget for the Sobolev norm, the uniform norm and the Hölder seminorm. -/
def SmallBoth (s β ε : ℝ) (b : Field) : Prop :=
  ∃ d : ℝ, 0 < d ∧ 3*d < ε ∧ (∀ x, ‖b x‖ < d) ∧ Oscillation β d b ∧
    Summable (Replica.energy s b) ∧ (2 * π)^2 * (∑' k, Replica.energy s b k) < d^2

/-- Angular character in the Fourier series, with the positive sign for inversion. -/
def torusPhase (k : Mode) (x : Point) : ℂ :=
  Complex.exp (↑((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2) * Complex.I)

end Torus
end Gsqg.Plane
