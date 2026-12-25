module

public import Gsqg.ComparisonGeneral
public import Gsqg.ExteriorGaussian

@[expose] public section

/-!
# Early and joined scalar data for arbitrary ordinary strips

Proposition 5.1, (S1)–(S3). The scale, previous height, final time,
initial width and depth exponent are independent of any outer ladder.
The projected and rough input fields are tested only on the indicated
part of the transition bands. All other points use the plateau or
the support identity for the transported scalar.
-/

noncomputable section
namespace Gsqg.GeneralEarly

open Set Filter MeasureTheory Real
open MovingFrame (Mat Frame)
open TimeChange (freq speed longitudinal transverse)
open LevelVelocity (slice)
open EarlyKernel (Domain)
open EarlyTrace (onTime)
open ComparisonGeneral (Constants Join Graph scalar restrict)
open ComparisonResidual (joined Profile slab)
open StripTimes (q epsilon)
open ExteriorGaussian (Source)
open Partials (mixed)
open scoped Topology ContDiff

set_option maxRecDepth 8192

variable {T : ℝ} {M : ℝ → Mat}

def length (α CM l : ℝ) := exp (α/100 * √l) / (100 * q l ^ CM)

def kernel (α CM l : ℝ) := VelocityPhysical.cutoff α GevreyBump.ρ (length α CM l)

def weight (F : Frame T M) (α l Hp : ℝ) := speed α (q l * Hp) T F.g

def self (F : Frame T M) (α CM l Hp : ℝ) (W : Path) : Velocity :=
  fun t z => weight F α l Hp t • Kernel.convolve (kernel α CM l) (W t) z

def assigned (F : Frame T M) (α CM l Hp : ℝ) (V : Icc 0 T → Point → Point)
    (θ : Icc 0 T → Source) (W : Path) (t : Icc 0 T) (z : Point) :=
  V t z + Kernel.convolve (HeatAnalytic.plane α) (θ t) z + self F α CM l Hp W t z

def initial (α CM l w₀ τ : ℝ) (w : Domain τ → ℝ) : Field :=
  StripMollify.initial (Widths.Rb α l) (exp (-4*q l^CM)) w₀ (EarlyTransport.read w 0)

structure Approximation (α CM l : ℝ) (V : Icc 0 T → Point → Point) (θ : Icc 0 T → Source)
    (V₀ V₁ : Velocity) : Prop where
  analytic : ∀ t : Icc 0 T, ∀ z : Point,
    |z.1| ≤ Widths.Rb α l/2 → |z.2| ∈ Icc (3/4:ℝ) (5/4) →
    ‖V t z - V₀ t z‖ ≤ exp (-3 * q l ^ CM)
  rough : ∀ t : Icc 0 T, ∀ z : Point,
    |z.1| ≤ Widths.Rb α l/2 → |z.2| ∈ Icc (3/4:ℝ) (5/4) →
    V₁ t z = Kernel.convolve (HeatAnalytic.plane α) (θ t) z

/-- Physical joins and the two selected graphs. Here τ is the physical
joining time, not the fraction used to specify the (H2) window. -/
structure Data (P : Weighted.Front) (k : Constants) (m : ℕ) (F : Frame T M)
    (α C CM l Hp τ S f : ℝ) (b₀ : ℝ → ℝ)
    (V : Icc 0 T → Point → Point) (θ : Icc 0 T → Source)
    (Z Y : LevelGraph.Point → ℝ) (V₀ V₁ : Velocity) : Prop where
  matrix : ContinuousOn M (Icc 0 T)
  join : Join F Hp α C l S f τ b₀ k.K
  frequency : k.lo ≤ f
  approximation : Approximation α CM l V θ V₀ V₁
  analytic : EarlyGraph.BandField m (EarlyGraph.coarse α l k.coarse k.loss) (restrict τ V₀)
  rough : EarlyGraph.BandField m (EarlyGraph.rough α l k.rough k.c₁) (restrict τ V₁)
  slow : EarlyGraph.Slow m P l k.Hs (Icc 0 τ) Y
    (freq f T F.g) (weight F α l Hp) (longitudinal F) (transverse F)
    (kernel α CM l) (restrict τ V₀)
  graph : Graph P F τ α (length α CM l) f (weight F α l Hp) Z (V₀+V₁)
  windows : ∃ Z₁, ComparisonLate.Windows l f S τ T k.A P.ε (weight F α l Hp) Z Z₁
  terminal : let error := LevelComparison.rescale Z τ 1 - LevelComparison.rescale Y τ 1
    ContDiffOn ℝ m error (LevelComparison.domain P.ε) ∧
    ∀ i j : ℕ, i+j ≤ m → ∀ z ∈ interior (LevelComparison.domain P.ε),
      |mixed i j error z| ≤ q l ^ k.D * LevelComparison.errorWeight k.c k.C₆ l

/-- The complete closed-slab scalar and the original fields in (S1).
The exact equation for the approximating fields is retained separately. -/
structure Result (F : Frame T M) (α CM l Hp γ w₀ : ℝ) (V : Icc 0 T → Point → Point)
    (θ : Icc 0 T → Source) (V₀ V₁ : Velocity) (W : Path) (q₀ : Field)
    (m : ℕ) (B : ℕ → ℝ) : Prop where
  solved : ComparisonResidual.Solves (Icc 0 T) F (kernel α CM l) (weight F α l Hp) (V₀+V₁) W
  profile : Profile (Icc 0 T) (q l) W
  residual : ∀ t : Icc 0 T, ∀ z : Point, |z.1| ≤ Widths.Rb α l/2 →
    |fderivWithin ℝ W.uncurry (slab (Icc 0 T)) (t.val,z)
      (1,F.drift t z + assigned F α CM l Hp V θ W t z)| ≤ exp (-2*q l^CM)
  integral : (∫ t in (0:ℝ)..T, ComparisonAssembly.supRate (Widths.Rb α l)
    (self F α CM l Hp W) t) ≤ γ/8
  initial : StripMollify.S3 (Widths.Rb α l) w₀ (q l^CM) m B (W 0) q₀

theorem Result.smooth {F : Frame T M} {α CM l Hp γ w₀ : ℝ}
    {V : Icc 0 T → Point → Point} {θ : Icc 0 T → Source} {V₀ V₁ : Velocity}
    {W : Path} {q₀ : Field} {m : ℕ} {B : ℕ → ℝ}
    (h : Result F α CM l Hp γ w₀ V θ V₀ V₁ W q₀ m B) :
    ContDiffOn ℝ 1 W.uncurry (slab (Icc 0 T)) := h.solved.smooth

structure Output (P : Weighted.Front) (he : P.ε ≤ 1/10) (k : Constants) (m : ℕ)
    (F : Frame T M) (α CM l Hp γ w₀ τ f : ℝ) (V : Icc 0 T → Point → Point)
    (θ : Icc 0 T → Source) (Z Y : LevelGraph.Point → ℝ) (V₀ V₁ : Velocity)
    (w : Domain τ → ℝ) : Prop where
  early : EarlyFinal.Solution m l k.c (kernel α CM l)
    (weight F α l Hp) (longitudinal F) (transverse F) EarlyGraph.cutoff
    (restrict τ V₀) (restrict τ V₁) (onTime (scalar P F f Y)) (slice (scalar P F f Z) τ) w
  even : ∀ t : Icc 0 τ, ∀ z, w (t,-z) = w (t,z)
  exterior : EarlyTensor.BddJet m (epsilon l)
    (EarlyFinal.cut EarlyGraph.cutoff (restrict τ V₀) +
      EarlyFinal.cut EarlyGraph.cutoff (restrict τ V₁))
  bound : ∀ (t : Icc 0 τ) y,
    |w (t,y) - LevelComparison.scalar (Weighted.p P) 0 y| ≤
      EarlyNumerics.target l k.c + epsilon l ^ 2
  comparison : Result F α CM l Hp γ w₀ V θ V₀ V₁ (joined w (scalar P F f Z))
    (initial α CM l w₀ τ w) m (EarlyFinal.referenceBound P he)

end Gsqg.GeneralEarly
