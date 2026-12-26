module

public import Gsqg.Plane.Local.Basic
public import Gsqg.MovingFrame
public import Gsqg.Plane.Successive

/-!
# Physical data and the even core on the plane

The auxiliary product stores the ordinary strips in units of σ.
Index zero in that product has no physical role. Index zero in the
observation denotes the fixed first wave.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff Topology

namespace Gsqg.Plane.Core

open StripSpace.Parameters MovingFrame

/-- Hypotheses used in removing the auxiliary period cell. -/
structure Box (a : StripSpace.Parameters) : Prop where
  data : StripData.Conclusions a.enlarge
  radius : ∀ n, StripMap.radius a n ≤ Real.pi / 2
  αpos : 0 < a.α
  αlt : a.α < 1
  large : 1 < a.L 0
  step : ∀ n, a.L (n+1) = a.L n ^ (5/4 : ℝ)
  sum_le : ∀ x : a.enlarge.space, (∑' n, a.amplitude x.val (n+1)) ≤ 1
  cpos : 0 < a.c

/-- A compact, even first wave. The radius here uses the product norm. -/
structure Seed (R : ℝ) (q : Field) : Prop where
  large : 2 < R
  smooth : ContDiff ℝ ∞ q
  even : ∀ z, q (-z) = q z
  range : ∀ z, q z ∈ Icc (0 : ℝ) 1
  support : ∀ z : Point, R ≤ ‖z‖ → q z = 0
  plateau : ∀ᶠ z in 𝓝 (0 : Point), q z = 1

variable (a : StripSpace.Parameters)

def packet (x : a.enlarge.space) (n : ℕ) (z : Point) : ℝ :=
  cell.indicator (profile x.val (n+1)) z

def rest (x : a.enlarge.space) (j : ℕ) (z : Point) : ℝ :=
  cell.indicator (a.enlarge.series (Ioi j) x) z

def block (x : a.enlarge.space) (j : ℕ) (z : Point) : ℝ :=
  ∑ n ∈ Finset.range j, a.amplitude x.val (n+1) * packet a x n z

/-- The physical trial, including the fixed first wave. -/
def trial (q : Field) (σ : ℝ) (x : a.enlarge.space) (z : Point) : ℝ :=
  q z + σ ^ a.α * rest a x 0 (σ⁻¹ • z)

def partialSum (q : Field) (σ : ℝ) (x : a.enlarge.space) (j : ℕ) (z : Point) : ℝ :=
  q z + σ ^ a.α * block a x j (σ⁻¹ • z)

/-- A velocity or a flow map in units of σ, with the original time. -/
def zoom (σ : ℝ) (v : Velocity) : Velocity := fun t z => σ⁻¹ • v t (σ • z)

def scaledSeed (α σ : ℝ) (q : Field) (z : Point) : ℝ := σ ^ (-α) * q (σ • z)

def prefixField (q : Field) (σ : ℝ) (x : a.enlarge.space) (j : ℕ) (z : Point) : ℝ :=
  scaledSeed a.α σ q z + block a x j z

/-- The observation is taken on the actual finite sum. On a recovered
plateau the omitted central part of the centered scalar vanishes. -/
def observe (α : ℝ) (q : Field) (Ψ V : Velocity) (t : ℝ) : Mat :=
  fderiv ℝ (Local.K α (q ∘ Ψ t) + V t) 0

/-- A complete flow on the time slab with its two-sided inverse. -/
structure Flow (T : ℝ) (v Φ Ψ : Velocity) : Prop where
  positive : 0 < T
  smooth : ContDiffOn ℝ ∞ v.uncurry (Local.Slab T)
  forward : ContDiffOn ℝ ∞ Φ.uncurry (Local.Slab T)
  backward : ContDiffOn ℝ ∞ Ψ.uncurry (Local.Slab T)
  odd : ∀ t ∈ Icc 0 T, ∀ z, v t (-z) = -(v t z)
  forward_odd : ∀ t ∈ Icc 0 T, ∀ z, Φ t (-z) = -(Φ t z)
  initial : Φ 0 = id
  left : ∀ t ∈ Icc 0 T, Function.LeftInverse (Ψ t) (Φ t)
  right : ∀ t ∈ Icc 0 T, Function.RightInverse (Ψ t) (Φ t)
  preserving : ∀ t ∈ Icc 0 T, MeasurePreserving (Φ t)
  trajectory : ∀ z, Transport.Trajectory T v (fun t => Φ t z)

/-- External field bounds in product coordinates. The analytic constant
may absorb the fixed equivalence of the two norms on the plane. -/
structure Background (C η T : ℝ) (V : Velocity) : Prop where
  smooth : ContDiffOn ℝ ∞ V.uncurry (Local.Slab T)
  odd : ∀ t ∈ Icc 0 T, ∀ z, V t (-z) = -(V t z)
  free : ∀ t ∈ Icc 0 T, ∀ z, traceless (fderiv ℝ (V t) z)
  small : ∀ t ∈ Icc 0 T, ∀ z, ‖V t z‖ ≤ η * ‖z‖
  rate : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
    ‖fderiv ℝ (V t) 0 - fderiv ℝ (V s) 0‖ ≤ η * |t-s|
  analytic : ∀ t ∈ Icc 0 T, ∀ n : ℕ, 0 < n → ∀ z : Point, ‖z‖ ≤ 2 →
    ‖iteratedFDeriv ℝ n (V t) z‖ ≤ C^(n+1) * n.factorial * η

variable {X : Type} [TopologicalSpace X]

def Joint (T : ℝ) (v : X → Velocity) : Prop :=
  Continuous fun p : X × Icc (0 : ℝ) T × Point => v p.1 p.2.1.val p.2.2

/-- A family of genuine planar flows and external fields. -/
structure Family (α C η T : ℝ) (f : X → Field) where
  v : X → Velocity
  V : X → Velocity
  Φ : X → Velocity
  Ψ : X → Velocity
  flow : ∀ x, Flow T (v x) (Φ x) (Ψ x)
  background : ∀ x, Background C η T (V x)
  law : ∀ x, ∀ t ∈ Icc 0 T, v x t = Local.K α (f x ∘ Ψ x t) + V x t
  continuous_V : Joint T V
  continuous_Φ : Joint T Φ
  continuous_Ψ : Joint T Ψ
  continuous_DV : Continuous fun p : X × Icc (0 : ℝ) T =>
    fderiv ℝ (V p.1 p.2.val) 0

/-- The even version of the core theorem, as used for insertion. -/
structure EvenCore (α C : ℝ) where
  T : ℝ
  R : ℝ
  η : ℝ
  positive : 0 < T
  large : 2 < R
  small : η ∈ Ioc (0 : ℝ) 1
  X : Type
  [topology : TopologicalSpace X]
  [compact : CompactSpace X]
  [metrizable : TopologicalSpace.MetrizableSpace X]
  [nonempty : Nonempty X]
  f : X → Data
  continuous : Continuous f
  peak : ∀ x, Peak (f x)
  support : ∀ x z, 3 * R ≤ ‖z‖ → f x z = 0
  center : ∀ x, f x 0 ∈ Icc (1 : ℝ) 2
  impossible : ¬ Nonempty (Family α C η T (fun x => Local.pull (f x)))

attribute [instance] EvenCore.topology EvenCore.compact EvenCore.metrizable EvenCore.nonempty

def EvenStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ C : ℝ, 1 ≤ C → Nonempty (EvenCore α C)

end Gsqg.Plane.Core
