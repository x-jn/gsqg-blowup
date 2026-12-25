module

public import Gsqg.EarlySpectral
public import Gsqg.StripVelocityEarly
public import Mathlib.Analysis.Distribution.TestFunction

@[expose] public section

/-!
# Topology of the two ordinary-strip outputs (S5)

Use the common physical support of the mollified data at a fixed scale.
The estimates first give continuity into each uniform jet space on the
plane. The resulting map into the space of smooth functions supported
in one compact set is then composed with the inclusion into the usual
LF space of test functions. The matrix component is bundled in the
space of continuous paths with its uniform topology.
-/

noncomputable section
open Set Filter Topology Metric TopologicalSpace
open scoped ContDiff Distributions

namespace Gsqg.GeneralOutputs

open MovingFrame (Mat Frame)
open EarlyKernel (Domain)
open EarlyHigher (Time)

variable {X : Type*} [TopologicalSpace X] {R a T : ℝ}
    {q₀ : X → Field} {A : X → ℝ → Mat}

def compact (R a : ℝ) : Compacts Point :=
  ⟨closedBall 0 (max (R*a) (5/4*a)),isCompact_closedBall _ _⟩

structure S5 (R a T : ℝ) (q₀ : X → Field) (A : X → ℝ → Mat) : Prop where
  smooth : ∀ x, ContDiff ℝ ∞ (q₀ x)
  support : ∀ x, tsupport (q₀ x) ⊆ compact R a
  time : ∀ x, ContinuousOn (A x) (Icc 0 T)
  value : ∀ z, Continuous fun x => q₀ x z
  jets : ∀ k, Continuous fun x => UniformFun.ofFun (iteratedFDeriv ℝ k (q₀ x))
  matrix : Continuous fun x => UniformFun.ofFun (fun t : Time T => A x t)

namespace S5

variable (h : S5 R a T q₀ A)

def supported (x : X) : 𝓓_{compact R a}(Point,ℝ) :=
  ContDiffMapSupportedIn.of_support_subset (h.smooth x)
    (subset_closure.trans (h.support x))

def test (x : X) : 𝓓((⊤ : Opens Point),ℝ) :=
  TestFunction.ofSupportedIn (subset_univ _) (h.supported x)

def trace (x : X) : C(Time T,Mat) :=
  ⟨_,continuousOn_iff_continuous_domRestrict.mp (h.time x)⟩

theorem supported_apply (x : X) (z : Point) : h.supported x z = q₀ x z := rfl
theorem test_apply (x : X) (z : Point) : h.test x z = q₀ x z := rfl
theorem trace_apply (x : X) (t : Time T) : h.trace x t = A x t := rfl

theorem fixed : Continuous h.supported := by
  rw [ContDiffMapSupportedIn.continuous_iff_comp]
  intro i
  apply BoundedContinuousFunction.isInducing_coeFn.continuous_iff.mpr
  simp only [Function.comp_def,ContDiffMapSupportedIn.structureMapCLM_top_apply]
  exact h.jets i

theorem continuous_trace : Continuous h.trace :=
  (ContinuousMap.continuous_iff_continuous_uniformFun _).mpr h.matrix

/-- The actual product topology in Proposition 5.1, including the LF
topology of smooth compactly supported test functions. -/
theorem continuous : Continuous fun x => (h.test x,h.trace x) :=
  ((TestFunction.continuous_ofSupportedIn (Ω := (⊤ : Opens Point)) (subset_univ _)).comp
    h.fixed).prodMk h.continuous_trace

def pair : C(X, 𝓓((⊤ : Opens Point),ℝ) × C(Time T,Mat)) := ⟨_,h.continuous⟩

theorem pair_fst (x : X) (z : Point) : (h.pair x).1 z = q₀ x z := rfl
theorem pair_snd (x : X) (t : Time T) : (h.pair x).2 t = A x t := rfl

end S5

section Dependence

open EarlyLate (Graphs joined)
open EarlySpectral (Represents Primed Fourier)
open ClockContinuity (vel)
open ComparisonResidual (slab Profile)
open StripVelocityEarly (matrix)

variable [FirstCountableTopology X]
    {M H α D CV d γ c₁ L f Q Q₀ B C₀ l c ε : ℝ}
    {P : Weighted.Front} {m : ℕ} {C : ℕ → ℝ}
    {F : ∀ x, Frame T (A x)} {τ : X → ℝ} {b₀ : X → ℝ → ℝ}
    {q : X × Time T → StripProjection.Class α D CV d R}
    {θ : X × Time T → ExteriorGaussian.Source}
    {ht : ∀ x, τ x ∈ Icc 0 T} {w : ∀ x, Domain (τ x) → ℝ}
    {Z : X → LevelGraph.Point → ℝ} {V : X → Velocity}
    {U : X → Fourier Q₀ P.ε}

set_option maxHeartbeats 700000 in
/-- The same selected late graphs control the initial data and the matrix.
The hypotheses on U are only for the constant extension in the rescaled
time variable, so they include no output continuity assumption. -/
theorem of_spectral (g : Graphs P F M H f Q q θ Z w V)
    (hs : EarlyData.Solved m l c B C₀ M H f GevreyBump.ρ F q θ ht w)
    (hd : EarlyData.Data M γ c₁ L q θ)
    (hcoeff : ClockContinuity.Coefficients α H f Q₀ F b₀ τ)
    (hclock : ∀ x, TimeChange.Change (τ x) T (vel α H F x))
    (hc : Represents T Q₀ P.ε τ (vel α H F) Z U)
    (hv : ∀ (u : ℕ → X) x, Tendsto u atTop (𝓝 x) → Primed U x u)
    (hε : 0 < ε) (ha : 0 < a)
    (h₃ : ∀ x, StripMollify.S3 R a M m C (joined P F f Z w x 0)
      (EarlyData.initial R ε a w x))
    (hu : ∀ x, ContinuousOn (joined P F f Z w x).uncurry (slab (Icc 0 T)))
    (hp : ∀ x, Profile (Icc 0 T) Q (joined P F f Z w x)) :
    S5 R a T (EarlyData.initial R ε a w)
      (fun x => matrix α d (joined P F f Z w x)) := by
  have ho := EarlySpectral.outputs g hs hd hcoeff hclock hc hv hε ha
  exact ⟨fun x => (h₃ x).smooth,fun x => (h₃ x).common_support,
    fun x => (StripVelocityEarly.continuous_trace hd.upper hd.cutoff (hu x) (hp x)).1,
    ho.1,ho.2.1,ho.2.2⟩

end Dependence


end Gsqg.GeneralOutputs
