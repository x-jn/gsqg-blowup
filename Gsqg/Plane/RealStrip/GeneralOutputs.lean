module

public import Gsqg.Plane.RealStrip.GeneralOutputs.Topology
public import Gsqg.Plane.RealStrip.EarlySpectral
public import Gsqg.Plane.RealStrip.StripVelocityEarly

@[expose] public section

/-!
# Continuity of the two real outputs and the physical scalar

The original S5 structure records the uniform path and test-function
topologies. The full joint scalar continuity is retained separately
for the velocity estimates at moving points.
-/

noncomputable section
open Set Filter Topology
namespace Gsqg.Plane.RealStrip.GeneralOutputs

open MovingFrame (Mat Frame)
open EarlyKernel (Domain)
open EarlyHigher (Time)
open Gsqg.GeneralOutputs (S5)
open Gsqg.EarlyLate (joined)
open Gsqg.Plane.RealStrip.EarlyLate (Graphs)
open Gsqg.EarlySpectral (Represents Primed Fourier)
open ClockContinuity (vel)
open Gsqg.ComparisonResidual (slab)
open Gsqg.Plane.RealStrip.ComparisonResidual (Profile)
open Gsqg.StripVelocityEarly (matrix)
open Gsqg.EarlyData (initial)

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {R a T : ℝ} {A : X → ℝ → Mat}
    {M H α D CV d γ c₁ L f Q Q₀ B C₀ l c ε : ℝ}
    {P : Weighted.Front} {m : ℕ} {C : ℕ → ℝ}
    {F : ∀ x, Frame T (A x)} {τ : X → ℝ} {b₀ : X → ℝ → ℝ}
    {q : X × Time T → Class α D CV d R}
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
      (initial R ε a w x))
    (hu : ∀ x, ContinuousOn (joined P F f Z w x).uncurry (slab (Icc 0 T)))
    (hp : ∀ x, Profile (Icc 0 T) Q (joined P F f Z w x)) :
    S5 R a T (initial R ε a w) (fun x => matrix α d (joined P F f Z w x)) ∧
    Continuous (fun p : X × Time T × Point => joined P F f Z w p.1 p.2.1 p.2.2) := by
  have ho := EarlySpectral.outputs g hs hd hcoeff hclock hc hv hu hε ha
  refine ⟨?_,ho.joint⟩
  exact ⟨fun x => (h₃ x).smooth,fun x => (h₃ x).common_support,
    fun x => (StripVelocityEarly.continuous_trace hd.upper hd.cutoff (hu x) (hp x)).1,
    ho.value,ho.jets,ho.matrix⟩

end Gsqg.Plane.RealStrip.GeneralOutputs
