module

public import Gsqg.Plane.RealStrip.GeneralMatrixClock
public import Gsqg.Plane.RealStrip.GeneralOutputsAssembly
public import Gsqg.ComparisonTerminalAssembly

@[expose] public section

/-!
# A common selection for the five ordinary-strip conclusions

Use the trace family on the full input space. The scalar that gives
the uniform early and late matrix estimates is the same one appearing
in the test-function and continuous-path limits.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralMatrixProfiles

open Set Filter
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields V₀ V₁)
open Gsqg.Plane.RealStrip.GeneralProfiles (Traces)
open Gsqg.GeneralProfiles (constants)
open Gsqg.Plane.RealStrip.GeneralOutputsAssembly (field Local)
open Gsqg.GeneralOutputs (S5)
open Gsqg.Plane.RealStrip.GeneralMatrixClock (exteriorCost)
open Gsqg.ComparisonProfiles (Rates)
open EarlyKernel (Domain)
open Gsqg.EarlyLate (joined)
open Gsqg.EarlySpectral (Fourier)
open Gsqg.StripVelocityEarly (matrix)
open FirstScale (duration)
open TimeChange (freq)
open Gsqg.StripMatrixLate (Right)

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

variable {s : Params} {lo hi f cA CA : ℝ}
  {b : Clock s lo hi f} {P : Weighted.Front} {he : P.ε ≤ 1/10}
  {r : Rates s.c₁ s.C lo hi} {d : Fields s} {m : ℕ} {Cn : ℕ → ℝ}
  {Z Y : Datum s → LevelGraph.Point → ℝ}
  {w : ∀ x, Domain (b.joining x) → ℝ}
  {U : Datum s → Fourier s.Q P.ε}

/-- The scale test for the matrix estimates is independent of the
order used in the regularization. -/
def At (P : Weighted.Front) (r : Rates s.c₁ s.C lo hi) (b : Clock s lo hi f)
    (cA CA : ℝ) (Cn : ℕ → ℝ) : Prop :=
  GeneralMatrix.Ready P b.valid.alpha b.valid.upper lo hi cA CA s.c s.C
    s.c₀ r.perturbation s.CM s.l Cn ∧
  exteriorCost s.α s.CM s.c₁ s.l ≤ StripTimes.epsilon s.l

def Output (P : Weighted.Front) (he : P.ε ≤ 1/10) (r : Rates s.c₁ s.C lo hi) (m : ℕ)
    (b : Clock s lo hi f) (Z Y : Datum s → LevelGraph.Point → ℝ)
    (w : ∀ x, Domain (b.joining x) → ℝ) : Prop :=
  ∀ x : Datum s, GeneralEarly.Output P he (constants s r m) m x.frame
    s.α s.CM s.l s.Hp s.γ s.w (b.joining x) f (field x) x.θ (Z x) (Y x)
    (V₀ x) (V₁ x) (w x)

def Response (P : Weighted.Front) (b : Clock s lo hi f)
    (Z : Datum s → LevelGraph.Point → ℝ)
    (w : ∀ x, Domain (b.joining x) → ℝ) (cA CA : ℝ) (Cn : ℕ → ℝ) : Prop :=
  ∀ x : Datum s,
    GeneralMatrix.Result P s.α s.d s.l s.T (duration s.c₀ f s.L) f cA CA Cn
      (rate x) (joined P (fun x : Datum s => x.frame) f Z w x)

def ContinuousOutputs (P : Weighted.Front) (b : Clock s lo hi f)
    (Z : Datum s → LevelGraph.Point → ℝ)
    (w : ∀ x, Domain (b.joining x) → ℝ) : Prop :=
  S5 s.R s.w s.T (fun x => Gsqg.GeneralEarly.initial s.α s.CM s.l s.w (b.joining x) (w x))
    (fun x => matrix s.α s.d (joined P (fun x : Datum s => x.frame) f Z w x)) ∧
  Continuous (fun p : Datum s × s.I × Point =>
    joined P (fun x : Datum s => x.frame) f Z w p.1 p.2.1 p.2.2)

variable {u R G : ℝ}

theorem response (h : Traces P r m d b Z Y) (ht : At P r b cA CA Cn)
    {z} (g : WaveCone.Frozen P b.valid.alpha b.valid.upper f u R G z)
    (hr : ∀ x : Datum s, Right P (WaveAssembly.seed g 0) s.l f
      (duration s.c₀ f s.L) (b.joining x) s.T (rate x) (freq f s.T x.frame.g) (Z x))
    (ho : Output P he r m b Z Y w) :
    Response P b Z w cA CA Cn :=
  fun x => GeneralMatrixClock.response (P := P) (he := he) (cA := cA) (CA := CA)
    (Cn := Cn) (k := constants s r m) (m := m) (V := field x) (θ := x.θ)
    (Z := Z x) (Y := Y x) (w := w x) (u := u) (K := R) (G := G) (z := z)
    b x d ht.1 ht.2 (h.data x) (ho x) g (hr x)

/-- The single selected w supplies the scalar, the initial datum and
the matrix, with continuity of both requested output components. -/
theorem select (h : Traces P r m d b Z Y)
    (hl : Local P he (constants s r m) s.α s.γ s.CM m s.l)
    (hc : GeneralWaves.Spectral b Z U) (ht : At P r b cA CA Cn)
    {z} (g : WaveCone.Frozen P b.valid.alpha b.valid.upper f u R G z)
    (hr : ∀ x : Datum s, Right P (WaveAssembly.seed g 0) s.l f
      (duration s.c₀ f s.L) (b.joining x) s.T (rate x) (freq f s.T x.frame.g) (Z x)) :
    ∃ w : ∀ x, Domain (b.joining x) → ℝ,
      Output P he r m b Z Y w ∧ ContinuousOutputs P b Z w ∧ Response P b Z w cA CA Cn := by
  obtain ⟨w,ho,hs⟩ := GeneralOutputsAssembly.select h hl hc
  exact ⟨w,ho,hs,response (w := w) (he := he) h ht g hr ho⟩


open ComparisonTerminalAssembly (rates)

def branchRates (b : Clock s lo hi f) : Rates s.c₁ s.C lo hi :=
  rates b.valid.hc₁ b.valid.hc₀ b.valid.hC b.positive
    (b.frequency.1.trans b.frequency.2)

/-- One scale threshold for a fixed order, simultaneously for every
parent height, terminal time, initial width and prescribed frequency.
The early exponential rate is that of the terminal comparison. -/
theorem uniform {α : ℝ} (hα : 0 < α) (h1 : α < 1) :
    ∃ εmax : ℝ, 0 < εmax ∧ ∀ P : Weighted.Front, ∀ he : P.ε ≤ 1/10, P.ε ≤ εmax →
    ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
    0 < GeneralMatrix.shear P α ∧
    deriv (TruncatedDrift.U α P.ε (Weighted.p P)) 0 = GeneralMatrix.shear P α ∧
    ∃ cA CA : ℝ, 0 < cA ∧ cA ≤ CA ∧
    ∀ c C c₀ c₁ CM : ℝ, 0 < c → 1 ≤ C → 0 < c₀ → 0 < c₁ → 1 ≤ CM →
    ∃ Cn : ℕ → ℝ, (∀ n, 0 < Cn n) ∧
    ∀ τ CV γ : ℝ, 0 < τ → 1 ≤ CV → 0 < γ →
    ∀ n : ℕ, ∀ᶠ l in atTop, ∀ {s : Params}, GeneralInputs.Valid s →
      s.α = α → s.c = c → s.C = C → s.c₀ = c₀ → s.c₁ = c₁ → s.CM = CM →
      s.τ = τ → s.CV = CV → s.γ = γ → s.l = l →
      ∀ f ∈ Icc lo hi, ∃ b : Clock s lo hi f, Fields s ∧
      At P (branchRates b) b cA CA Cn ∧
      Local P he (constants s (branchRates b) (n+2)) s.α s.γ s.CM (n+2) s.l := by
  obtain ⟨εmax,hεmax,h⟩ := GeneralMatrixClock.uniform hα h1
  refine ⟨εmax,hεmax,?_⟩
  intro P he hε lo hi hlo hhi
  obtain ⟨hβ,hval,cA,CA,hcA,hCA,hready⟩ := h P he hε lo hi hlo hhi
  refine ⟨hβ,hval,cA,CA,hcA,hCA,?_⟩
  intro c C c₀ c₁ CM hc hC hc₀ hc₁ hCM
  let r := rates hc₁ hc₀ hC hlo hhi
  obtain ⟨Cn,hCn,hu⟩ := hready c C c₀ c₁ CM hc hC hc₀ hc₁ r
  refine ⟨Cn,hCn,?_⟩
  intro τ CV γ ht hv hγ n
  let k := Gsqg.GeneralExterior.constants α CM C lo hi r.perturbation c₁ 2
    ((n+2)+2).factorial r.C₆ r.Dg r.constant r.positive r.range r.decay r.small
    (by norm_num) (by positivity) (n+2)
  filter_upwards [hu,GeneralOutputsAssembly.uniform P he k n hα h1 hγ hCM,
    GeneralClock.uniform hα h1 hc hC hlo hhi ht hc₀,
    GeneralExterior.uniform hα h1 hv hCM] with l hmatrix hlocal hclock hfield
  intro s hs ea ec eC ec₀ ec₁ eM et ev eg el f hf
  obtain ⟨b⟩ := hclock hs ea ec eC et ec₀ el f hf
  refine ⟨b,hfield ea ev eM el hs,?_⟩
  subst α c C c₀ c₁ CM τ CV γ l
  exact ⟨hmatrix,hlocal⟩

end Gsqg.Plane.RealStrip.GeneralMatrixProfiles
