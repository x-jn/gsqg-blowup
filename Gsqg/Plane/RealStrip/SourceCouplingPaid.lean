module

public import Gsqg.SourceCouplingPaid
public import Gsqg.Plane.RealStrip.SourceCouplingRealizes
public import Gsqg.Plane.RealStrip.SourceCouplingSlow

@[expose] public section

/-!
# Uniform nonlinear potential in the real strip

The evolving wave and frozen subtraction use their original coefficients.
The quadratic variation is evaluated in the larger real space.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.SourceCouplingPaid

open GraphLinear (Data)
open Weighted (Front both)
open LateSpace (Params)
open Gsqg.Plane.RealStrip.LateSourcePhysical (Potential)
open Gsqg.SourceQuadraticWindows (Physical)
open Gsqg.SourceCouplingInputs (Stage Slice FieldPath packet size)
open Gsqg.SourceCouplingPrice (bound)
open Gsqg.Plane.RealStrip.SourceCouplingRealizes (quadratic)
open SourceTailInitial (Paid)
open StripWave (mu)
open StripWaveTail (coeff)
open WaveAssembly (seed)
open StripTimes (nextScale)
open Gsqg.SourceCouplingSlow (loss)

export Gsqg.SourceCouplingPaid (frozen fifth base A A_nonneg)

set_option maxHeartbeats 700000
set_option maxRecDepth 6000

variable {F : Front} {α c₀ : ℝ}

/-- The leading constant is chosen before the scale and is independent
of the clock, the physical cutoff length and the selected waveform. -/
theorem actual {lo : ℝ} (hc : 0 < c₀) (hlo : 0 < lo) (n₆ n₇ : ℕ) (Λ B : ℝ)
    (P₀ : Data (both F)) (hp : P₀.p = Weighted.p F)
    (hc' : P₀.c = HeatKernel.coefficient P₀.α) (M U V N : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {p : Params}, ∀ hL : p.L = nextScale l,
      ∀ {f : ℝ}, f ∈ Icc lo B → ∀ {lam shear : ℝ → ℝ},
      ∀ y : Physical p c₀ f Λ n₆ n₇ lam shear,
      ∀ (P : Data (both F)), P.α = P₀.α → P.c = P₀.c → P.ε = P₀.ε → P.p = P₀.p →
      ∀ {d : ℝ} {hd : 8 ≤ d}, P.χ = (fun r => GevreyBump.ρ (r/d)) →
      ∀ {K G : ℝ} {he : F.ε ≤ 1/10} {hl : 0 ≤ f}
        {g : WaveCone.Frozen F P₀.small P₀.upper f (mu p.L) K G
          (WaveAssembly.pair F P₀.small P₀.upper f)}
        {w : WaveHigh.Series F he P₀.small P₀.upper f (mu p.L) hl (seed g 0)}
        {u : FieldPath F} {z : ℝ → Slice F} {C : ℝ},
        Paid hd lam w p z →
        ∀ h : Stage p lam u z (coeff w) (seed g 1) f M U V C N Λ l,
        ∀ t : Potential F p,
          t.quadratic = quadratic ((packet hL y h).background P) (frozen p lam w) →
          Potential.Quadratic p lam (2*bound P₀ (size M U V N)) t := by
  filter_upwards [SourceCouplingRealizes.actual hc hlo n₆ n₇ Λ B P₀ hp M U V N] with l hr
  intro p hL f hf lam shear y P hα hC hε hP d hd hχ K G he hl g w u z C h₅ h t ht
  exact hr hL hf y P hα hC hε hP h _ t ht
    (fifth (packet hL y h) rfl h₅ (hP.trans hp) (hC.trans hc') hα hχ)


def Actual (ha : 0 < α) (hu : α < 1) (F : Front) (he : F.ε ≤ 1/10)
    (lo c₀ U V N Λ : ℝ) (n₆ n₇ : ℕ) (l : ℝ) : Prop :=
  ∀ {p : Params}, ∀ hL : p.L = nextScale l,
    ∀ {f : ℝ}, f ∈ Icc lo U → ∀ {lam shear : ℝ → ℝ},
    ∀ y : Physical p c₀ f Λ n₆ n₇ lam shear,
    ∀ (P : Data (both F)), P.α = α → P.c = HeatKernel.coefficient α →
    P.ε = F.ε → P.p = Weighted.p F →
    ∀ {d : ℝ} {hd : 8 ≤ d}, P.χ = (fun r => GevreyBump.ρ (r/d)) →
    ∀ {K G : ℝ} {hl : 0 ≤ f}
      {g : WaveCone.Frozen F ha hu f (mu p.L) K G (WaveAssembly.pair F ha hu f)}
      {w : WaveHigh.Series F he ha hu f (mu p.L) hl (seed g 0)}
      {u : FieldPath F} {z : ℝ → Slice F} {C : ℝ},
      Paid hd lam w p z →
      ∀ h : Stage p lam u z (coeff w) (seed g 1) f (loss lo) U V C N Λ l,
      ∀ t : Potential F p,
        t.quadratic = quadratic ((packet hL y h).background P) (frozen p lam w) →
        Potential.Quadratic p lam (A ha hu F he lo U V N) t

theorem actual_atTop {lo : ℝ} (ha : 0 < α) (hu : α < 1) (F : Front) (he : F.ε ≤ 1/10)
    (hlo : 0 < lo) (hc₀ : 0 < c₀) (U V N Λ : ℝ) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop, Actual ha hu F he lo c₀ U V N Λ n₆ n₇ l := by
  filter_upwards [actual hc₀ hlo n₆ n₇ Λ U (base ha hu F he) rfl rfl (loss lo) U V N]
    with l h
  intro p hL f hf lam shear y P hα hc hε hp d hd hχ K G hl g w u z C hw hx t ht
  exact h hL hf y P hα hc hε hp hχ hw hx t ht

end Gsqg.Plane.RealStrip.SourceCouplingPaid
