module

public import Gsqg.MainStrip
public import Gsqg.Plane.RealStrip.GeneralEarly
public import Gsqg.Plane.RealStrip.GeneralClock
public import Gsqg.Plane.RealStrip.ExteriorFields
public import Gsqg.Plane.RealStrip.Readout
public import Gsqg.Plane.RealStrip.Sampled

@[expose] public section

/-!
# Ordinary strip at a moving point

The scalar and its physical residual are expressed in the original strip
coordinates. Sampling and translation may be performed at any admissible
offset after the common selection. The output topology is the topology
of compactly supported smooth functions and uniform matrix paths.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralStrip

open Set Filter
open Weighted (Front)
open CriticalBand (Thin)
open GeneralInputs (Params Valid)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.GeneralExterior (V₀ V₁)
open Gsqg.Plane.RealStrip.GeneralMatrixMoved (Sampled)
open Gsqg.EarlyFinal (referenceBound)
open LevelVelocity (Kd)
open GevreyBump (ρ)
open FirstScale (duration)
open StripTimes (nextScale epsilon)
open StripWave (mu)
open OuterProfile (Schedule)

set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

variable {α k r p a₀ C₂ ψ t U : ℝ} {ha : 0 < α} {hu : α < 1}
  {s : Params} {lo f : ℝ}

abbrev moved (q₀ : Datum s → Field) (x : Datum s) (a : Offset s.T s.l) (z : Point) :=
  q₀ x (z + s.w • Compactness.rep a.val 0)

structure Solved (F : Front) (he : F.ε ≤ 1/10) (_b : Clock s lo U f) (m : ℕ)
    (cA CA D : ℝ) (Cn : ℕ → ℝ) (W : Datum s → Path) (q₀ : Datum s → Field) : Prop where
  scalar : ∀ x : Datum s, GeneralEarly.Result x.frame s.α s.CM s.l s.Hp s.γ s.w
    (fun u => coord (x.p u) []) x.θ (V₀ x) (V₁ x) (W x) (q₀ x) m (referenceBound F he)
  continuous : Continuous (fun p : Datum s × s.I × Point => W p.1 p.2.1 p.2.2)
  center : ∀ x, ∀ t ∈ s.I, ‖Kd ρ s.α s.d (W x t) 0‖ ≤ epsilon s.l ^ (5/4:ℝ)
  readout : Readout s D W
  initial : ∀ (x : Datum s) (a : Offset s.T s.l), StripMollify.S3 s.R s.w s.M m (referenceBound F he)
    (fun z => W x 0 (z + Compactness.rep a.val 0)) (moved q₀ x a)
  matrix : ∀ x a, Sampled F s.α s.d s.l s.T (duration s.c₀ f s.L) f cA CA Cn (rate x) (W x) a
  outputs : Gsqg.GeneralOutputs.S5 s.R s.w s.T
    (fun p : Datum s × Offset s.T s.l => moved q₀ p.1 p.2)
    (fun p => sampleMatrix s.α s.d (W p.1) p.2)
  reference : ∀ x, Gsqg.GeneralMatrix.Result F s.α s.d s.l s.T
    (duration s.c₀ f s.L) f cA CA Cn (rate x) (W x)
  referenceOutputs : Gsqg.GeneralOutputs.S5 s.R s.w s.T q₀
    (fun x => Gsqg.StripVelocityEarly.matrix s.α s.d (W x))

def Realized (F : Front) (he : F.ε ≤ 1/10) (s : Params) (lo U f cA CA D : ℝ)
    (Cn : ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ b : Clock s lo U f, ∃ W : Datum s → Path,
    ∃ q₀ : Datum s → Field, Solved F he b m cA CA D Cn W q₀

def Statement (S : UniformSelection.Selection ha hu k r p a₀ C₂ ψ t U)
    (F : Front) (hF : F.ε ≤ ψ) (hf : Thin α F) : Prop :=
  ∃ he : F.ε ≤ 1/10,
    0 < GeneralMatrix.shear F α ∧
    deriv (TruncatedDrift.U α F.ε (Weighted.p F)) 0 = GeneralMatrix.shear F α ∧
    ∃ cA CA D : ℝ, 0 < cA ∧ cA ≤ CA ∧ 0 < D ∧
    ∀ c C c₀ c₁ CM : ℝ, 0 < c → 1 ≤ C → 0 < c₀ → 0 < c₁ → c₁ ≤ 1 →
    c₀ ≤ c₁/16 → 1 ≤ CM →
    ∃ Cn : ℕ → ℝ, (∀ n, 0 < Cn n) ∧
    ∀ τ CV γ : ℝ, 0 < τ → 1 ≤ CV → 0 < γ →
    ∃ σ : Schedule, Tendsto σ.order atTop atTop ∧
    ∀ᶠ l : ℝ in atTop, ∀ {s : Params}, Valid s →
      s.α = α → s.c = c → s.C = C → s.c₀ = c₀ → s.c₁ = c₁ → s.CM = CM →
      s.τ = τ → s.CV = CV → s.γ = γ → s.l = l →
      Realized F he s (3/4*t) U ((S.data F hF hf).frequency (mu (nextScale l)))
        cA CA D Cn (σ.order (nextScale l))

end Gsqg.Plane.RealStrip.GeneralStrip
