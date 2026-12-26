module

public import Gsqg.Plane.RealStrip.Statement
public import Gsqg.Plane.RealStrip.GeneralOutputs.Topology

@[expose] public section

/-!
# Physical outputs of the selected moving strip

Every offset acts on the same scalar. Its initial value is used both in
the translation of the mollification and in the shifted comparison.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralStrip

open Set Filter
open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.GeneralExterior (V₀ V₁)
open Gsqg.Plane.RealStrip.GeneralMatrixMoved (Sampled)
open Gsqg.EarlyFinal (referenceBound)
open LevelVelocity (Kd)
open GevreyBump (ρ)
open FirstScale (duration)
open StripTimes (epsilon)
open Gsqg.EarlyLate (joined)

set_option maxRecDepth 19000
set_option maxHeartbeats 1500000

variable {s : Params} {lo U f cA CA cB CB D : ℝ} {Cn Bn : ℕ → ℝ}
  {F : Front} {he : F.ε ≤ 1/10} {b : Clock s lo U f} {m : ℕ}

def UniformReadout (s : Params) (D : ℝ) : Prop :=
  ∀ W : Datum s → Path, Continuous (fun p : Datum s × s.I × Point => W p.1 p.2.1 p.2.2) →
    (∀ p, ∀ t ∈ s.I, ∀ z : Point, |W p t z| ≤ 1) →
    (∀ p, ∀ t ∈ s.I, ∀ z : Point, |z.2| ≤ 17/20 → W p t z = 1) →
    (∀ p, ∀ t ∈ s.I, ‖Kd ρ s.α s.d (W p t) 0‖ ≤ epsilon s.l ^ (5/4:ℝ)) →
    Readout s D W

def UniformMatrix (F : Front) (s : Params) (f cA CA cB CB : ℝ) (Cn Bn : ℕ → ℝ) : Prop :=
  ∀ {ν : ℝ → ℝ} {W : Path},
    GeneralMatrix.Result F s.α s.d s.l s.T (duration s.c₀ f s.L) f cA CA Cn ν W →
    ∀ a : Offset s.T s.l,
      Sampled F s.α s.d s.l s.T (duration s.c₀ f s.L) f cB CB Bn ν W a

theorem initial_eq (b : Clock s lo U f) (F : Front)
    (Z : Datum s → LevelGraph.Point → ℝ) (w : ∀ x, EarlyKernel.Domain (b.joining x) → ℝ)
    (x : Datum s) :
    Gsqg.GeneralEarly.initial s.α s.CM s.l s.w (b.joining x) (w x) =
      Gsqg.StripMollify.initial s.R (Real.exp (-4*s.M)) s.w
        (joined F (fun i : Datum s => i.frame) f Z w x 0) := by
  rw [joined,Gsqg.ComparisonResidual.joined,
    Gsqg.ComparisonResidual.before _ _ (b.mem x).1]
  rfl

theorem assemble {W : Datum s → Path} {q₀ : Datum s → Field}
    (hl : epsilon s.l ≤ 1/100) (hcB : cB ≤ cA) (hCB : CA ≤ CB) (hBn : ∀ n, Cn n ≤ Bn n)
    (hD : UniformReadout s D) (hM : UniformMatrix F s f cA CA cB CB Cn Bn)
    (h₁ : ∀ x : Datum s, GeneralEarly.Result x.frame s.α s.CM s.l s.Hp s.γ s.w
      (fun u => coord (x.p u) []) x.θ (V₀ x) (V₁ x) (W x) (q₀ x) m (referenceBound F he))
    (h₄ : ∀ x, GeneralMatrix.Result F s.α s.d s.l s.T (duration s.c₀ f s.L) f cA CA Cn
      (rate x) (W x))
    (h₅ : Gsqg.GeneralOutputs.S5 s.R s.w s.T q₀
      (fun x => Gsqg.StripVelocityEarly.matrix s.α s.d (W x)))
    (hq : ∀ x, q₀ x = Gsqg.StripMollify.initial s.R (Real.exp (-4*s.M)) s.w (W x 0))
    (hc : Continuous (fun p : Datum s × s.I × Point => W p.1 p.2.1 p.2.2))
    (h₀ : ∀ x, ∀ t ∈ s.I, ‖Kd ρ s.α s.d (W x t) 0‖ ≤ epsilon s.l ^ (5/4:ℝ)) :
    Solved F he b m cB CB D Bn W q₀ := by
  have hp := fun x => (h₁ x).profile
  have hr : Readout s D W := by
    refine hD W hc ?_ ?_ h₀
    · intro x t ht z
      have h := (hp x).range t ht z
      exact (abs_of_nonneg h.1).trans_le h.2
    · intro x t ht z hz
      exact (hp x).plateau t ht z (by linarith)
  obtain ⟨hi,ho⟩ := GeneralOutputs.moved b.valid hl h₅
    (fun x => (h₁ x).initial) hq (fun x => (h₁ x).smooth) hp hr
  exact ⟨h₁,hc,h₀,hr,hi,fun x => hM (h₄ x),ho,
    fun x => ((h₄ x).weaken hcB hCB hBn).original,h₅⟩

end Gsqg.Plane.RealStrip.GeneralStrip
