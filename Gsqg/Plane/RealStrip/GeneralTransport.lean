module

public import Gsqg.Plane.RealStrip.GeneralTransport.Clock
public import Gsqg.Plane.RealStrip.GeneralSlowPath
public import Gsqg.Plane.RealStrip.SourceShearPhysical
public import Gsqg.Plane.RealStrip.ComparisonSourceScale

@[expose] public section

/-!
# Cutoff and shear transport estimates on each physical clock

The slow solution and the wave modes are evaluated on the same inverse clock.
The bounds retain the two scale constants used for the mixed term.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralTransport
open Set
open scoped Gsqg.GraphFront
open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves params)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.ComparisonSourceScale (Data)
open Gsqg.ComparisonLateOn (time_eq)
open StripTimes (epsilon)
open Gsqg.LateAssignedTransport (rate_eq omega_eq)
open SlowFixedContinuous (retime)
open Gsqg.Plane.RealStrip.SourceShearWindows
  (Delivery inverseClock slowGraph fundamental tail Clocks Inputs Numbers pairCost)

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

variable {F : Front} {s : Params} {lo f U D V N R Z C' B K : ℝ}
    {m n₆ n₇ k : ℕ} {b : Clock s lo U f}
    {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {Y : Datum s → LevelGraph.Point → ℝ}

variable (w : Waves F he b U D V N) (x : Datum s)

section Cutoff

open Correction (Space)
open Gsqg.Plane.RealStrip.LateSourceParts (discrepancy)
open Gsqg.LateSourceAggregate (Residual Remainder)

variable (A : RealStrip.ComparisonSourceScale.Data b.valid.alpha b.valid.upper hf he
    s.l f s.c₀ s.c s.C s.τ U D V N R Z C' lo B s.CM n₆ n₇ k)

/-- The first residual includes the difference between the two shears.
The scalar in the discrepancy remains in the source at each nonzero k. -/
theorem cutoff (hd : 8 ≤ s.d) :
    Residual (params A.prepared w x) (w.trace x).κ
      (Gsqg.SourceCutoffPrice.fundamental b.valid.alpha b.valid.upper hd (w.trace x).κ
        (w.trace x).B (cut b x) (w.z x)) ∧
    ∀ u v : Space F (params A.prepared w x),
      Remainder (params A.prepared w x) (w.trace x).κ
        (discrepancy b.valid.alpha b.valid.upper hd (w.trace x).κ u -
          discrepancy b.valid.alpha b.valid.upper hd (w.trace x).κ v) ‖u-v‖ := by
  obtain ⟨_,hw⟩ := A.cutoffReal
  obtain ⟨_,_,X,_,u,hg⟩ := w.mode x
  have hD : D + 1/5 ≤ n₆ := by linarith only [A.prices.mode,(w.trace x).data.large]
  refine hw (matching A.prepared w x) rfl (w.trace x).data (estimate x b)
    (cut_continuous b x) (X := X) (x := u) ?_ hD b.frequency.1 A.frequency.2 (w.bound x)
  change WaveVarying.Graph F b.valid.alpha b.valid.upper D _ _ (Gsqg.LateParameters.T s.l f s.c₀)
    _ _ _ _ _ _ _ _
  conv => arg 7; rw [time_eq]
  exact hg

end Cutoff

variable (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ
    U D V N R Z C' lo B s.CM n₆ n₇ k)

abbrev slow (y : Family F m K b Y) (x : Datum s) :=
  slowGraph (p₀ := retime (y.p x)) F (show 1 ≤ m+2 by omega) (y.u x)
    (inverseClock (retime (y.p x)) (b.joining x) (rate x))

private theorem synchronize {a T₁ T₂ Q L μ h₁ h₂ r₀ ω₁ ω₂ δ Λ' : ℝ}
    {lam shear : ℝ → ℝ}
    {v₁ : EvolutionPhysical.Slab a T₁ Q Λ' f lam shear}
    {v₂ : EvolutionPhysical.Slab a T₂ Q Λ' f lam shear}
    {u₁ : StripLinearSplit.Weights Q μ T₁ h₁ r₀ ω₁ δ n₆ n₇}
    {u₂ : StripLinearSplit.Weights Q μ T₂ h₂ r₀ ω₂ δ n₆ n₇}
    {hL : 1 ≤ L} {t₁ : 0 < T₁} {t₂ : 0 < T₂}
    (ht : T₁ = T₂) (hh : h₁ = h₂) (hw : ω₁ = ω₂) :
    LateSpace.Params.physical v₁ u₁ hL t₁ = LateSpace.Params.physical v₂ u₂ hL t₂ := by
  subst T₂ h₂ ω₂
  rfl

theorem window_estimates (y : Family F m K b Y) {K' H : ℝ}
    (hH : 1 ≤ H) (hHf : 1 ≤ H*f)
    (hpr : Numbers s.α s.C s.l f (FirstScale.duration s.c₀ f s.L) K'
      (s.Q^n₆ * StripWave.amplitude s.L f (-FirstScale.duration s.c₀ f s.L)) n₇) :
    let p := params A.prepared w x
    Clocks p (epsilon s.l) K' ((w.trace x).B - cut b x) (cut b x) ∧
    Inputs p (epsilon s.l) H (pairCost U V) N (slow y x) (fundamental F (w.z x))
      (tail F s.L f (StripWaveTail.coeff w.tower)) ∧
    ∀ t ∈ Icc p.a 0, |cut b x t| ≤ K' := by
  dsimp only
  have hw := A.prepared.prices.weights
  rw [omega_eq,rate_eq,time_eq] at hw
  have hD := SourceShearWindows.physical_estimates (F := F) (p₀ := retime (y.p x))
    (P := s.Hp) (Y := x.frame) (U := x.p) (W₀ := s.M) (C₅ := D)
    (x.continuous b.valid) x.data (b.estimates x) b.valid.hc (b.interval x) (b.join x).late hw hpr
    (fun t => ((y.witness x).scale _ t.property).1) (show 1 ≤ m+2 by omega)
    (y.witness x).result hH hHf A.frequency.2 A.pos.le (w.mode x).continuous
    (w.ready x) w.frozen.tail.major A.prices.mode
  have h : params A.prepared w x = SourceShearWindows.parameters (b.join x).late hw hpr :=
    synchronize (time_eq _ _ _) (rate_eq _ _) (omega_eq _ _ _ _)
  rw [h]
  exact hD

/-- The common bounds for the second residual and the fourth and fifth
terms hold for the independently chosen H3 path of each datum. -/
theorem delivery (y : Family F m K b Y) :
    Delivery (params A.prepared w x) ((w.trace x).B - cut b x) (cut b x)
      (slow y x) (fundamental F (w.z x)) (tail F s.L f (StripWaveTail.coeff w.tower)) := by
  obtain ⟨_,_,hH,hbud,hnum⟩ := A.shear
  obtain ⟨hHf,hpr⟩ := hnum f A.frequency
  obtain ⟨hc,hi,_⟩ := window_estimates w x A y hH hHf hpr
  exact SourceShearWindows.delivery hc hi hbud

end Gsqg.Plane.RealStrip.GeneralTransport
