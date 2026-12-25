module

public import Gsqg.GeneralWaves
public import Gsqg.GeneralSlowPath
public import Gsqg.LateAssignedTransport
public import Gsqg.ComparisonSourceScale

@[expose] public section

/-!
# Lemma 5.8 for shear and cutoff on the full data space

The two shears are compared on the inverse clock of the datum.
The analytic radius and both weights use this same clock.
The cutoff exponent is the independent parameter CM of Section 5.
-/

noncomputable section
namespace Gsqg.GeneralTransport
open Set
open scoped Gsqg.GraphFront
open Weighted (Front)
open GeneralInputs (Params)
open GeneralClock (Clock rate)
open GeneralWaves (Waves params)
open GeneralSlowPath (Family)
open ComparisonSourceScale (Data)
open ComparisonLateOn (Λ time_eq)
open StripTimes (epsilon)
open TimeChange (transverse)
open LateSpace (Space)
open LateSourceParts (discrepancy)
open LateSourceAggregate (Residual Remainder)
open LateParameters (Prepared)
open LateAssignedTransport (rate_eq omega_eq)
open SlowFixedContinuous (retime)
open SourceShearWindows (Delivery inverseClock slowGraph fundamental tail)
open SourceCutoffPrice (Matching)

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

variable {F : Front} {s : Params} {lo f U D V N R Z C' B K A₀ lo' : ℝ}
    {m n₆ n₇ k : ℕ} {b : Clock s lo U f}
    {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}

abbrev cut (b : Clock s lo U f) (x : GeneralInputs.Datum s) :=
  SourceShear.shear (b.joining x) s.T (rate x) (transverse x.frame)

variable (r : Prepared b.valid.alpha b.valid.upper hf R s.l f Z C' A₀ lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) (x : GeneralInputs.Datum s)

theorem matching : Matching (params r w x) s.l f :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,r.pos,r.prices⟩

theorem follows : LateLinearPotential.Follows (params r w x)
    (LateSymbolLimit.clock (w.trace x)) (w.trace x).κ := by
  intro t
  let p := params r w x
  change (w.trace x).κ (max p.a (max p.a (min (t:ℝ) 0))) = _
  have h : p.a ≤ (t:ℝ) := t.property.1
  rw [min_eq_left t.property.2,max_eq_right h,max_eq_right h]

theorem cut_continuous (b : Clock s lo U f) (x : GeneralInputs.Datum s) :
    ContinuousOn (cut b x) (TimeChange.span (b.joining x) s.T (rate x)) := by
  obtain ⟨_,hb,_⟩ := SlowResult.clock x.continuous b.valid.time (b.estimates x)
    (lam₀ := TimeChange.freq f s.T x.frame.g) (fun _ _ => rfl)
  exact SourceCutoff.physical_hat_continuous (b.join x).late.rescale (b.join x).continuous
    (hb.mono (Icc_subset_Icc_left (b.join x).start.le))

theorem estimate (x : GeneralInputs.Datum s) (b : Clock s lo U f) :
    ∀ t ∈ TimeChange.span (b.joining x) s.T (rate x),
      |cut b x t - SourceShear.shear (b.joining x) s.T (rate x) x.b₀ t| ≤ epsilon s.l^2 :=
  fun t ht => ((b.join x).late.control t ht).1

variable (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ
    U D V N R Z C' lo B s.CM n₆ n₇ k)

/-- The first residual includes the difference between the two shears.
The scalar in the discrepancy remains in the source at each nonzero k. -/
theorem cutoff (hd : 8 ≤ s.d) :
    Residual (params A.prepared w x) (w.trace x).κ
      (SourceCutoffPrice.fundamental b.valid.alpha b.valid.upper hd (w.trace x).κ
        (w.trace x).B (cut b x) (w.z x)) ∧
    ∀ u v : Space F (params A.prepared w x),
      Remainder (params A.prepared w x) (w.trace x).κ
        (discrepancy b.valid.alpha b.valid.upper hd (w.trace x).κ u -
          discrepancy b.valid.alpha b.valid.upper hd (w.trace x).κ v) ‖u-v‖ := by
  obtain ⟨_,hw⟩ := A.cutoff
  obtain ⟨_,_,X,_,u,hg⟩ := w.mode x
  have hD : D + 1/5 ≤ n₆ := by linarith only [A.prices.mode,(w.trace x).data.large]
  refine hw (matching A.prepared w x) rfl (w.trace x).data (estimate x b)
    (cut_continuous b x) (X := X) (x := u) ?_ hD b.frequency.1 A.frequency.2 (w.bound x)
  change WaveVarying.Graph F b.valid.alpha b.valid.upper D _ _ (LateParameters.T s.l f s.c₀)
    _ _ _ _ _ _ _ _
  conv => arg 7; rw [time_eq]
  exact hg

abbrev slow (y : Family F m K b Y) (x : GeneralInputs.Datum s) :=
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

/-- The common bounds for the second residual and the fourth and fifth
terms hold for the independently chosen H3 path of each datum. -/
theorem delivery (y : Family F m K b Y) :
    Delivery (params A.prepared w x) ((w.trace x).B - cut b x) (cut b x)
      (slow y x) (fundamental F (w.z x)) (tail F s.L f (StripWaveTail.coeff w.tower)) := by
  obtain ⟨_,_,hH,hbud,hnum⟩ := A.shear
  obtain ⟨hHf,hpr⟩ := hnum f A.frequency
  have hw := A.prepared.prices.weights
  rw [omega_eq,rate_eq,time_eq] at hw
  have hD := SourceShearWindows.physical_delivery (F := F) (p₀ := retime (y.p x))
    (P := s.Hp) (Y := x.frame) (U := x.p) (W₀ := s.M) (C₅ := D)
    x.continuous x.data (b.estimates x) b.valid.hc (b.interval x) (b.join x).late hw hpr
    (fun t => ((y.witness x).scale _ t.property).1) (show 1 ≤ m+2 by omega)
    (y.witness x).result hH hHf A.frequency.2 A.pos.le (w.mode x).continuous
    (w.ready x) w.frozen.tail.major A.prices.mode hbud
  have h : params A.prepared w x = SourceShearWindows.parameters (b.join x).late hw hpr :=
    synchronize (time_eq _ _ _) (rate_eq _ _) (omega_eq _ _ _ _)
  rw [h]
  exact hD

end Gsqg.GeneralTransport
