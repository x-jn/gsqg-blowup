module

public import Gsqg.LateSourceTransport
public import Gsqg.ComparisonForcingParts
public import Gsqg.LateLinearPotential
public import Gsqg.SourceTailInitial

@[expose] public section

/-!
# Shear delivery and cutoff costs for one assigned strip

Transport the prepared time scale to the physical one explicitly. The
slow graph is evaluated on its own retimed Fourier domain. Both the
linear wave error and the perturbation use the same cutoff width.
-/
noncomputable section
namespace Gsqg.LateAssignedTransport
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
open Weighted (Front)
open LateSpace (Params Space)
open LateSourceTransport (Shear Cutoff)
open LateSourceParts (discrepancy)
open LateSourceAggregate (Residual Remainder)
open LateParameters (Prepared)
open ComparisonWaves (Waves)
open StripSpace StripSource Outer FirstStretch Scales
open StripTimes (epsilon nextScale q)
open StripWave (mu terminal amplitude)
open FirstScale (duration growth)
open TimeChange (transverse)
open EarlyUniform (rate)
open ComparisonLateOn (params strip Λ)
open ComparisonSpectral (WeightedSpace)
open SlowFixedContinuous (retime)
open SourceShearWindows (Delivery inverseClock slowGraph fundamental tail)
open SourceCutoffPrice (Matching)

set_option maxRecDepth 15000
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 150000

variable {F : Front} {α l R Z₀ C' A lo' B : ℝ} {n₆ n₇ : ℕ}

theorem rate_eq (l f : ℝ) : LateParameters.h l f = growth f (nextScale l) := by
  rw [LateParameters.h,mu,growth,div_eq_mul_inv]

theorem omega_eq (l f c₀ : ℝ) (n₆ : ℕ) :
    LateParameters.omega l f c₀ n₆ =
      q l^n₆ * amplitude (nextScale l) f (-duration c₀ f (nextScale l)) := by
  rw [LateParameters.omega,rate_eq,ComparisonLateOn.time_eq]
  rfl

private theorem same {p r : Params} (hQ : p.Q = r.Q) (hμ : p.μ = r.μ)
    (hL : p.L = r.L) (ha : p.a = r.a) (ht : p.T = r.T) (hh : p.h = r.h)
    (h₀ : p.r₀ = r.r₀) (hω : p.ω = r.ω) (hδ : p.δ = r.δ) (hR : p.R = r.R)
    (h₆ : p.n₆ = r.n₆) (h₇ : p.n₇ = r.n₇) (hρ : p.ρ = r.ρ) : p = r := by
  cases p
  cases r
  simp only at *
  subst_vars
  rfl

variable {a : Parameters} {c C τ c₀ lo hi f U D V N γ CV Cw K : ℝ} {n m : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin a.α F}
  {b : ComparisonClock.Clock s c₀ lo hi f}

abbrev cut (b : ComparisonClock.Clock s c₀ lo hi f) (x : a.enlarge.space) :=
  SourceShear.shear (b.joining x) (time (a.L 0)) (rate s x) (transverse (s.frame x))

variable (P : Prepared ha hu hf R (L (a.L 0) n) f Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇)
    (w : Waves F he b U D V N) (x : a.enlarge.space)

theorem matching : Matching (params P w x) (L (a.L 0) n) f :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,P.pos,P.prices⟩

theorem follows : LateLinearPotential.Follows (params P w x)
    (LateSymbolLimit.clock (strip w x)) (strip w x).κ := by
  intro t
  let p := params P w x
  change (strip w x).κ (max p.a (p.clamp t).val) = _
  change (strip w x).κ (max p.a (max p.a (min (t:ℝ) 0))) = _
  have h : p.a ≤ (t:ℝ) := t.property.1
  rw [min_eq_left t.property.2,max_eq_right h,max_eq_right h]

theorem cut_continuous (b : ComparisonClock.Clock s c₀ lo hi f) (x : a.enlarge.space) :
    ContinuousOn (cut b x) (TimeChange.span (b.joining x) (time (a.L 0)) (rate s x)) := by
  have hp := (b.join x).start.trans (b.join x).stop
  obtain ⟨_,hb,_⟩ := SlowResult.clock (s.valid x).cont hp (b.estimates x)
    (lam₀ := TimeChange.freq f (time (a.L 0)) (s.frame x).g) (fun _ _ => rfl)
  exact SourceCutoff.physical_hat_continuous (b.join x).late.rescale (b.join x).continuous
    (hb.mono (Icc_subset_Icc_left (b.join x).start.le))

theorem estimate (x : a.enlarge.space) (b : ComparisonClock.Clock s c₀ lo hi f) :
    ∀ t ∈ TimeChange.span (b.joining x) (time (a.L 0)) (rate s x),
      |cut b x t - SourceShear.shear (b.joining x) (time (a.L 0)) (rate s x)
        (ComparisonClock.reference s x) t| ≤ epsilon (L (a.L 0) n)^2 :=
  fun t ht => ((b.join x).late.control t ht).1

theorem cutoff {M : ℝ} (hc : Cutoff ha hu F M U V lo n₇ (L (a.L 0) n))
    (hn : D + Λ a.α + 2 ≤ n₆) (hf : f ≤ U) :
    ∃ h : 8 ≤ SourceCutoff.length a.α M (L (a.L 0) n),
      Residual (params P w x) (strip w x).κ
        (SourceCutoffPrice.fundamental ha hu h (strip w x).κ (strip w x).B
          (cut b x) (w.z x)) ∧
      ∀ u v : Space F (params P w x), Remainder (params P w x) (strip w x).κ
        (discrepancy ha hu h (strip w x).κ u - discrepancy ha hu h (strip w x).κ v) ‖u-v‖ := by
  obtain ⟨h,hw⟩ := hc
  obtain ⟨_,_,X,_,u,hg⟩ := w.mode x
  have hD : D + 1/5 ≤ n₆ := by linarith only [hn,(strip w x).data.large]
  refine ⟨h,hw (matching P w x) rfl (strip w x).data (estimate x b)
    (cut_continuous b x) (X := X) (x := u) ?_ hD b.frequency.1 hf (w.bound x)⟩
  change WaveVarying.Graph F ha hu D _ _ (LateParameters.T (L (a.L 0) n) f c₀)
    _ _ _ _ _ _ _ _
  conv => arg 7; rw [ComparisonLateOn.time_eq]
  exact hg


variable {Y : a.enlarge.space → LevelGraph.Point → ℝ}
    {Z : a.enlarge.space → ComparisonSpectral.Clock (time (a.L 0))}
    {u : a.enlarge.space → WeightedSpace F m (time (a.L 0))}

def slow (b : ComparisonClock.Clock s c₀ lo hi f)
    (Z : a.enlarge.space → ComparisonSpectral.Clock (time (a.L 0)))
    (u : a.enlarge.space → WeightedSpace F m (time (a.L 0))) (x : a.enlarge.space) :=
  slowGraph (p₀ := retime (Z x)) F (show 1 ≤ m+2 by omega) (u x)
    (inverseClock (retime (Z x)) (b.joining x) (rate s x))

theorem delivery
    (hb : 2 ≤ a.L 0) (hlog : 8 ≤ Real.log (a.L 0)) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (hc : 0 < c)
    (h : Shear F a.α C U lo c₀ V N n₆ n₇ (L (a.L 0) n))
    (hn : D + Λ a.α + 2 ≤ n₆) (hf : f ≤ U) (hv : 0 ≤ V)
    (hy : ComparisonForcingParts.Selected F m K I b Y Z u) :
    Delivery (params P w x) ((strip w x).B - cut b x) (cut b x)
      (slow b Z u x) (fundamental F (w.z x))
      (tail F (L (a.L 0) (n+1)) f (StripWaveTail.coeff w.tower)) := by
  obtain ⟨K',H',hH,hbud,hnum⟩ := h
  obtain ⟨hHf,hpr⟩ := hnum f ⟨b.frequency.1,hf⟩
  have hw := P.prices.weights
  rw [omega_eq,rate_eq,ComparisonLateOn.time_eq] at hw

  have hD := SourceShearWindows.physical_delivery (F := F) (p₀ := retime (Z x))
    (P := H (a.L 0) n) (Y := s.frame x) (U := fun t => I.E.V (x,t))
    (W₀ := ComparisonScales.depth (a.L 0) Cw n) (C₅ := D)
    (s.valid x).cont (ComparisonClock.data s hb hlog hτ hτ' x) (b.estimates x) hc
    (b.interval x) (b.join x).late hw hpr (fun t => ((hy x).scale _ t.property).1)
    (show 1 ≤ m+2 by omega) (hy x).result hH hHf hf hv (w.mode x).continuous
    (w.ready x) w.frozen.tail.major hn hbud
  have he : params P w x = SourceShearWindows.parameters (b.join x).late hw hpr := by
    refine same rfl rfl rfl rfl (ComparisonLateOn.time_eq _ _ _) (rate_eq _ _)
      rfl (omega_eq _ _ _ _) rfl rfl rfl rfl ?_
    change StripLinearHigh.analytic (q (L (a.L 0) n))
      (LateParameters.T (L (a.L 0) n) f c₀) f = _
    rw [ComparisonLateOn.time_eq]
    rfl
  rw [he]
  exact hD


theorem paid {M : ℝ}
    (hprice : SourceTailInitial.Price ha hu F he (L (a.L 0) n) c₀ M lo U N V (Λ a.α) n₆)
    (hn : D + Λ a.α + 2 ≤ n₆) (hf : f ≤ U) :
    ∃ h : 8 ≤ SourceCutoff.length a.α M (L (a.L 0) n),
      SourceTailInitial.Paid h (strip w x).κ w.tower (params P w x) (w.z x) := by
  obtain ⟨h,hp⟩ := hprice
  have prices := P.prices
  rw [rate_eq,ComparisonLateOn.time_eq] at prices
  let j := EarlyModes.strip b w.large w.coeff_pos w.lower x
  obtain ⟨hL,hT,hPaid⟩ := hp ⟨b.frequency.1,hf⟩ j.data hn w.frozen
    (w.mode x).continuous (w.ready x) prices
  have heq : params P w x = Params.physical j.data prices.weights hL hT := by
    refine same rfl rfl rfl rfl (ComparisonLateOn.time_eq _ _ _) (rate_eq _ _)
      rfl rfl rfl rfl rfl rfl ?_
    change StripLinearHigh.analytic (q (L (a.L 0) n))
      (LateParameters.T (L (a.L 0) n) f c₀) f = _
    rw [ComparisonLateOn.time_eq]
    rfl
  refine ⟨h,?_⟩
  rw [heq]
  exact hPaid

end Gsqg.LateAssignedTransport
