module

public import Gsqg.Plane.RealStrip.SourceShearWindows
public import Gsqg.Plane.RealStrip.SlowResult

@[expose] public section

/-!
# Shear on the real slow path

The physical inverse clock reads the same slow solution, fundamental modes
and frozen tail in both windows. The only slow estimates used here are
the analytic gap and the cubic size bound.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.SourceShearWindows

open Weighted (Front both)
open LateSpace (Params J)
open SourceShear
open Mixed
open StripLinearLow (weight second slot tiny Raw)
open StripLinearSplit (denom SourceJets)
open SourceCutoff (Mass massCost)
open StarProduct (synth)

set_option maxRecDepth 4096
set_option maxHeartbeats 550000

variable {F : Front} {p : Params} {I : Type*} [TopologicalSpace I] [CompactSpace I]
  {r w : I → ℝ} {M N : ℝ}

section Physical

open StripTimes (epsilon)
open GraphFront (lower)
open GraphInitial (lower_norm size_le)

variable {m : ℕ} {p₀ : SlowStrip.Scales}
  {α d l K C C₀ V M₀ D R f : ℝ}
  {ν β χ : ℝ → ℝ}
  {U : p₀.I → Class α D C₀ (D/(100*M₀)) R}
  {u : p₀.Fourier (VerticalJet.domain F.ε) m}

theorem slow_size (hm : 1 ≤ m) (h : Gsqg.Plane.RealStrip.SlowResult.Result F d l K ν χ β U u)
    (τ : ℝ → p₀.I) (s : I → ℝ) (ht : Continuous fun i => τ (s i))
    (hC : 1 ≤ C) (hf : 1 ≤ C*f) (hs : ∀ i, f ≤ p₀.scale (τ (s i)))
    (hr : Continuous r) (hr' : ∀ i, 0 ≤ r i) (hb : ∀ i, r i ≤ f/16) :
    Size r (fun _ => epsilon l ^ 3) (fun i => slowGraph F hm u τ (s i)) C := by
  have hJ (a) : ‖slowMap F hm a‖ ≤ ‖a‖ := by
    change ‖lower F hm ((Gsqg.SlowProjection.front F m).symm a)‖ ≤ _
    rw [lower_norm]
    exact (size_le hm _).trans_eq ((Gsqg.SlowProjection.front F m).symm.norm_map a)
  refine (Size.slowGraph u _ hJ _ ht h.gap hC hf hs hr hr' hb).normalize
    (pow_pos (Real.exp_pos _) _) ?_
  rw [mul_comm _ C]
  exact mul_le_mul_of_nonneg_left h.solution.2.1 (zero_le_one.trans hC)

end Physical

section Inputs
open StripTimes (epsilon)
open StripWave (amplitude terminal)
open WaveVarying (lateWeight)

variable {m : ℕ} {p₀ : SlowStrip.Scales}
  {α d l K C C₀ V M₀ D R f Λ U₀ C₅ : ℝ}
  {ν β χ : ℝ → ℝ}
  {U : p₀.I → Class α D C₀ (D/(100*M₀)) R}
  {u : p₀.Fourier (VerticalJet.domain F.ε) m}
  {z : ℝ → J F} {v : J F} {κ : ℝ → ℝ}
  {Z : ℕ → ℤ → VerticalJet.Jet (both F) 2}

/-- The same u, z and Z supply all six graph estimates. τ is the physical
inverse clock on the strip, with values in the closed slow time interval. -/
theorem inputs (hm : 1 ≤ m) (hu : Gsqg.Plane.RealStrip.SlowResult.Result F d l K ν χ β U u)
    (τ : ℝ → p₀.I) (ht : ContinuousOn τ (Icc p.a 0))
    (hC : 1 ≤ C) (hf : 1 ≤ C*f)
    (hs : ∀ t ∈ Icc p.a 0, f ≤ p₀.scale (τ t))
    (hz : ContinuousOn z (Icc p.a 0))
    (hw : StripWaveAssembly.SourceReady p.a p.T p.Q p.L f Λ U₀ C₅ V N (epsilon l) κ z v Z)
    (hZ : StripWaveTail.Estimate p.L f N Z)
    (hn : C₅ + Λ + 2 ≤ (p.n₆:ℝ))
    (ha : p.a ≤ -p.T) (hT : 0 ≤ p.T) (hh : p.h = FirstScale.growth f p.L) (hr : p.r₀ = terminal p.L) (hR : p.R ≤ f/16)
    (he : p.L^2 * p.ω ≤ epsilon l) :
    Inputs p (epsilon l) C (pairCost f V) N
      (slowGraph F hm u τ) (fundamental F z) (tail F p.L f Z) := by
  have hL' := zero_lt_one.trans_le p.hL
  have H (t : Left p) : t.val ∈ Icc p.a 0 :=
    ⟨t.property.1,t.property.2.trans (neg_nonpos.mpr hT)⟩
  have J' (t : Right p) : t.val ∈ Icc p.a 0 := ⟨ha.trans t.property.1,t.property.2⟩
  have hu' : Icc p.a 0 ⊆ p.I := Icc_subset_Icc p.ha.1 le_rfl
  have cL := p.continuous.comp_continuous continuous_subtypeVal (fun t => hu' (H t))
  have cR := p.continuous.comp_continuous continuous_subtypeVal (fun t => hu' (J' t))
  have bL (t : Left p) := (p.radius _ (hu' (H t))).2.trans hR
  have bR (t : Right p) := (p.radius _ (hu' (J' t))).2.trans hR
  have : Nonempty (Left p) := ⟨⟨-p.T,ha,le_rfl⟩⟩
  have : Nonempty (Right p) := ⟨⟨0,neg_nonpos.mpr hT,le_rfl⟩⟩

  have hω : p.ω = WaveVarying.base p.Q (p.n₆:ℝ) p.L f p.T := by
    rw [p.w.endpoint,hh,hr,WaveVarying.base,Real.rpow_natCast]
    rfl
  have hW (t : ℝ) : w₁ p t = lateWeight p.Q (p.n₆:ℝ) p.L f p.T t := by
    rw [w₁,hh,hr,hω]
    rfl
  have hWe (t : Right p) : w₁ p t = amplitude p.L f t + p.ω := by
    rw [hW,WaveVarying.late_eq t.property.1,hω]
  have cW : Continuous fun t : Right p => w₁ p t := by
    simp_rw [hWe]
    unfold amplitude
    fun_prop
  have pW (t : Right p) : 0 < w₁ p t := p.w.omega.trans_le (p.w.low _)
  obtain ⟨_,_,_,_,_,hI,hJ⟩ := hw _ hn
  refine ⟨slow_size hm hu τ _ (ht.comp_continuous continuous_subtypeVal H) hC hf
    (fun t => hs _ (H t)) cL (fun t => (p.radius _ (hu' (H t))).1) bL,
    slow_size hm hu τ _ (ht.comp_continuous continuous_subtypeVal J') hC hf
    (fun t => hs _ (J' t)) cR (fun t => (p.radius _ (hu' (J' t))).1) bR,?_,?_,?_,?_⟩
  · refine Size.pair _ (hz.comp_continuous continuous_subtypeVal H) cL bL
      continuous_const (fun _ => p.w.omega) ?_
    intro t
    rw [hω]
    exact (hI _ t.property).2.1
  · refine Size.pair _ (hz.comp_continuous continuous_subtypeVal J') cR bR cW pW ?_
    intro t
    rw [hW]
    exact (hJ _ t.property).2.1
  · refine tail_size hL' hZ _ continuous_subtypeVal (fun t => (H t).2)
      cL bL continuous_const (fun _ => mul_pos (Real.exp_pos _) p.w.omega) ?_
    intro t
    have hx : amplitude p.L f t ≤ p.ω := hω.symm ▸ (hI _ t.property).1
    rw [sq (amplitude _ _ _),← mul_assoc]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans he)
      hx (StripWave.amplitude_pos hL' f _).le (Real.exp_pos _).le
  refine tail_size hL' hZ _ continuous_subtypeVal (fun t => t.property.2)
    cR bR (continuous_const.mul (cW.pow 2))
    (fun t => mul_pos (pow_pos hL' _) (pow_pos (pW t) _)) ?_
  intro t
  simp only [hWe]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (StripWave.amplitude_pos hL' f _).le
    (le_add_of_nonneg_right p.w.omega.le) _) (sq_nonneg _)

end Inputs

section SameSolution

open TimeChange (Late clock physical)
open StripTimes (q nextScale epsilon)
open FirstScale (growth)
open StripWave (terminal)

variable {p₀ : SlowStrip.Scales} {α C d l S f K ω : ℝ} {n₆ n₇ : ℕ}
  {g b bstar v : ℝ → ℝ}

variable {m : ℕ} {a K₀ C₀ V M₀ D R Λ U₀ C₅ P H : ℝ}
  {χ : ℝ → ℝ} {U : p₀.I → Class α D C₀ (D/(100*M₀)) R}
  {u : p₀.Fourier (VerticalJet.domain F.ε) m}
  {z : ℝ → J F} {v₀ : J F}
  {Z : ℕ → ℤ → VerticalJet.Jet (both F) 2}

/-- At one scale, the graphs use the same physical speed, terminal time,
actual shear, frequency, varying profile and frozen coefficients. -/
theorem same_solution
    (hc : Late d p₀.T α C l (q l) S f g b bstar v)
    (hw : StripLinearSplit.Weights (q l) ((nextScale l)^40)⁻¹ S (growth f (nextScale l))
      (terminal (nextScale l)) ω (tiny (nextScale l)) n₆ n₇)
    (h : Numbers α C l f S K ω n₇)
    (hP : 1 ≤ P) (hH : q l * P ≤ q l^3)
    (hv : ContinuousOn v (Icc d p₀.T)) (hs : ContinuousOn bstar (Icc d p₀.T))
    (hb : ∀ x ∈ Icc d p₀.T, bstar x ∈ Icc 0 (C*P))
    (hd : 0 ≤ d) (heq : ∀ t : p₀.I, p₀.scale t = TimeChange.freq f p₀.T g t)
    (hm : 1 ≤ m) (hu : Gsqg.Plane.RealStrip.SlowResult.Result F a l K₀ v χ bstar U u)
    (hC : 1 ≤ H) (hf : 1 ≤ H*f) (hf' : f ≤ U₀) (hV : 0 ≤ V)
    (hz : ContinuousOn z (Icc (clock p₀.T v d) 0))
    (ha : StripWaveAssembly.SourceReady (clock p₀.T v d) S (q l) (nextScale l)
      f Λ U₀ C₅ V N (epsilon l) (TimeChange.freq f p₀.T g ∘ physical d p₀.T v) z v₀ Z)
    (hZ : StripWaveTail.Estimate (nextScale l) f N Z)
    (hn : C₅ + Λ + 2 ≤ (n₆:ℝ)) :
    let p := parameters hc hw h
    Clocks p (epsilon l) K
      (fun t => shear d p₀.T v b t - shear d p₀.T v bstar t) (shear d p₀.T v bstar) ∧
    Inputs p (epsilon l) H (pairCost U₀ V) N
      (slowGraph F hm u (inverseClock p₀ d v)) (fundamental F z) (tail F (nextScale l) f Z) := by
  intro p
  obtain ⟨hcl,he⟩ := clocks hc hw h hP hH hv hs hb
  obtain ⟨ht,hf₀⟩ := physical_frequency hc hd h.time.le heq
  have hi := inputs (p := p) hm hu (inverseClock p₀ d v) ht hC hf hf₀ hz ha hZ hn
    hcl.start h.time.le rfl rfl le_rfl he
  have hx : pairCost f V ≤ pairCost U₀ V := by
    unfold pairCost
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hf'
        (by norm_num))) (by norm_num)) (by positivity)
  exact ⟨hcl,hi.slow₀,hi.slow₁,Size.mono hi.pair₀ hx,Size.mono hi.pair₁ hx,hi.tail₀,hi.tail₁⟩

end SameSolution

section Datum

open StripTimes (q nextScale epsilon)
open FirstScale (growth)
open StripWave (terminal)
open MovingFrame (Frame Mat)
open TimeChange (Data Estimates Late speed transverse longitudinal freq clock physical)

variable {p₀ : SlowStrip.Scales} {α c C τ lo hi d l f S K ω : ℝ} {n₆ n₇ m : ℕ}
    {M₀ : ℝ → Mat} {Y : Frame p₀.T M₀} {b : ℝ → ℝ}
    {P a K₀ C₀ V D W₀ R Λ U₀ C₅ H : ℝ}
    {U : p₀.I → Class α D C₀ (D/(100*W₀)) R}
    {u : p₀.Fourier (VerticalJet.domain F.ε) m}
    {z : ℝ → J F} {v₀ : J F}
    {Z : ℕ → ℤ → VerticalJet.Jet (both F) 2}

set_option maxHeartbeats 950000 in
/-- Use (H2), the estimates of Lemma 5.2, the slow solution of Lemma
5.5 and the coefficients from the wave assembly on the same datum.
The only scale budgets here are proved in numbers and budgets. -/
theorem physical_estimates
    (hM : ContinuousOn M₀ p₀.I) (hdata : Data p₀.T P c C τ l (nextScale l) (q l) Y b)
    (hest : Estimates p₀.T P α c C τ l (q l) S lo hi f Y b) (hc : 0 < c)
    (hd : d ∈ Ioo (p₀.T-τ*l^40/P) p₀.T)
    (hclock : Late d p₀.T α C l (q l) S f Y.g b (transverse Y) (speed α (q l*P) p₀.T Y.g))
    (hw : StripLinearSplit.Weights (q l) ((nextScale l)^40)⁻¹ S (growth f (nextScale l))
      (terminal (nextScale l)) ω (tiny (nextScale l)) n₆ n₇)
    (h : Numbers α C l f S K ω n₇)
    (heq : ∀ t : p₀.I, p₀.scale t = freq f p₀.T Y.g t)
    (hm : 1 ≤ m) (hu : Gsqg.Plane.RealStrip.SlowResult.Result F a l K₀
      (speed α (q l*P) p₀.T Y.g) (longitudinal Y) (transverse Y) U u)
    (hC : 1 ≤ H) (hf : 1 ≤ H*f) (hf' : f ≤ U₀) (hV : 0 ≤ V)
    (hz : ContinuousOn z (Icc (clock p₀.T (speed α (q l*P) p₀.T Y.g) d) 0))
    (ha : StripWaveAssembly.SourceReady (clock p₀.T (speed α (q l*P) p₀.T Y.g) d)
      S (q l) (nextScale l) f Λ U₀ C₅ V N (epsilon l)
      (freq f p₀.T Y.g ∘ physical d p₀.T (speed α (q l*P) p₀.T Y.g)) z v₀ Z)
    (hZ : StripWaveTail.Estimate (nextScale l) f N Z)
    (hn : C₅ + Λ + 2 ≤ (n₆:ℝ)) :
    let v := speed α (q l*P) p₀.T Y.g
    let β := shear d p₀.T v (transverse Y)
    let r := parameters hclock hw h
    Clocks r (epsilon l) K (fun t => shear d p₀.T v b t - β t) β ∧
    Inputs r (epsilon l) H (pairCost U₀ V) N
      (slowGraph F hm u (inverseClock p₀ d v)) (fundamental F z) (tail F (nextScale l) f Z) ∧
    ∀ t ∈ Icc r.a 0, |β t| ≤ K := by
  intro v β r
  obtain ⟨hv,hb,_⟩ := Gsqg.SlowResult.clock hM p₀.time_pos hest (lam₀ := p₀.scale)
    (fun t ht => heq ⟨t,ht⟩)
  have hp := zero_lt_one.trans_le hdata.scale
  have hd' : 0 ≤ d := (sub_nonneg.mpr hdata.window).trans hd.1.le
  have hi : Icc d p₀.T ⊆ p₀.I := Icc_subset_Icc hd' le_rfl
  have hs (t : ℝ) (ht : t ∈ Icc d p₀.T) : transverse Y t ∈ Icc 0 (C*P) := by
    obtain ⟨h₁,h₂⟩ := (hdata.h2.restrict hd.1.le).shear _ ht
    exact ⟨(mul_pos hc hp).le.trans h₁,h₂⟩
  obtain ⟨hr,hg⟩ := same_solution hclock hw h hdata.scale hdata.height
    (hv.mono hi) (hb.mono hi) hs hd' heq hm hu hC hf hf' hV hz ha hZ hn
  have hβ := (from_clock hclock (hv.mono hi) (hb.mono hi) hs h.time.le).2.2.2.1
  exact ⟨hr,hg,fun t ht => (hβ t ht).trans (h.old P hdata.scale hdata.height)⟩

set_option maxHeartbeats 950000 in
/-- The ordinary contraction estimates on the real space. -/
theorem physical_delivery
    (hM : ContinuousOn M₀ p₀.I) (hdata : Data p₀.T P c C τ l (nextScale l) (q l) Y b)
    (hest : Estimates p₀.T P α c C τ l (q l) S lo hi f Y b) (hc : 0 < c)
    (hd : d ∈ Ioo (p₀.T-τ*l^40/P) p₀.T)
    (hclock : Late d p₀.T α C l (q l) S f Y.g b (transverse Y) (speed α (q l*P) p₀.T Y.g))
    (hw : StripLinearSplit.Weights (q l) ((nextScale l)^40)⁻¹ S (growth f (nextScale l))
      (terminal (nextScale l)) ω (tiny (nextScale l)) n₆ n₇)
    (h : Numbers α C l f S K ω n₇)
    (heq : ∀ t : p₀.I, p₀.scale t = freq f p₀.T Y.g t)
    (hm : 1 ≤ m) (hu : Gsqg.Plane.RealStrip.SlowResult.Result F a l K₀
      (speed α (q l*P) p₀.T Y.g) (longitudinal Y) (transverse Y) U u)
    (hC : 1 ≤ H) (hf : 1 ≤ H*f) (hf' : f ≤ U₀) (hV : 0 ≤ V)
    (hz : ContinuousOn z (Icc (clock p₀.T (speed α (q l*P) p₀.T Y.g) d) 0))
    (ha : StripWaveAssembly.SourceReady (clock p₀.T (speed α (q l*P) p₀.T Y.g) d)
      S (q l) (nextScale l) f Λ U₀ C₅ V N (epsilon l)
      (freq f p₀.T Y.g ∘ physical d p₀.T (speed α (q l*P) p₀.T Y.g)) z v₀ Z)
    (hZ : StripWaveTail.Estimate (nextScale l) f N Z)
    (hn : C₅ + Λ + 2 ≤ (n₆:ℝ))
    (hbud : Budget F (nextScale l) (q l) (epsilon l) K H (pairCost U₀ V) N) :
    let v := speed α (q l*P) p₀.T Y.g
    let β := shear d p₀.T v (transverse Y)
    Delivery (parameters hclock hw h) (fun t => shear d p₀.T v b t - β t) β
      (slowGraph F hm u (inverseClock p₀ d v)) (fundamental F z) (tail F (nextScale l) f Z) := by
  intro v β
  obtain ⟨hr,hg,_⟩ := physical_estimates hM hdata hest hc hd hclock hw h heq hm hu
    hC hf hf' hV hz ha hZ hn
  exact delivery hr hg hbud

end Datum

end Gsqg.Plane.RealStrip.SourceShearWindows
