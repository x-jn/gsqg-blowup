module

public import Gsqg.SourceCouplingInputs

@[expose] public section

/-!
# From the slow Fourier solution to the strip source inputs

Lift the density of the actual slow graph to the mixed frequency
measure with zero coefficients at every integer. This preserves
synthesis and charges the frequency moment entirely to Lemma 5.5.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront

namespace Gsqg.SourceCouplingSlow
open Weighted (Front both)
open VerticalJet (Jet domain)
open SourceCouplingInputs (FieldPath Slice Stage Regular)
open SourceShearWindows (slowMap slowGraph inverseClock parameters Numbers)
open StripTimes (epsilon q nextScale)
open StripWaveAssembly (mass SourceReady)
open LateSpace (Params)
open SlowStrip (Scales)
open SlowStrip.Scales (Symbol)
open Mixed (mixed ofDensity)
open StarProduct (synth)

set_option maxHeartbeats 550000
set_option maxRecDepth 5000

variable {p₀ : Scales} {F : Front} {m : ℕ} {p : Params}
    {α d l K C₀ M₀ D R S f H lo Λ U V N C C₅ : ℝ}
    {ν χ β lam : ℝ → ℝ}
    {V₀ : p₀.I → StripProjection.Class α D C₀ (D/(100*M₀)) R}
    {u : p₀.Fourier (domain F.ε) m}
    {τ : ℝ → p₀.I} {v : Slice F} {z : ℝ → Slice F}
    {Z : ℕ → ℤ → Jet (both F) 2}

/-- The two integer atoms of the linear wave are inserted separately. -/
def path (F : Front) (hm : 1 ≤ m) (u : p₀.Fourier (domain F.ε) m)
    (τ : ℝ → p₀.I) : FieldPath F :=
  fun t => ofDensity fun k => slowMap F hm (Symbol.raw u k (τ t))

theorem path_int (hm : 1 ≤ m) (t : ℝ) (k : ℤ) : path F hm u τ t k = 0 :=
  Mixed.ofDensity_int _ k

theorem path_eq (hm : 1 ≤ m) (τ : ℝ → p₀.I) (t : ℝ) :
    synth mixed (path F hm u τ t) = slowGraph F hm u τ t := by
  have hi := (slowMap F hm).integrable_comp (SlowSynthesis.raw_integrable u (τ t))
  funext x
  unfold SourceShearWindows.slowGraph synth
  rw [← Mixed.integral_ofDensity (Push.integrable_phase (S := fun k => k) hi measurable_id x)]
  apply integral_congr_ae
  filter_upwards with k
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨n,rfl⟩ := hk
    simp only [Mixed.integers_apply,path_int,Mixed.ofDensity_int,smul_zero]
  simp [path,Mixed.ofDensity,Mixed.assemble,hk]

theorem regular (hm : 1 ≤ m) (u : p₀.Fourier (domain F.ε) m)
    (ht : ContinuousOn τ (Icc p.a 0)) : Regular p (path F hm u τ) := by
  constructor
  · intro t _
    have hw : Continuous (fun k : ℝ => p₀.weight k (τ t)) :=
      by unfold Scales.weight Scales.exponent Scales.radius; fun_prop
    have hs : StronglyMeasurable (fun k => Symbol.raw u k (τ t)) :=
      (hw.inv₀ (fun _ => (p₀.weight_pos _ _).ne')).stronglyMeasurable.smul
        ((continuous_eval_const (τ t)).comp_stronglyMeasurable (Lp.stronglyMeasurable u))
    have he : path F hm u τ t = (range Mixed.integers)ᶜ.indicator
        (fun k => slowMap F hm (Symbol.raw u k (τ t))) := by
      funext k
      by_cases hk : k ∈ range Mixed.integers
      · obtain ⟨n,rfl⟩ := hk
        rw [Set.indicator_of_notMem (not_not.mpr (mem_range_self n))]
        exact path_int hm t n
      simp [path,Mixed.ofDensity,Mixed.assemble,hk]
    rw [he]
    exact ((slowMap F hm).continuous.comp_stronglyMeasurable hs).indicator
      (countable_range Mixed.integers).measurableSet.compl
  · intro k
    by_cases hk : k ∈ range Mixed.integers
    · obtain ⟨n,rfl⟩ := hk
      simp only [Mixed.integers_apply,path_int]
      exact continuousOn_const
    have hw : Continuous (fun s : p₀.I => p₀.weight k s) :=
      by unfold Scales.weight Scales.exponent Scales.radius; fun_prop
    have hc : Continuous (fun s : p₀.I => Symbol.raw u k s) :=
      (hw.inv₀ (fun _ => (p₀.weight_pos _ _).ne')).smul (u k).continuous
    simp only [path,Mixed.ofDensity,Mixed.assemble,dite_eq_right hk]
    exact ((slowMap F hm).continuous.comp hc).comp_continuousOn ht

def loss (lo : ℝ) := 1 + lo⁻¹

theorem transfer (hl : 0 < lo) (hf : lo ≤ f) (hr : H ≤ f/16)
    {r κ : ℝ} (hk : f ≤ κ) (hn : 0 ≤ r) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (1+r)*(1+κ*r)*Real.exp (H*r)*a ≤
      loss lo * ((1+κ*r)^2 * Real.exp (f/16*r) * b) := by
  have hp := hl.trans_le (hf.trans hk)
  have hD : 1 ≤ loss lo := le_add_of_nonneg_right (by positivity)
  have hκ : 1 ≤ loss lo * κ :=
    (inv_mul_cancel₀ hl.ne').symm.trans_le
      (mul_le_mul (le_add_of_nonneg_left zero_le_one) (hf.trans hk) hl.le
        (zero_le_one.trans hD))
  have hu : 1+r ≤ loss lo * (1+κ*r) := by
    rw [mul_add,mul_one,← mul_assoc]
    exact add_le_add hD (le_mul_of_one_le_left hn hκ)
  have hv := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr hn)
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hu (by positivity))
    hv (Real.exp_pos _).le (by have := zero_le_one.trans hD; positivity))
    hab ha (by have := zero_le_one.trans hD; positivity)).trans_eq ?_
  ring

theorem cost (hm : 1 ≤ m) (hu : SlowResult.Result F d l K ν χ β V₀ u)
    (hl : 0 < lo) (hf : lo ≤ f) (hf' : p₀.scale p₀.T = f)
    (hk : ∀ t ∈ Icc p.a 0, lam t = p₀.scale (τ t))
    (hs : ∀ t ∈ Icc p.a 0, f ≤ lam t) (hr : p.R ≤ f/16) :
    mass (Icc p.a 0) lam p.ρ (fun _ => 1) (path F hm u τ) ≤
      ENNReal.ofReal (loss lo * epsilon l ^ 3) := by
  have hM : 0 ≤ loss lo := by unfold loss; positivity
  have hmap (a) : ‖slowMap F hm a‖ ≤ ‖a‖ := by
    change ‖GraphFront.lower F hm ((SlowProjection.front F m).symm a)‖ ≤ _
    rw [GraphInitial.lower_norm]
    exact (GraphInitial.size_le hm _).trans_eq ((SlowProjection.front F m).symm.norm_map a)
  rw [mass,Mixed.lintegral_mixed]
  have hz : (⨆ _ ∈ Icc p.a 0, (0:ℝ≥0∞)) = 0 :=
    le_antisymm (iSup_le fun _ => iSup_le fun _ => le_rfl) bot_le
  simp only [path_int,norm_zero,mul_zero,ENNReal.ofReal_zero,hz,tsum_zero,add_zero,div_one]
  rw [ENNReal.ofReal_mul hM]
  refine le_trans ?_ (mul_le_mul_right (hu.late univ) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  have he : ∀ᵐ k : ℝ, k ∉ range Mixed.integers :=
    (countable_range Mixed.integers).ae_notMem volume
  filter_upwards [he] with k hmem
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun t => iSup_le fun ht =>
    le_iSup_of_le (τ t) (le_iSup_of_le (mem_univ _) ?_)
  have hr' := (p.radius _ ⟨p.ha.1.trans ht.1,ht.2⟩).2.trans hr
  simp only [path,Mixed.ofDensity,Mixed.assemble,dite_eq_right hmem,hf',
    ← hk t ht,← ENNReal.ofReal_mul hM]
  exact ENNReal.ofReal_le_ofReal
    (transfer hl hf hr' (hs t ht) (abs_nonneg _) (norm_nonneg _) (hmap _))

theorem stage (hm : 1 ≤ m) (hu : SlowResult.Result F d l K ν χ β V₀ u)
    (hl : 0 < lo) (hf : lo ≤ f) (hf' : p₀.scale p₀.T = f)
    (ht : ContinuousOn τ (Icc p.a 0))
    (hk : ∀ t ∈ Icc p.a 0, lam t = p₀.scale (τ t))
    (hs : ∀ t ∈ Icc p.a 0, f ≤ lam t) (hr : p.R ≤ f/16)
    (hz : ContinuousOn z (Icc p.a 0))
    (hZ : StripWaveTail.Estimate p.L f N Z)
    (hw : SourceReady p.a p.T p.Q p.L f Λ U C₅ V N (epsilon l) lam z v Z)
    (hn : C₅ + Λ + 2 ≤ (p.n₆:ℝ)) (hg : p.h = FirstScale.growth f p.L)
    (ha : p.ρ = StripLinearHigh.analytic p.Q p.T f) :
    Stage p lam (path F hm u τ) z Z v f (loss lo) U V C₅ N Λ l :=
  ⟨regular hm u ht,cost hm hu hl hf hf' hk hs hr,hz,hZ,hw,hn,hg,ha⟩

open TimeChange (Late clock physical freq)
open FirstScale (growth)
open StripWave (terminal)
open StripLinearLow (tiny)

variable {g b : ℝ → ℝ} {d₀ K₀ ω : ℝ} {n₆ n₇ : ℕ}

/-- The slow solution is read at the very same inverse clock that
defines the two varying coefficients of the wave. -/
theorem physical_stage
    (hc : Late d₀ p₀.T α C l (q l) S f g b β ν)
    (hw : StripLinearSplit.Weights (q l) ((nextScale l)^40)⁻¹ S (growth f (nextScale l))
      (terminal (nextScale l)) ω (tiny (nextScale l)) n₆ n₇)
    (h : Numbers α C l f S K₀ ω n₇)
    (hd : 0 ≤ d₀) (heq : ∀ t : p₀.I, p₀.scale t = freq f p₀.T g t)
    (hm : 1 ≤ m) (hu : SlowResult.Result F d l K ν χ β V₀ u)
    (hl : 0 < lo) (hf : lo ≤ f)
    (hz : ContinuousOn z (Icc (clock p₀.T ν d₀) 0))
    (hZ : StripWaveTail.Estimate (nextScale l) f N Z)
    (ha : SourceReady (clock p₀.T ν d₀) S (q l) (nextScale l)
      f Λ U C₅ V N (epsilon l) (freq f p₀.T g ∘ physical d₀ p₀.T ν) z v Z)
    (hn : C₅ + Λ + 2 ≤ (n₆:ℝ)) :
    Stage (parameters hc hw h) (freq f p₀.T g ∘ physical d₀ p₀.T ν)
      (path F hm u (inverseClock p₀ d₀ ν)) z Z v f (loss lo) U V C₅ N Λ l := by
  obtain ⟨ht,hs⟩ := SourceShearWindows.physical_frequency hc hd h.time.le heq
  have hfinal : p₀.scale p₀.T = f := by
    have h₀ := hc.coefficients.final
    rw [Function.comp_apply,hc.rescale.final] at h₀
    exact (heq ⟨_,p₀.time_pos.le,le_rfl⟩).trans h₀
  have hk (s : ℝ) (hx : s ∈ TimeChange.span d₀ p₀.T ν) :
      (freq f p₀.T g ∘ physical d₀ p₀.T ν) s = p₀.scale (inverseClock p₀ d₀ ν s) := by
    have hy := hc.rescale.back hx
    rw [heq,inverseClock,Scales.clamp,projIcc_of_mem _ (show
      physical d₀ p₀.T ν s ∈ p₀.I from ⟨hd.trans hy.1,hy.2⟩)]
    rfl
  exact stage hm hu hl hf hfinal ht hk
    (fun s hx => (hs s hx).trans_eq (hk s hx).symm) le_rfl hz hZ ha hn rfl rfl

end Gsqg.SourceCouplingSlow
