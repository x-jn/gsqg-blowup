module

public import Gsqg.SourceTailPotential
public import Gsqg.LateSourceScale
public import Gsqg.LateSourceSymmetry

@[expose] public section

/-!
# Initial source estimates for the two wave residuals

On each time slice r₃ and r₅ have the same cutoff, moving frequency
and scale ratio. Their frozen terms sum to the unprojected potential
of the physical tail equation. Both representatives are jointly
measurable on the common slab before applying the signed selector.
-/

noncomputable section
namespace Gsqg.SourceTailInitial

open Filter Set MeasureTheory
open scoped Gsqg.GraphFront
open Weighted (Front both)
open Mixed (mixed assemble)
open LateSpace (Params)
open LateSourceScale (Initial)
open LateSourceParts (Joint value wave_residual)
open SourceCutoffPrice (Matching Reserve)
open SourceTailPotential (Absolute linear field)
open SourceTailSynthesis (increment)
open VerticalJet (coordCLM)
open StarProduct (synth)
open SourceTail (J)
open StripWave (mu)
open StripWaveTail (coeff)
open WaveAssembly (seed)

set_option maxRecDepth 8000
set_option maxHeartbeats 900000

variable {F : Front} {α l d L f N G K s : ℝ} {ha : 0 < α} {h1 : α < 1}
  {he : F.ε ≤ 1/10} {hl : 0 ≤ f}
  {g : WaveCone.Frozen F ha h1 f (mu L) K G (WaveAssembly.pair F ha h1 f)}
  {p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)}
  {P : Params} {κ : ℝ → ℝ} {z : ℝ → J F 1} {hd : 8 ≤ d}

/-- Explicit coefficients of the two parts of r₃. -/
def moving (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ → ℝ)
    (L f : ℝ) (Z : ℕ → ℤ → J F 2) (s k : ℝ) : J F 1 :=
  SlowSymbol.symbol ha h1 hd F 1 (κ s * k) (StripWaveAssembly.mode L f Z s k)

def frozen (p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)) (s : ℝ) :=
  assemble 0 (linear ha h1 F f (StripWaveEquation.trace p s))

def output (b : ℝ → J F 1) (x : ℝ) (y : both F) : ℂ :=
  coordCLM (both F) 1 0 y (synth mixed b x)

def third (hd : 8 ≤ d) (κ : ℝ → ℝ)
    (p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)) (P : Params) : LateSourceScale.Field F P :=
  fun t x y => output (moving ha h1 hd κ L f (coeff p) t) x y -
    (f / κ t) • output (frozen p t) x y

def fifth (κ : ℝ → ℝ)
    (p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)) (P : Params)
    (U : LateSourceScale.Field F P) : LateSourceScale.Field F P :=
  fun t x y => U t x y - (f / κ t) • output (assemble 0 (StripWaveEquation.nonlinear p t)) x y

theorem moving_eq (p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0))
    (hd : 8 ≤ d) (κ : ℝ → ℝ) (s : ℝ) :
    moving ha h1 hd κ L f (coeff p) s =
      assemble 0 (fun k : ℤ => SlowSymbol.symbol ha h1 hd F 1 (κ s * k)
        (StripWaveEquation.trace p s k)) := by
  funext k
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hk
    simp only [Mixed.integers_apply,moving,StripWaveAssembly.mode,StripWave.waveMode,
      Mixed.assemble_int]
    rfl
  simp [moving,StripWaveAssembly.mode,StripWave.waveMode,assemble,hk]

theorem third_eq (p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0))
    (hd : 8 ≤ d) (κ : ℝ → ℝ) (s : ℝ) :
    (fun k => SourceTailWindows.mixed (SourceTail.third ha h1 F hd κ L f (coeff p)) k s) =
      Mixed.nonzero (moving ha h1 hd κ L f (coeff p) s - (f / κ s) • frozen p s) := by
  funext k
  rw [SourceTailRegular.mixed_third]
  by_cases hk : k = 0
  · rw [ite_eq_left hk,hk,Mixed.nonzero_zero]
  rw [ite_eq_right hk,Mixed.nonzero_apply _ hk,Pi.sub_apply,Pi.smul_apply]
  by_cases hi : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hi
    simp only [Mixed.integers_apply,frozen,linear,moving,SourceTail.ratioError,
      StripWaveAssembly.mode,StripWave.waveMode,Mixed.assemble_int]
    rfl
  simp [moving,frozen,StripWaveAssembly.mode,StripWave.waveMode,assemble,hi,SourceTail.ratioError]

theorem integrable_moving (h : StripWaveAssembly.Frozen p N) (hL : 1 ≤ L)
    (hd : 8 ≤ d) (hs : s ≤ 0) (hκ : 0 < κ s) :
    Integrable (moving ha h1 hd κ L f (coeff p) s) mixed := by
  obtain ⟨A,_,hA⟩ := LateSymbolLimit.wave_bound ha h1 hd F hκ
  rw [moving_eq]
  refine Mixed.integrable_assemble_iff.mpr ⟨integrable_zero ..,?_⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((SourceTailPotential.trace_summable h hL hs).mul_left A)
  intro k
  by_cases hk : k = 0
  · have h₀ : StripWaveEquation.trace p s 0 = 0 := by
      have hz := h.tail.major.zero s
      unfold StripWave.waveMode at hz
      rw [← Int.cast_zero,Mixed.assemble_int] at hz
      rw [StripWaveEquation.trace,hz,map_zero]
    rw [hk,h₀,map_zero,norm_zero,mul_zero]
  exact hA _ _ le_rfl (SourceTail.nonzero_mode hk) _

theorem integrable_frozen (h : StripWaveAssembly.Frozen p N)
    (hL : 1 ≤ L) (hf : 0 < f) (hs : s ≤ 0) : Integrable (frozen p s) mixed :=
  Mixed.integrable_assemble_iff.mpr ⟨integrable_zero ..,
    SourceTailPotential.linear_summable h hL hf hs⟩

theorem initial {r : ℝ → ℤ → J F 1} {U : LateSourceScale.Field F P}
    (w : Reserve P l) (m : Matching P l f)
    (h : SourceTailWindows.Ready l P.T P.ω P.a f P.n₇ κ r)
    (hi : ∀ t : Icc P.a 0, Integrable (fun k => SourceTailWindows.mixed r k t) mixed)
    (hv : ∀ t : Icc P.a 0, ∀ x y,
      increment (fun k => SourceTailWindows.mixed r k t) x y = U t x y - U t 0 y) :
    Initial P κ U := by
  refine ⟨_,⟨?_,hi,hv⟩,wave_residual w m h⟩
  obtain ⟨_,_,_,hc⟩ := h
  exact LateSourceSymmetry.joint (p := P) (g := SourceTailWindows.mixed r)
    (fun t ht => (hi ⟨t,ht⟩).aestronglyMeasurable) (ae_of_all _ fun k => (hc k).1)

theorem third_initial (h : StripWaveAssembly.Frozen p N)
    (hL : 1 ≤ L) (hf : 0 < f) (hκ : ∀ t ∈ Icc P.a 0, 0 < κ t)
    (w : Reserve P l) (m : Matching P l f)
    (r : SourceTailWindows.Ready l P.T P.ω P.a f P.n₇ κ
      (SourceTail.third ha h1 F hd κ L f (coeff p))) :
    Initial P κ (third hd κ p P) := by
  have hi (t : Icc P.a 0) := (integrable_moving h hL hd t.property.2 (hκ t t.property)).sub
    ((integrable_frozen h hL hf t.property.2).smul (f/κ t))
  refine initial w m r ?_ ?_
  · intro t
    rw [third_eq]
    exact (hi t).indicator ((measurableSet_singleton (0:ℝ)).compl)
  intro t x y
  have hm := integrable_moving h hL hd t.property.2 (hκ t t.property)
  have hb := (integrable_frozen h hL hf t.property.2).smul (f/κ t)
  rw [third_eq,increment,SourceTailSynthesis.synth_nonzero _ (hi t),
    SourceTailSynthesis.synth_nonzero _ (hi t),BackgroundRemainder.synth_sub hm hb,
    BackgroundRemainder.synth_sub hm hb,SourceTailSynthesis.synth_real,SourceTailSynthesis.synth_real]
  simp only [map_sub,ContinuousLinearMap.map_smul_of_tower,third,output]
  abel

theorem fifth_initial (h : StripWaveAssembly.Frozen p N)
    (hreg : SourceTailWindows.Regular ha h1 F he d κ L f (coeff p) (seed g 2) z (Icc P.a 0))
    (w : Reserve P l) (m : Matching P l f)
    (r : SourceTailWindows.Ready l P.T P.ω P.a f P.n₇ κ
      (SourceTail.fifth ha h1 F he d κ L f (coeff p) (seed g 2) z))
    (A : Icc P.a 0 → GraphLinear.Data (both F))
    (hp : ∀ t, (A t).p = Weighted.p F)
    (hc : ∀ t, (A t).c = HeatKernel.coefficient (A t).α)
    (hα : ∀ t, (A t).α = α) (hL : ∀ t, (A t).L = κ t)
    (hχ : ∀ t, (A t).χ = fun r => GevreyBump.ρ (r/d))
    (v : ∀ t, GraphLinearJet.space mixed (A t).L (both F))
    (hv : ∀ t, ∀ᵐ k ∂mixed,
      (v t).val k = WaveVarying.modes z t k + StripWaveAssembly.mode L f (coeff p) t k) :
    Initial P κ (fifth κ p P (fun t => SourceCoupling.Q (A t) (v t))) := by
  refine initial w m r ?_ ?_
  · intro t
    obtain ⟨hb,c,hc',heq⟩ := SourceTailSynthesis.fifth (A t) (hp t) (hc t) h hreg t.property
      (hα t) (hL t) (hχ t) (hv t)
    rw [heq]
    exact (hc'.1.sub (hb.smul (f/κ t))).indicator ((measurableSet_singleton (0:ℝ)).compl)
  intro t x y
  rw [SourceTailSynthesis.fifth_increment (A t) (hp t) (hc t) h hreg t.property
    (hα t) (hL t) (hχ t) (hv t)]
  simp only [fifth,output,increment,smul_sub]
  abel

/-- The two initial rows cancel exactly against the full frozen
potential, with the physical ratio outside the horizontal sum. -/
theorem combine (h : StripWaveAssembly.Frozen p N)
    (hL : 1 ≤ L) (hf : 0 < f) (hd : 8 ≤ d) (κ : ℝ → ℝ)
    (P : Params) (U : LateSourceScale.Field F P) (t : Icc P.a 0) (habs : Absolute p t)
    (x : ℝ) (y : both F) :
    third hd κ p P t x y + fifth κ p P U t x y =
      output (moving ha h1 hd κ L f (coeff p) t) x y + U t x y -
        (f/κ t) • field p t x y := by
  have hs := t.property.2
  have hi := integrable_frozen h hL hf hs
  have hb : Integrable (assemble 0 (StripWaveEquation.nonlinear p t)) mixed :=
    Mixed.integrable_assemble_iff.mpr ⟨integrable_zero ..,SourceTailPotential.nonlinear_summable h habs⟩
  have heq : assemble 0 (SourceTailPotential.symbol p t) =
      frozen p t + assemble 0 (StripWaveEquation.nonlinear p t) := by
    funext k
    by_cases hk : k ∈ range Mixed.integers
    · obtain ⟨i,rfl⟩ := hk
      simp only [frozen,SourceTailPotential.symbol,Mixed.integers_apply,Mixed.assemble_int,
        Pi.add_apply]
    simp [assemble,frozen,hk]
  rw [← SourceTailPotential.synth_symbol h hL hf hs habs x y,heq]
  simp only [third,fifth,output,synth,Pi.add_apply,smul_add]
  rw [integral_add (Push.integrable_phase (S := fun k => k) hi measurable_id x)
    (Push.integrable_phase (S := fun k => k) hb measurable_id x),map_add,smul_add]
  abel

open StripTimes (nextScale q epsilon)
open StripWave (terminal)
open FirstScale (duration growth)

def Paid (hd : 8 ≤ d) (κ : ℝ → ℝ)
    (p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0))
    (P : Params) (z : ℝ → J F 1) : Prop :=
  SourceTailWindows.Regular ha h1 F he d κ L f (coeff p) (seed g 2) z (Icc P.a 0) ∧
  Initial P κ (third hd κ p P) ∧
  ∀ A : Icc P.a 0 → GraphLinear.Data (both F),
    (∀ t, (A t).p = Weighted.p F) → (∀ t, (A t).c = HeatKernel.coefficient (A t).α) →
    (∀ t, (A t).α = α) → (∀ t, (A t).L = κ t) →
    (∀ t, (A t).χ = fun r => GevreyBump.ρ (r/d)) →
    ∀ v : ∀ t, GraphLinearJet.space mixed (A t).L (both F),
    (∀ t, ∀ᵐ k ∂mixed, (v t).val k =
      WaveVarying.modes z t k + StripWaveAssembly.mode L f (coeff p) t k) →
      Initial P κ (fifth κ p P (fun t => SourceCoupling.Q (A t) (v t)))

/-- The two rows at a common scale. The same threshold works for
all clocks, weights, frozen towers and moving first harmonics. -/
theorem paid {lo c₀ Λ V : ℝ} (ha : 0 < α) (h1 : α < 1) (F : Front) (he : F.ε ≤ 1/10)
    (hc₀ : 0 < c₀) (M : ℝ) (hlo : 0 < lo) (U : ℝ)
    (hN : 0 ≤ N) (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (n₆ : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∃ hd : 8 ≤ SourceCutoff.length α M l,
    ∀ {f : ℝ}, f ∈ Icc lo U →
    let L := nextScale l
    let T := duration c₀ f L
    ∀ {C a : ℝ} {κ B : ℝ → ℝ}, ∀ w : EvolutionPhysical.Slab a T (q l) Λ f κ B,
    C + Λ + 2 ≤ n₆ →
    ∀ {K G : ℝ} {hl : 0 ≤ f}
      {g : WaveCone.Frozen F ha h1 f (mu L) K G (WaveAssembly.pair F ha h1 f)}
      {p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)},
    StripWaveAssembly.Frozen p N →
    ∀ {z : ℝ → J F 1}, ContinuousOn z (Icc a 0) →
    StripWaveAssembly.SourceReady a T (q l) L f Λ U C V N (epsilon l) κ z (seed g 1) (coeff p) →
    ∀ {ω : ℝ} {n₇ : ℕ},
    ∀ prices : SourceCutoff.Prices l (mu L) T (growth f L) (terminal L) ω n₆ n₇,
    ∃ hL : 1 ≤ L, ∃ hT : 0 < T,
      Paid hd κ p (LateSpace.Params.physical w prices.weights hL hT) z := by
  have hn : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [SourceTailWindows.r₃_r₅ ha h1 F he hc₀ M hlo U hN hV hΛ n₆,
    SourceCutoffPrice.reserve,hn.eventually_ge_atTop 1] with l h r hL
  obtain ⟨hd,h⟩ := h
  refine ⟨hd,?_⟩
  intro f hf L T C a κ B w hD K G hl g p hp z hz source ω n₇ prices
  have hT : 0 < T := by
    have hf' := w.frequency
    have hp' : 0 < L := zero_lt_one.trans_le hL
    unfold T duration growth
    positivity
  have hκ : ∀ t ∈ Icc a 0, 0 < κ t := fun t ht =>
    w.frequency.trans_le (w.final ▸ w.anti ht (right_mem_Icc.mpr w.start_neg.le) ht.2)
  have m := SourceCutoffPrice.matching w prices hL hT
  have hr := r _ m.Q m.L
  obtain ⟨h₃,h₅,hreg,_⟩ := h hf w hD hp hz source prices
  exact ⟨hL,hT,hreg,third_initial hp hL w.frequency hκ hr m h₃,
    fifth_initial hp hreg hr m h₅⟩

/-- The parity statement concerns the complete frozen source,
before subtracting its horizontal constant at the moving clock. -/
def Symmetric (ha : 0 < α) (h1 : α < 1) (F : Front) (l f : ℝ) : Prop :=
  ∀ {he : F.ε ≤ 1/10} {hl : 0 ≤ f} {K G N : ℝ}
    {g : WaveCone.Frozen F ha h1 f (mu (nextScale l)) K G (WaveAssembly.pair F ha h1 f)}
    {p : WaveHigh.Series F he ha h1 f (mu (nextScale l)) hl (seed g 0)},
  StripWaveAssembly.Frozen p N → ∀ {s : ℝ}, s ≤ 0 → Absolute p s →
  ∀ x : ℝ, ∀ y ∈ both F,
    ((field p s x y).re : ℂ) = field p s x y ∧ field p s (-x) (-y) = field p s x y

theorem uniform {k r b a A ψ t U : ℝ}
    (S : UniformSelection.Selection ha h1 k r b a A ψ t U) :
    ∃ η > 0, ∃ hη : η ≤ ψ, ∀ F : Front, ∀ hF : F.ε ≤ η, ∀ hf : CriticalBand.Thin α F,
      ∀ᶠ l : ℝ in atTop,
        let f := (S.data F (hF.trans hη) hf).frequency (mu (nextScale l))
        Symmetric ha h1 F l f := by
  obtain ⟨η,hη,hη',h⟩ := StripWaveTail.strip S
  refine ⟨η,hη,hη',?_⟩
  intro F hF hf
  obtain ⟨_,_,_,_,_,_,_,hu⟩ := h F hF hf
  filter_upwards [hu] with l hs
  obtain ⟨_,_,_,hp,_,_,_,_,hb,_⟩ := hs
  intro f he hl K G N g p h s hs habs x y hy
  exact SourceTailPotential.real_even h hb hp hs habs x hy

/-- The fixed-scale interface for the outer parameter selection. -/
def Price (ha : 0 < α) (h1 : α < 1) (F : Front) (he : F.ε ≤ 1/10)
    (l c₀ M lo U N V Λ : ℝ) (n₆ : ℕ) : Prop :=
  ∃ hd : 8 ≤ SourceCutoff.length α M l,
    ∀ {f : ℝ}, f ∈ Icc lo U →
    let L := nextScale l
    let T := duration c₀ f L
    ∀ {C a : ℝ} {κ B : ℝ → ℝ}, ∀ w : EvolutionPhysical.Slab a T (q l) Λ f κ B,
    C + Λ + 2 ≤ n₆ →
    ∀ {K G : ℝ} {hl : 0 ≤ f}
      {g : WaveCone.Frozen F ha h1 f (mu L) K G (WaveAssembly.pair F ha h1 f)}
      {p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)},
    StripWaveAssembly.Frozen p N →
    ∀ {z : ℝ → J F 1}, ContinuousOn z (Icc a 0) →
    StripWaveAssembly.SourceReady a T (q l) L f Λ U C V N (epsilon l) κ z (seed g 1) (coeff p) →
    ∀ {ω : ℝ} {n₇ : ℕ},
    ∀ prices : SourceCutoff.Prices l (mu L) T (growth f L) (terminal L) ω n₆ n₇,
    ∃ hL : 1 ≤ L, ∃ hT : 0 < T,
      Paid hd κ p (LateSpace.Params.physical w prices.weights hL hT) z

theorem prices {lo c₀ Λ V : ℝ} (ha : 0 < α) (h1 : α < 1) (F : Front) (he : F.ε ≤ 1/10)
    (hc₀ : 0 < c₀) (M : ℝ) (hlo : 0 < lo) (U : ℝ)
    (hN : 0 ≤ N) (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (n₆ : ℕ) :
    ∀ᶠ l : ℝ in atTop, Price ha h1 F he l c₀ M lo U N V Λ n₆ :=
  paid ha h1 F he hc₀ M hlo U hN hV hΛ n₆

end Gsqg.SourceTailInitial
