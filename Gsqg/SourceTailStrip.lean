module

public import Gsqg.SourceTailRegular
public import Gsqg.SourceCutoffPrice
public import Gsqg.ComparisonWaves

@[expose] public section

/-!
# Physical wave residuals at the selected frequency

The small thickness, normalization bounds and growth exponents are
chosen before the outer clock. For each admissible clock the frozen
tower and the moving first harmonic used to build the two sources
are the very ones selected in the comparison construction.
-/
noncomputable section
namespace Gsqg.SourceTailStrip

open Set Filter
open scoped Gsqg.GraphFront
open Weighted (Front)
open StripTimes (nextScale q exponent epsilon)
open StripWave (mu terminal)
open StripWaveTail (coeff)
open WaveAssembly (seed)
open FirstScale (duration growth)
open SourceTailWindows (Ready mixed)
open SourceTail (third fifth J)
open SourceCutoff (length Prices)
open SourceCutoffPrice (Matching)

set_option maxRecDepth 10000
set_option maxHeartbeats 900000

variable {α U M l c₀ f D V N c C τ : ℝ} {F : Front} {he : F.ε ≤ 1/10}
    {n₆ n₇ : ℕ} {ha : 0 < α} {h1 : α < 1}

def Pair (P : LateSpace.Params) (l f : ℝ) (κ : ℝ → ℝ) (x y : ℝ → ℤ → J F 1) : Prop :=
  Matching P l f ∧
  Ready l P.T P.ω P.a f P.n₇ κ x ∧ LateSelection.Regular P (mixed x) ∧
  Ready l P.T P.ω P.a f P.n₇ κ y ∧ LateSelection.Regular P (mixed y)

/-- Fix the strip scale before choosing the outer flow, its physical
slab or the vertical prices. No second choice of tower is made. -/
def AtScale (ha : 0 < α) (h1 : α < 1) (F : Front) (he : F.ε ≤ 1/10)
    (l c₀ f U D V N M : ℝ) (n₆ : ℕ) : Prop :=
  let L := nextScale l
  let T := duration c₀ f L
  let Λ := 2 * exponent α + 3
  ∃ hd : 8 ≤ length α M l, ∃ hL : 1 ≤ L, ∃ hT : 0 < T,
  ∀ w : WaveTrace.Strip T (q l) Λ f,
  ∀ {K G : ℝ} {hl : 0 ≤ f}
    {g : WaveCone.Frozen F ha h1 f (mu L) K G (WaveAssembly.pair F ha h1 f)}
    {p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)},
  StripWaveAssembly.Frozen p N →
  ∀ {z : ℝ → J F 1}, EarlyModes.Positive g D w z →
  StripWaveAssembly.SourceReady w.start T (q l) L f Λ U D V N (epsilon l)
    w.κ z (seed g 1) (coeff p) →
  ∀ {ω : ℝ} {n₇ : ℕ},
  ∀ prices : Prices l (mu L) T (growth f L) (terminal L) ω n₆ n₇,
    Pair (LateSpace.Params.physical w.data prices.weights hL hT) l f w.κ
      (third ha h1 F hd w.κ L f (coeff p))
      (fifth ha h1 F he (length α M l) w.κ L f (coeff p) (seed g 2) z)

theorem eventual {lo : ℝ} (ha : 0 < α) (h1 : α < 1) (F : Front) (he : F.ε ≤ 1/10)
    (hc₀ : 0 < c₀) (M : ℝ) (hlo : 0 < lo) (U : ℝ) (hN : 0 ≤ N) (hV : 0 ≤ V)
    (hn : D + (2 * exponent α + 3) + 2 ≤ n₆) :
    ∀ᶠ l : ℝ in atTop, ∀ {f : ℝ}, f ∈ Icc lo U →
    ∀ {H R : ℝ} {A : ℕ → ℝ}, StripWaveTail.Selected F he ha h1 (nextScale l) f H R A →
    AtScale ha h1 F he l c₀ f U D V N M n₆ := by
  have hΛ : 0 ≤ 2 * exponent α + 3 := by unfold exponent; positivity
  filter_upwards [SourceTailRegular.signed ha h1 F he hc₀ M hlo U hN hV hΛ n₆] with l h
  obtain ⟨hd,hs⟩ := h
  intro f hf H R A b
  unfold AtScale
  intro L T Λ
  have hT : 0 < T := by
    have hf' := hlo.trans_le hf.1
    have hL : 0 < L := zero_lt_one.trans_le b.1
    unfold T duration growth
    positivity
  refine ⟨hd,b.1,hT,?_⟩
  intro w K G hl g p hp z hz hr ω n₇ prices
  obtain ⟨_,_,_,_,_,hg⟩ := hz
  obtain ⟨_,hout⟩ := hs hf b w.data hn hp hg hr prices
  exact ⟨SourceCutoffPrice.matching w.data prices b.1 hT,hout⟩

/-- The frequency supplied by the spectral branch works at once
for the two residuals and the original wave selection. -/
theorem uniform {k r b a A ψ t : ℝ}
    (S : UniformSelection.Selection ha h1 k r b a A ψ t U) :
    ∃ η > 0, ∃ hη : η ≤ ψ, ∀ F : Front, ∀ hF : F.ε ≤ η, ∀ hf : CriticalBand.Thin α F,
    ∃ he : F.ε ≤ 1/10, ∃ V N : ℝ, 0 < V ∧ 0 ≤ N ∧
      ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ c > (0:ℝ), ∀ C ≥ (1:ℝ), ∀ τ > (0:ℝ), ∃ D ≥ (0:ℝ),
      ∀ M : ℝ, ∀ n₆ : ℕ, D + (2 * exponent α + 3) + 2 ≤ n₆ →
        ∀ᶠ l : ℝ in atTop,
          let f := (S.data F (hF.trans hη) hf).frequency (mu (nextScale l))
          EarlyModes.Regular ha h1 F (nextScale l) f ∧
          StripWaveAssembly.AtScale ha h1 F he l c₀ f c C τ U D V N ∧
          AtScale ha h1 F he l c₀ f U D V N M n₆ := by
  obtain ⟨δ,hδ,hδ',hreg⟩ := ComparisonWaves.uniform S
  obtain ⟨η,hη,_,hw⟩ := StripWaveTail.strip S
  refine ⟨min δ η,lt_min hδ hη,(min_le_left _ _).trans hδ',?_⟩
  intro F hF hf
  obtain ⟨hF₁,hF₂⟩ := le_min_iff.mp hF
  obtain ⟨he,V,N,hV,hN,h⟩ := hreg F hF₁ hf
  obtain ⟨_,_,_,_,_,_,_,hs⟩ := hw F hF₂ hf
  refine ⟨he,V,N,hV,hN,?_⟩
  intro c₀ hc₀ c hc C hC τ hτ
  obtain ⟨D,hD,hd⟩ := h c₀ hc₀ c hc C hC τ hτ
  refine ⟨D,hD,?_⟩
  intro M n₆ hn
  have hlo : 0 < 3/4*t := mul_pos (by norm_num) S.lower
  filter_upwards [hd,hs,eventual ha h1 F he hc₀.1 M hlo U hN hV.le hn] with l h₁ h₂ h₃
  obtain ⟨⟨hl,hu⟩,_,hb⟩ := h₂
  exact ⟨h₁.1,h₁.2,h₃ ⟨(mul_le_mul_of_nonneg_left (S.span F hf).1
    (by norm_num : (0:ℝ) ≤ 3/4)).trans hl, hu.le.trans (S.span F hf).2⟩ hb⟩

section Physical

open StripSpace StripSpace.Parameters StripSource StripMap FirstStretch MovingFrame
  Outer EarlyUniform Scales
open ComparisonClock (Clock)
open ComparisonWaves (Waves)
open EarlyModes (strip)

variable {d : Parameters} {lo hi : ℝ}
  {v : Family d.enlarge (time (d.L 0))}
  {hα : 0 < d.α} {h₁ : d.α < 1} {hd : StripData.Conclusions d.enlarge}
  {n : ℕ} {s : Stage (a := d) v hα h₁ hd c C τ n}
  {b : Clock s c₀ lo hi f}

/-- Every admissible physical choice uses a single cutoff and the
same prices, uniformly over the enlarged outer family. -/
theorem realize (w : Waves F he b U D V N)
    (hs : AtScale hα h₁ F he (L (d.L 0) n) c₀ f U D V N M n₆) :
    let l := L (d.L 0) n
    let L' := L (d.L 0) (n+1)
    let T := duration c₀ f L'
    ∃ hd' : 8 ≤ length d.α M l, ∃ hL : 1 ≤ L', ∃ hT : 0 < T,
    ∀ {ω : ℝ} {n₇ : ℕ},
    ∀ prices : Prices l (mu L') T (growth f L') (terminal L') ω n₆ n₇,
    ∀ x : d.enlarge.space,
      let u := strip b w.large w.coeff_pos w.lower x
      Pair (LateSpace.Params.physical u.data prices.weights hL hT) l f u.κ
        (third hα h₁ F hd' u.κ L' f (coeff w.tower))
        (fifth hα h₁ F he (length d.α M l) u.κ L' f (coeff w.tower) (seed w.g 2) (w.z x)) := by
  obtain ⟨hd',hL,hT,h⟩ := hs
  intro l L' T
  exact ⟨hd',hL,hT,fun prices x => h _ w.frozen (w.mode x) (w.ready x) prices⟩

end Physical

end Gsqg.SourceTailStrip
