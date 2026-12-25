module

public import Gsqg.ComparisonAssignedWindows
public import Gsqg.SourceTailStrip
public import Gsqg.LateLeadingPiece
public import Gsqg.LateTailPiece

@[expose] public section

/-!
# A single scale for the late graph of an assigned strip

The rate selection precedes the front. Its frequency at the next
scale is used for the full tower, the two moving time windows, the
terminal comparison, both tail residuals and the mixed contraction.
The parameter in the enlarged outer space occurs only after the
scale is chosen. The derivative order may change the threshold.
-/

noncomputable section
open Set Filter
namespace Gsqg.ComparisonScaleSelection

open Weighted (Front)
open CriticalBand (Thin)
open CriticalWindow (critical)
open StripTimes (nextScale epsilon)
open StripWave (mu)
open ComparisonLateOn (Λ)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {α k r b a A ψ t U c C τ c₀ hi lo f l B R Z C' D V N M : ℝ}
  {F : Front} {ha : 0 < α} {hu : α < 1}
  {he : F.ε ≤ 1/10} {n₆ n₇ m : ℕ}

structure Data (ha : 0 < α) (hu : α < 1) (hf : Thin α F) (he : F.ε ≤ 1/10)
    (l f c₀ c C τ U D V N R Z C' lo B M : ℝ) (n₆ n₇ m : ℕ) : Prop where
  frequency : f ∈ Icc lo U
  regular : EarlyModes.Regular ha hu F (nextScale l) f
  wave : StripWaveAssembly.AtScale ha hu F he l c₀ f c C τ U D V N
  tail : SourceTailStrip.AtScale ha hu F he l c₀ f U D V N M n₆
  terminal : ComparisonTerminalAssembly.Local ha hu F m n₆ c₀ (Λ α) l f
  budget : ComparisonWindows.Budget l c₀ (1+U) D N n₆ n₇
  prepared : LateParameters.Prepared ha hu hf R l f Z C' (critical ha hu hf 0) lo c₀ (Λ α) B n₆ n₇
  correction : LateClock.Small l c₀ U (Λ α) n₆ n₇
  leading : LateLeadingPiece.Small l c₀ (Λ α) D U V
  tower : LateTailPiece.Ready ha hu F l f
  slow : epsilon l ^ 3 ≤ 1/128
  tail_bound : LateTailPiece.Small l c₀ U (Λ α) N

/-- The two large integer exponents are chosen after the wave cost
but independently of the order of the terminal norm. -/
structure Prices (α D : ℝ) (n₆ n₇ : ℕ) : Prop where
  mode : D + Λ α + 2 ≤ n₆
  energy : EvolutionEstimates.cost (EvolutionSelected.degree α (Λ α)) 1 ≤ n₆
  jet : StripLinearSplit.required α (Λ α) n₆ ≤ n₇

theorem prices (α D : ℝ) : ∃ n₆ n₇, Prices α D n₆ n₇ := by
  obtain ⟨n,hn⟩ := exists_nat_ge (D + Λ α + 2)
  let i := max n (EvolutionEstimates.cost (EvolutionSelected.degree α (Λ α)) 1)
  refine ⟨i,_,hn.trans (by exact_mod_cast show n ≤ i from le_max_left _ _),le_max_right _ _,le_rfl⟩

theorem uniform (S : UniformSelection.Selection ha hu k r b a A ψ t U) :
    ∃ η > 0, ∃ hη : η ≤ ψ, ∃ Z > 0, ∀ F : Front, ∀ hF : F.ε ≤ η, ∀ hf : Thin α F,
    ∃ C' ≥ 1, ∃ R > 0, ∃ he : F.ε ≤ 1/10, ∃ V N : ℝ, 0 < V ∧ 0 ≤ N ∧
      ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ c > (0:ℝ), ∀ C ≥ (1:ℝ), ∀ τ > (0:ℝ), ∃ D ≥ (0:ℝ),
      ∀ n₆ n₇ : ℕ, Prices α D n₆ n₇ → ∀ B ≥ (0:ℝ), ∀ M : ℝ, ∀ m : ℕ, 1 ≤ m →
        ∀ᶠ l : ℝ in atTop,
          let f := (S.data F (hF.trans hη) hf).frequency (mu (nextScale l))
          Data ha hu hf he l f c₀ c C τ U D V N R Z C' (3/4*t) B M n₆ n₇ m := by
  obtain ⟨d,hd,hd',Z,hZ,hp⟩ := LateParameters.prepare S
  obtain ⟨e,he,_,hs⟩ := SourceTailStrip.uniform S
  obtain ⟨j,hj,_,ht⟩ := ComparisonTerminalAssembly.uniform S
  obtain ⟨w,hw,_,hg⟩ := LateTailPiece.uniform S
  refine ⟨min d (min e (min j w)),lt_min hd (lt_min he (lt_min hj hw)),
    (min_le_left _ _).trans hd',Z,hZ,?_⟩
  intro F hF hf
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hF
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₄
  obtain ⟨C',hC',R,hR,hp'⟩ := hp F h₁ hf
  obtain ⟨h,V,N,hV,hN,hs'⟩ := hs F h₃ hf
  refine ⟨C',hC',R,hR,h,V,N,hV,hN,?_⟩
  intro c₀ hc₀ c hc C hC τ hτ
  obtain ⟨D,hD,hbody⟩ := hs' c₀ hc₀ c hc C hC τ hτ
  refine ⟨D,hD,?_⟩
  intro n₆ n₇ hn B hB M m hm
  have hU := S.upper
  have hslow : ∀ᶠ l : ℝ in atTop, epsilon l ^ 3 ≤ 1/128 := by
    have ht : Tendsto (fun l => epsilon l ^ 3) atTop (nhds 0) := by
      simpa using SourceCutoff.epsilon_tends.pow 3
    exact ht.eventually (ge_mem_nhds (by norm_num))
  have hnext : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [hbody M n₆ hn.mode,ht F h₅ hf m hm n₆ c₀ hc₀.1 (Λ α),
    ComparisonWindows.budgets hc₀.1 (show 0 ≤ 1+U by positivity) hN D n₆ n₇,
    hp' c₀ hc₀ (Λ α) n₆ hn.energy n₇ hn.jet B hB,
    LateClock.uniform hc₀.1 U (Λ α) n₆ n₇,LateLeadingPiece.uniform hc₀.1 (Λ α) D U V,
    hg F h₆ hf,hslow,LateTailPiece.small hc₀.1 U (Λ α) hN,
    hnext.eventually (S.data F (h₁.trans hd') hf).scaled_frequency]
    with l h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hfreq
  exact ⟨⟨h₄.frequency,hfreq.2.2.2.1.le.trans (S.span F hf).2⟩,h₁.1,h₁.2.1,h₁.2.2,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩

section Assignment

open StripSpace StripSource FirstStretch Scales Outer
open ComparisonWaves (Waves)
open ComparisonClock (Clock)

variable {d : Parameters} {v : Family d.enlarge (time (d.L 0))}
  {hα : 0 < d.α} {h₁ : d.α < 1} {hd : StripData.Conclusions d.enlarge}
  {hf : Thin d.α F} {n : ℕ} {s : Stage (a := d) v hα h₁ hd c C τ n}

/-- The clock can be chosen at this frequency before any outer datum.
Both the clock and tower are shared over the enlarged parameter space. -/
theorem Data.realize
    (h : Data hα h₁ hf he (L (d.L 0) n) f c₀ c C τ U D V N R Z C' lo B M n₆ n₇ m)
    (hb : 2 ≤ d.L 0) (hlog : 8 ≤ Real.log (d.L 0)) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (hc : ∀ f ∈ Icc lo U, Nonempty (Clock s c₀ lo U f)) :
    ∃ b : Clock s c₀ lo U f, Nonempty (Waves F he b U D V N) := by
  obtain ⟨b⟩ := hc f h.frequency
  exact ⟨b,ComparisonWaves.realize b hb hlog hτ hτ'
    h.prepared.time.1 h.prepared.low h.regular h.wave⟩

end Assignment

end Gsqg.ComparisonScaleSelection
