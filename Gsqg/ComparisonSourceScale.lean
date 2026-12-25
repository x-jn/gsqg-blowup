module

public import Gsqg.ComparisonScaleSelection
public import Gsqg.LateSourceTransport
public import Gsqg.SourceTailInitial
public import Gsqg.ComparisonLeft

@[expose] public section

/-!
# One choice of the prices for the graph and its physical source

The original wave exponent is kept through the source estimates.
In particular the derivative count, the near-critical cutoff, the
coupling price and the terminal derivative order introduce no choice
of a new frequency, tower or joining clock.
-/

noncomputable section
open Set Filter
namespace Gsqg.ComparisonSourceScale

open Weighted (Front)
open CriticalBand (Thin)
open StripTimes (nextScale epsilon)
open StripWave (mu)
open ComparisonLateOn (Λ)
open ComparisonScaleSelection (Prices)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {α k r b a A ψ t U c C τ c₀ lo f l B R Z C' D V N M : ℝ}
  {F : Front} {ha : 0 < α} {hu : α < 1}
  {he : F.ε ≤ 1/10} {n₆ n₇ m : ℕ}

structure Data (ha : 0 < α) (hu : α < 1) (hf : Thin α F) (he : F.ε ≤ 1/10)
    (l f c₀ c C τ U D V N R Z C' lo B M : ℝ) (n₆ n₇ m : ℕ) : Prop
    extends ComparisonScaleSelection.Data ha hu hf he l f c₀ c C τ U D V N R Z C' lo B M n₆ n₇ m where
  prices : Prices α D n₆ n₇
  pos : 0 < V
  nonneg : 0 ≤ N
  shear : LateSourceTransport.Shear F α C U lo c₀ V N n₆ n₇ l
  cutoff : LateSourceTransport.Cutoff ha hu F M U V lo n₇ l
  price : SourceTailInitial.Price ha hu F he l c₀ M lo U N V (Λ α) n₆
  symmetric : SourceTailInitial.Symmetric ha hu F l f
  left : ComparisonLeft.Small l c₀ (Λ α) D N n₆ n₇

theorem uniform (S : UniformSelection.Selection ha hu k r b a A ψ t U) :
    ∃ η > 0, ∃ hη : η ≤ ψ, ∃ Z > 0, ∀ F : Front, ∀ hF : F.ε ≤ η, ∀ hf : Thin α F,
    ∃ C' ≥ 1, ∃ R > 0, ∃ he : F.ε ≤ 1/10, ∃ V N : ℝ, 0 < V ∧ 0 ≤ N ∧
      ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ c > (0:ℝ), ∀ C ≥ (1:ℝ), ∀ τ > (0:ℝ), ∃ D ≥ (0:ℝ),
      ∀ n₆ n₇ : ℕ, Prices α D n₆ n₇ → ∀ B ≥ (0:ℝ), ∀ M : ℝ, ∀ m : ℕ, 1 ≤ m →
        ∀ᶠ l : ℝ in atTop,
          let f := (S.data F (hF.trans hη) hf).frequency (mu (nextScale l))
          Data ha hu hf he l f c₀ c C τ U D V N R Z C' (3/4*t) B M n₆ n₇ m := by
  obtain ⟨d,hd,hd',Z,hZ,hp⟩ := ComparisonScaleSelection.uniform S
  obtain ⟨e,he,_,hs⟩ := SourceTailInitial.uniform S
  refine ⟨min d e,lt_min hd he,(min_le_left _ _).trans hd',Z,hZ,?_⟩
  intro F hF hf
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hF
  obtain ⟨C',hC',R,hR,h,V,N,hV,hN,hfamily⟩ := hp F h₁ hf
  refine ⟨C',hC',R,hR,h,V,N,hV,hN,?_⟩
  intro c₀ hc₀ c hc C hC τ hτ
  obtain ⟨D,hD,hbody⟩ := hfamily c₀ hc₀ c hc C hC τ hτ
  refine ⟨D,hD,?_⟩
  intro n₆ n₇ hn B hB M m hm
  have hlo : 0 < 3/4*t := mul_pos (by norm_num) S.lower
  have hΛ : 0 ≤ Λ α := by
    unfold Λ
    linarith only [StripTimes.exponent_large ha hu]
  filter_upwards [hbody n₆ n₇ hn B hB M m hm,
    LateSourceTransport.shear_atTop F α C U hlo hc₀.1 hV.le hN n₆ n₇,
    LateSourceTransport.cutoff_atTop ha hu F M U V hlo n₇,
    SourceTailInitial.prices ha hu F h hc₀.1 M hlo U hN hV.le hΛ n₆,
    hs F h₂ hf,ComparisonLeft.uniform hc₀.1 hN (Λ α) D n₆ n₇] with l hv hs hc hp hy hl
  exact ⟨hv,hn,hV,hN,hs,hc,hp,hy,hl⟩

section Windows

open StripSpace StripSource Outer FirstStretch Scales
open ComparisonWaves (Waves)
open ComparisonLateOn (Correction graph)
open TimeChange (freq clock)
open EarlyUniform (rate)
open FirstScale (duration)
open LevelGraph (bands)

variable {d : Parameters} {γ CV Cw K : ℝ} {n : ℕ}
  {v : Family d.enlarge (time (d.L 0))}
  {hα : 0 < d.α} {h₁ : d.α < 1} {hd : StripData.Conclusions d.enlarge}
  {s : Stage (a := d) v hα h₁ hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {hf : Thin d.α F} {u : ComparisonClock.Clock s c₀ lo U f}
  {w : Waves F he u U D V N}
  {Y : d.enlarge.space → LevelGraph.Point → ℝ}

/-- The same correction satisfies both estimates in (st:Zbd),
including the physical derivative in the earlier time window. -/
theorem Data.st_Zbd
    (h : Data hα h₁ hf he (L (d.L 0) n) f c₀ c C τ U D V N R Z C' lo B M n₆ n₇ m)
    (hY : ∀ i, ComparisonSlow.Selection F m K I u i (Y i))
    (z : Correction h.prepared w)
    (hz : ∀ i, ‖z i‖ ≤ LateContraction.ball (Q (d.L 0) (n+1))) (i : d.enlarge.space) :
    let T := time (d.L 0)
    let S := duration c₀ f (L (d.L 0) (n+1))
    let lam := freq f T (s.frame i).g
    let Z₀ := graph w Y z i
    (∀ t ∈ Icc (u.joining i) T,
      clock T (rate s i) t ∈ Icc (ComparisonTerminalAssembly.start u i) (-S) →
      ∀ x, ∀ y ∈ bands F.ε,
        let E := fun v => Z₀ ((t,v),y)
        |E x| + |lam t * deriv E x| ≤ epsilon (L (d.L 0) n) ^ 2) ∧
    StripMatrixLate.Right F (WaveAssembly.seed w.g 0) (L (d.L 0) n) f S
      (u.joining i) T (rate s i) lam Z₀ :=
  ⟨fun t ht hs x _y hy => (ComparisonLeft.assigned h.left hY z hz i t ht hs x hy).pay,
    ComparisonAssignedWindows.right h.budget hY z hz i⟩

end Windows

end Gsqg.ComparisonSourceScale
