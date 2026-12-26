module

public import Gsqg.ComparisonSourceScale
public import Gsqg.Plane.RealStrip.LateSourceTransport.Cutoff

@[expose] public section

/-!
# The cutoff and the unchanged selection on a real strip

The original choice of frequency and exponents is independent of
the correction. The additional cutoff bound holds for every pair
of real corrections at all sufficiently large scales.
-/

noncomputable section
open Set Filter
namespace Gsqg.Plane.RealStrip.ComparisonSourceScale

open Weighted (Front)
open CriticalBand (Thin)
open StripTimes (nextScale)
open StripWave (mu)
open Gsqg.ComparisonLateOn (Λ)
open ComparisonScaleSelection (Prices)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {α k r b a A ψ t U c C τ c₀ lo f l B R Z C' D V N M : ℝ}
  {F : Front} {ha : 0 < α} {hu : α < 1}
  {he : F.ε ≤ 1/10} {n₆ n₇ m : ℕ}

structure Data (ha : 0 < α) (hu : α < 1) (hf : Thin α F) (he : F.ε ≤ 1/10)
    (l f c₀ c C τ U D V N R Z C' lo B M : ℝ) (n₆ n₇ m : ℕ) : Prop
    extends selection : Gsqg.ComparisonScaleSelection.Data ha hu hf he l f c₀ c C τ U D V N R Z C' lo B M n₆ n₇ m where
  prices : Prices α D n₆ n₇
  pos : 0 < V
  nonneg : 0 ≤ N
  shear : Gsqg.LateSourceTransport.Shear F α C U lo c₀ V N n₆ n₇ l
  cutoff : Gsqg.LateSourceTransport.Cutoff ha hu F M U V lo n₇ l
  price : SourceTailInitial.Price ha hu F he l c₀ M lo U N V (Λ α) n₆
  symmetric : SourceTailInitial.Symmetric ha hu F l f
  left : Gsqg.ComparisonLeft.Small l c₀ (Λ α) D N n₆ n₇
  cutoffReal : RealStrip.LateSourceTransport.Cutoff ha hu F M U V lo n₇ l

/-- Forget the additional cutoff bound when evaluating the old wave windows. -/
theorem Data.toData {hf : Thin α F}
    (x : Data ha hu hf he l f c₀ c C τ U D V N R Z C' lo B M n₆ n₇ m) :
    Gsqg.ComparisonSourceScale.Data ha hu hf he l f c₀ c C τ U D V N R Z C' lo B M n₆ n₇ m :=
  ⟨x.selection,x.prices,x.pos,x.nonneg,x.shear,x.cutoff,x.price,x.symmetric,x.left⟩

theorem uniform (S : UniformSelection.Selection ha hu k r b a A ψ t U) :
    ∃ η > 0, ∃ hη : η ≤ ψ, ∃ Z > 0, ∀ F : Front, ∀ hF : F.ε ≤ η, ∀ hf : Thin α F,
    ∃ C' ≥ 1, ∃ R > 0, ∃ he : F.ε ≤ 1/10, ∃ V N : ℝ, 0 < V ∧ 0 ≤ N ∧
      ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ c > (0:ℝ), ∀ C ≥ (1:ℝ), ∀ τ > (0:ℝ), ∃ D ≥ (0:ℝ),
      ∀ n₆ n₇ : ℕ, Prices α D n₆ n₇ → ∀ B ≥ (0:ℝ), ∀ M : ℝ, ∀ m : ℕ, 1 ≤ m →
        ∀ᶠ l : ℝ in atTop,
          let f := (S.data F (hF.trans hη) hf).frequency (mu (nextScale l))
          Data ha hu hf he l f c₀ c C τ U D V N R Z C' (3/4*t) B M n₆ n₇ m := by
  obtain ⟨d,hd,hd',Z,hZ,hp⟩ := Gsqg.ComparisonSourceScale.uniform S
  refine ⟨d,hd,hd',Z,hZ,?_⟩
  intro F hF hf
  obtain ⟨C',hC',R,hR,h,V,N,hV,hN,hfamily⟩ := hp F hF hf
  refine ⟨C',hC',R,hR,h,V,N,hV,hN,?_⟩
  intro c₀ hc₀ c hc C hC τ hτ
  obtain ⟨D,hD,hbody⟩ := hfamily c₀ hc₀ c hc C hC τ hτ
  refine ⟨D,hD,?_⟩
  intro n₆ n₇ hn B hB M m hm
  have hlo : 0 < 3/4*t := mul_pos (by norm_num) S.lower
  filter_upwards [hbody n₆ n₇ hn B hB M m hm,
    RealStrip.LateSourceTransport.cutoff_atTop ha hu F M U V hlo n₇] with l hscale hcut
  exact ⟨hscale.toData,hscale.prices,hscale.pos,hscale.nonneg,hscale.shear,hscale.cutoff,
    hscale.price,hscale.symmetric,hscale.left,hcut⟩

end Gsqg.Plane.RealStrip.ComparisonSourceScale
