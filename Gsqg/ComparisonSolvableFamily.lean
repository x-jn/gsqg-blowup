module

public import Gsqg.ComparisonSolvableData
public import Gsqg.OuterCompletion
public import Gsqg.LateQuadraticMass

@[expose] public section

/-!
# From one solver per physical strip to the entire ladder

The uniform thresholds are established before the choice of outer
parameters and data. The order m controls the threshold for the
terminal derivatives, while the two powers in the graph norm and the
terminal rate remain fixed across all orders.
-/

noncomputable section
open Set Filter
namespace Gsqg.ComparisonSolvableFamily

open Weighted (Front)
open CriticalBand (Thin)
open StripSpace StripSource Outer FirstStretch Scales
open ComparisonWaves (Waves)
open ComparisonLateOn (Solver lateOn Λ)
open ComparisonExterior (Fields)
open ComparisonSolvableData (Data)
open ComparisonTerminalAssembly (rates)
open ComparisonClock (Clock)

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {α k r q a₀ A ψ t U c C τ c₀ lo f l R Z C' D V N CV Cw : ℝ}
  {F : Front} {ha : 0 < α} {hu : α < 1}
  {he : F.ε ≤ 1/10} {n₆ n₇ m : ℕ}

/-- The local input to the choice of the ladder. Every constant in
the scale selection precedes the choice of the point of the family. -/
def LocalSolvers : Prop :=
  ∀ {a : Parameters} {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
    {v : Family a.enlarge (time (a.L 0))} {n m n₆ n₇ : ℕ}
    {γ c C τ c₀ lo f U D V N R Z C' CV Cw : ℝ}
    {s : Stage (a := a) v ha hu hd c C τ n} {I : Inputs s γ GevreyBump.ρ CV Cw}
    {P : Front} {he : P.ε ≤ 1/10} {hf : Thin a.α P} {b : Clock s c₀ lo U f}
    (A : Data ha hu hf he (L (a.L 0) n) f c₀ c C τ U D V N R Z C' lo Cw n₆ n₇ m),
    ComparisonSolvableData.Exterior ha hu P CV Cw c lo c₀ U V N n₆ n₇ (L (a.L 0) n) →
    LateQuadraticMass.Prices lo U V N (Λ a.α) c₀ n₆ n₇ (L (a.L 0) n) →
    ∀ (d : Fields I) (w : Waves P he b U D V N),
    0 < c → c ≤ 1 → 1 ≤ C → 0 < τ → τ ≤ 1 → 0 < c₀ → c₀ ≤ 1 →
    c₀ ≤ ((a.α*c/2)/2)/16 → 1 ≤ CV → 2 ≤ Cw → 0 < γ → γ ≤ 1/16 →
    a.c = a.α*c/2 → 2 ≤ a.L 0 → 8 ≤ Real.log (a.L 0) → 2 ≤ m →
    ComparisonSpectral.Local P m a.α C CV Cw lo U (L (a.L 0) n) →
    Solver d w A.scale.prepared m

/-- A threshold predicate for the order schedule. All three estimates
on the same line refer to the same scale and the same prices. -/
def AtScale (ha : 0 < α) (hu : α < 1) (hf : Thin α F) (he : F.ε ≤ 1/10)
    (c₀ c C τ U D V N R Z C' lo CV Cw : ℝ) (n₆ n₇ m : ℕ) (l : ℝ) : Prop :=
  (∃ f : ℝ, Data ha hu hf he l f c₀ c C τ U D V N R Z C' lo Cw n₆ n₇ m) ∧
    ComparisonSolvableData.Exterior ha hu F CV Cw c lo c₀ U V N n₆ n₇ l ∧
    LateQuadraticMass.Prices lo U V N (Λ α) c₀ n₆ n₇ l

theorem general (S : UniformSelection.Selection ha hu k r q a₀ A ψ t U)
    (solve : LocalSolvers) :
    ∃ η > 0, ∀ F : Front, F.ε ≤ η → Thin α F →
    ∀ hlo : 0 < 3/4*t, ∀ hlh : 3/4*t ≤ U, GeneralReady F α (3/4*t) U hlo hlh := by
  obtain ⟨η,hη,_,Z,_,h⟩ := ComparisonSolvableData.uniform S
  refine ⟨η,hη,?_⟩
  intro P hP hf hlo hlh
  obtain ⟨C',_,R,_,he,V,N,hV,hN,h⟩ := h P hP hf
  intro c C τ c₀ CV Cw γ hc hc' hC ht ht' h₀ h₀' hsmall hv hw hg hg'
  obtain ⟨D,_,hD⟩ := h c₀ ⟨h₀,h₀'⟩ c hc C hC τ ht
  obtain ⟨n₆,n₇,hp⟩ := ComparisonScaleSelection.prices α D
  refine ⟨AtScale ha hu hf he c₀ c C τ U D V N R Z C' (3/4*t) CV Cw n₆ n₇,?_,?_⟩
  · intro m hm
    filter_upwards [hD n₆ n₇ hp Cw m (by omega),
      ComparisonSolvableData.exterior ha hu P hv hw hc hlo h₀ hsmall U hV hN n₆ n₇,
      LateQuadraticMass.prices h₀ (3/4*t) U V N (Λ α) n₆ n₇] with l hscale hext hmass
    exact ⟨⟨_,hscale⟩,hext,hmass⟩
  intro a hα hc₁ hb hlog ha' hu' hd hpos
  subst α
  intro v n s I m hm hA hs d hclock
  obtain ⟨⟨f,A⟩,hext,hmass⟩ := hA
  obtain ⟨b,⟨w⟩⟩ := A.scale.toData.realize hb hlog ht.le ht' hclock
  have hsol := solve A hext hmass d w hc hc' hC ht ht' h₀ h₀' hsmall hv hw hg hg'
    hc₁ hb hlog hm hs
  exact ⟨f,b,lateOn hsol hpos hC hlh hb hlog ht.le ht' hs A.scale.terminal⟩

end Gsqg.ComparisonSolvableFamily
