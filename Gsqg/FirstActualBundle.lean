module

public import Gsqg.FirstSolved
public import Gsqg.FirstTowerRate
public import Gsqg.FirstGraphClose

@[expose] public section

/-!
# The actual selected branch for Proposition 5.13

At the frequency prescribed by the inverse growth rate, choose the
orientation of the seed before the exterior support parameter and before
the exterior data. The all-order bounds, graph estimate and transport
input use a single wave and a single linear selection.
-/

noncomputable section
open Set Filter
open scoped Gsqg.GraphFront Topology

namespace Gsqg.FirstActualBundle

open Weighted (Front)
open CriticalBand (Thin)
open CriticalWindow (critical)
open FirstRemainder (Scale)
open FirstSolved (Bundle Problem)
open FirstTowerRate (Branch)
open WaveAssembly (seed)
open WaveCone (Frozen)
open WaveHigh (Series)
open StripWave (mu)

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

variable {α : ℝ}

/-- One threshold on the thickness, followed by the common linear
constants, the rate data and finally the scale threshold. -/
theorem uniform (ha : 0 < α) (h1 : α < 1) :
    ∃ ε > 0, ∃ Z > 0, ∀ F : Front, ∀ hf : Thin α F, F.ε ≤ ε →
    ∃ he : F.ε ≤ 1/10, ∃ C > 0, ∃ U > 0, ∃ D > 0,
    ∀ a c A, ∀ R : Branch ha h1 hf a c A, ∀ c₁ > (0:ℝ),
    ∀ᶠ L : ℝ in atTop, ∃ s : Scale, s.L = L ∧ s.l = R.frequency (mu L) ∧
      s.m = FirstScale.waveCount α L ∧
      s.l ∈ Icc (3/4 * critical ha h1 hf 0) (critical ha h1 hf 0) ∧
      WeightedBlock.m F (Dispersion.input ha h1 le_rfl s.l) < 0 ∧
      WaveSpectrum.rate F ha h1 s.l = s.μ ∧
      ∃ k g z, ∃ v : Frozen F ha h1 s.l s.μ k g z, ∀ γ ≤ (1:ℝ)/16,
        ∃ V : Series F he ha h1 s.l s.μ s.weight.le (seed v 0),
          Nonempty (Bundle s ha h1 hf he C Z U D γ c₁ V) := by
  obtain ⟨ε,hε,Z,hZ,h⟩ := FirstTowerRate.uniform ha h1
  obtain ⟨δ,hδ,hinit⟩ := FirstGraphResult.tower ha h1
  refine ⟨min ε δ,lt_min hε hδ,Z,hZ,?_⟩
  intro F hf hF
  obtain ⟨he,C,hC,U,hU,D,hD,hu⟩ := h F hf (hF.trans (min_le_left _ _))
  have tower := hinit F (hF.trans (min_le_right _ _))
  refine ⟨he,C,hC,U,hU,D,hD,?_⟩
  intro a c A R c₁ hc₁
  obtain ⟨B,M,J,hB,hM,_,hs⟩ := hu a c A R c₁ hc₁
  let H := critical ha h1 hf 0
  have hH : 0 < H := R.critical_pos
  have hlo : 0 < 3/4*H := by positivity
  filter_upwards [hs,FirstGraphClose.uniform (F := F) ha h1 hlo hH.le hB hM]
    with L hsel hclose
  obtain ⟨s,hsL,hl,hm,hγ⟩ := hsel
  obtain ⟨hlo',hn,hr,⟨k,g,z,v⟩,_⟩ := hγ (1/16) le_rfl
  have hband : s.l ∈ Icc (3/4*H) H := ⟨hlo'.1,hlo'.2.le⟩
  refine ⟨s,hsL,hl,hm,hband,hn,hr,k,g,z,v,?_⟩
  intro γ hγ'
  obtain ⟨V,t⟩ := (hγ γ hγ').2.2.2.2 k g z v
  obtain ⟨r⟩ := t.prepared
  obtain ⟨R',hv,hR,hJ⟩ := t.physical
  let p : Problem s ha h1 hf he C Z U D γ c₁ V :=
    ⟨t.large,t.linear,r,t.symmetric,B,M,t.coefficients,R',hv,hR⟩
  have hpos : 0 ≤ R' := (mul_nonneg (by norm_num) s.radius.le).trans hR
  obtain ⟨cost,pos,initial⟩ := p.initial tower (K := J)
    (fun m => hJ m R' ⟨hpos,le_rfl⟩)
  refine ⟨V,p,?_,cost,pos,initial⟩
  intro q o
  have hc := hclose V hsL hband t.symmetric t.coefficients hv hR o.sol
  rw [← hsL] at hc
  exact hc

/-- In particular one front can be chosen as thin as required by the
other sections and kept fixed for the entire sequence of first scales. -/
theorem physical (ha : 0 < α) (h1 : α < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Z > 0, ∃ F : Front, ∃ hf : Thin α F, F.ε ≤ δ ∧
    ∃ he : F.ε ≤ 1/10, ∃ C > 0, ∃ U > 0, ∃ D > 0,
    ∃ a c A, ∃ R : Branch ha h1 hf a c A, ∀ c₁ > (0:ℝ),
    ∀ᶠ L : ℝ in atTop, ∃ s : Scale, s.L = L ∧ s.l = R.frequency (mu L) ∧
      s.m = FirstScale.waveCount α L ∧
      s.l ∈ Icc (3/4 * critical ha h1 hf 0) (critical ha h1 hf 0) ∧
      WeightedBlock.m F (Dispersion.input ha h1 le_rfl s.l) < 0 ∧
      WaveSpectrum.rate F ha h1 s.l = s.μ ∧
      ∃ k g z, ∃ v : Frozen F ha h1 s.l s.μ k g z, ∀ γ ≤ (1:ℝ)/16,
        ∃ V : Series F he ha h1 s.l s.μ s.weight.le (seed v 0),
          Nonempty (Bundle s ha h1 hf he C Z U D γ c₁ V) := by
  obtain ⟨ε,hε,Z,hZ,h⟩ := uniform ha h1
  obtain ⟨F,hf,hF,a,c,A,R⟩ := EvolutionFrozen.physical_inputs ha h1 (lt_min hδ hε)
  obtain ⟨he,C,hC,U,hU,D,hD,hu⟩ := h F hf (hF.trans (min_le_right _ _))
  exact ⟨Z,hZ,F,hf,hF.trans (min_le_left _ _),he,C,hC,U,hU,D,hD,a,c,A,R,hu a c A R⟩

end Gsqg.FirstActualBundle
