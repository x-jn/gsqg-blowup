module

public import Gsqg.FirstStageSolved
public import Gsqg.FirstActualBundle
public import Gsqg.UniformSelection

@[expose] public section

/-!
# The first strip with the same branch and constants as the later strips

A single selection fixes the interval of possible frequencies across fronts.
The two positive matrix constants are chosen before the outer rate and the
strip scale. The sequence of profile costs may depend on these, but is then
common to all external data, schedules and later-stage parameters.
-/

noncomputable section
namespace Gsqg.FirstStageInitial

open Set Filter
open CriticalBand (Thin)
open CriticalWindow (critical)
open UniformSelection (Selection)
open FirstScale (waveCount countExponent)
open scoped GraphFront

set_option maxRecDepth 15000
set_option maxHeartbeats 1600000

variable {α k r b c C ε t R : ℝ} {ha : 0 < α} {h1 : α < 1}

/-- Proposition 5.13 on the compact parameter family used in Section 6.
The count is bounded by a power depending on α alone. -/
theorem uniform (S : Selection ha h1 k r b c C ε t R) :
    ∃ ε₀ > 0, ∀ F : Weighted.Front, ∀ hf : Thin α F, ∀ hF : F.ε ≤ ε, F.ε ≤ ε₀ →
    ∃ he : F.ε ≤ 1/10, ∃ cA CA : ℝ, 0 < cA ∧ cA ≤ CA ∧
    ∀ {d γ : ℝ}, 0 < d → 0 < γ → γ ≤ 1/16 →
    ∀ᶠ L : ℝ in atTop,
      let f := (S.data F hF hf).frequency (StripWave.mu L)
      let N := waveCount α L
      f ∈ Icc (3/4*t) R ∧ L ≤ (N:ℝ) ∧ (N:ℝ) ≤ L^countExponent α ∧
      ∃ first : ℕ → ℝ, (∀ n, 0 < first n) ∧
      ∀ (sch : OuterProfile.Schedule) (C' Cw τ : ℝ) {c₀ C₀ : ℝ}, c₀ ≤ cA → CA ≤ C₀ →
        Outer.Initial (Outer.Param sch α d C' L f N Cw first F he) γ c₀ C₀ f τ := by
  obtain ⟨εa,hεa,Z,hZ,hb⟩ := FirstActualBundle.uniform ha h1
  obtain ⟨εs,hεs,hs⟩ := FirstStageSolved.uniform ha h1
  refine ⟨min εa εs,lt_min hεa hεs,?_⟩
  intro F hf hF hsmall
  obtain ⟨he,B,hB,U,hU,D,hD,hA⟩ := hb F hf (hsmall.trans (min_le_left ..))
  have hlo : 0 < 3/4*t := mul_pos (by norm_num) S.lower
  have hlh : 3/4*t ≤ R := by linarith only [(S.span F hf).1,(S.span F hf).2,S.lower]
  obtain ⟨cA,CA,hcA,hCA,hI⟩ := hs F he (hsmall.trans (min_le_right ..)) _ _ hlo hlh
  refine ⟨he,cA,CA,hcA,hCA,?_⟩
  intro d γ hd hg hg'
  have hdc : 0 < α*d/2 := by positivity
  let A : FirstTowerRate.Branch ha h1 hf (critical ha h1 hf 0-r) c C := S.data F hF hf
  filter_upwards [eventually_ge_atTop 2,hI hdc hg hg', hA _ _ _ A _ (half_pos hdc)] with L hL hi h
  intro f N
  obtain ⟨s,hℓ,hf',hN,hband,hm,hr,k',g,z,v,hh⟩ := h
  obtain ⟨V,⟨p⟩⟩ := hh γ hg'
  have hfreq : s.l ∈ Icc (3/4*t) R :=
    ⟨(mul_le_mul_of_nonneg_left (S.span F hf).1 (by norm_num)).trans hband.1,
      hband.2.trans (S.span F hf).2⟩
  have heq : s.l = f := hf'
  have hz := (FirstScale.waveCount_bounds ha h1 hL).2
  refine ⟨heq ▸ hfreq,hz.1,hz.2,p.cost,p.pos,?_⟩
  intro sch C' Cw τ c₀ C₀ hc hC
  rw [← heq]
  refine hi s hℓ hN v hfreq hm p le_rfl
    (Outer.Param sch α d C' L s.l N Cw p.cost F he) rfl rfl rfl ?_
    (fun _ => le_rfl) τ hc hC
  rw [hN]
  rfl

end Gsqg.FirstStageInitial
