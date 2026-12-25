module

public import Gsqg.FirstSourceParameters
public import Gsqg.StripWaveTail
public import Gsqg.WavePhysical

@[expose] public section

/-! # The selected first wave and the realized nonlinear data
The exact terminal frequency is the same in the linear selection,
the all-order wave, and the time-dependent graph estimates.
The small time factor in the contraction is chosen before any
exterior data or first-strip corrections. -/

noncomputable section
open Set Filter
open scoped Topology Gsqg.GraphFront
namespace Gsqg.FirstTowerRate

open Weighted (Front both)
open FirstRemainder (Scale Linear)
open FirstNonlinear (atPeriod)
open FirstNonlinear.Parameters (Prepared prepare_scale prototype period)
open CriticalWindow (critical)
open CriticalBand (Thin)
open SpectralBounds (RateData)
open WaveResolvent (Bounds Space)
open WaveBootstrap (shift)
open StripWave (mu terminal)
open WaveHigh (Series)
open WaveRadius (Bound radius)
open WaveAssembly (seed)
open EvolutionFrozen (branchRate)
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

variable {α a c A C Z U D c₁ γ : ℝ} {ha : 0 < α} {h₁ : α < 1}
    {F : Front} {hf : Thin α F} {he : F.ε ≤ 1/10}

abbrev Branch (ha : 0 < α) (h₁ : α < 1) (hf : Thin α F) (a c A : ℝ) :=
  RateData α a (critical ha h₁ hf 0) c A (branchRate ha h₁ hf (le_refl 0))

theorem rate (R : Branch ha h₁ hf a c A) :
    ∀ᶠ L : ℝ in atTop, WaveSpectrum.rate F ha h₁ (R.frequency (mu L)) = mu L := by
  filter_upwards [R.scaled_frequency] with L h
  have h₀ : 0 < R.frequency (mu L) := (show 0 < 3/4*critical ha h₁ hf 0 by
    have := R.critical_pos; positivity).trans_le h.2.2.1
  have hτ := h.2.1
  rw [branchRate,Band.rate,ite_eq_left (show R.frequency (L^40)⁻¹ ∈
    Ioo 0 (critical ha h₁ hf 0) from ⟨h₀,h.2.2.2.1⟩)] at hτ
  exact hτ

theorem frequency (R : Branch ha h₁ hf a c A) :
    Tendsto (fun L => R.frequency (mu L)) atTop (𝓝[<] critical ha h₁ hf 0) :=
  StripWaveTail.frequency_limit R

/-- All quantitative inputs for the canonical integer wave. The same
oriented leading eigenvector is passed to the physical initial profile. -/
structure Tower (s : Scale) (ha : 0 < α) (h₁ : α < 1) (hf : Thin α F)
    (he : F.ε ≤ 1/10) (C Z U D γ c₁ B : ℝ) (M J : ℕ → ℝ)
    {E : Space F 0} (V : Series F he ha h₁ s.l s.μ s.weight.le E) : Prop where
  large : 2 ≤ s.L
  linear : Linear s ha h₁ hf C Z U D
  prepared : Nonempty (Prepared s.grid (atPeriod (prototype F he ha h₁) s.l
    s.weight.le (period s.l s.m)) s.L s.l (period s.l s.m) γ c₁
    (FirstLinear.coeff (critical ha h₁ hf 0) C) Z D (FirstGraphSpace.full V))
  symmetric : WavePhase.Symmetric F E
  coefficients : Bounds F ha h₁ s.l s.μ B M
  physical : ∃ R, WavePhysical.Solves F he ha h₁ s.l s.μ s.weight.le R (V.Z 0) ∧
    2*s.r ≤ R ∧ ∀ m, ∀ x ∈ Icc 0 R, Bound (shift (V.A m)) (shift (V.B m)) s.μ x (J m)

/-- Existence of a frozen seed and compatibility for every permissible
orientation of that seed. -/
def Selected (s : Scale) (ha : 0 < α) (h₁ : α < 1) (hf : Thin α F)
    (he : F.ε ≤ 1/10) (C Z U D γ c₁ B : ℝ) (M J : ℕ → ℝ) : Prop :=
  s.l ∈ Ico (3/4 * critical ha h₁ hf 0) (critical ha h₁ hf 0) ∧
  WeightedBlock.m F (Dispersion.input ha h₁ le_rfl s.l) < 0 ∧
  WaveSpectrum.rate F ha h₁ s.l = s.μ ∧
  (∃ k g z, WaveCone.Frozen F ha h₁ s.l s.μ k g z) ∧
  ∀ k g z, ∀ v : WaveCone.Frozen F ha h₁ s.l s.μ k g z,
    ∃ V : Series F he ha h₁ s.l s.μ s.weight.le (seed v 0),
      Tower s ha h₁ hf he C Z U D γ c₁ B M J V

/-- The thresholds of the linear theory, the exact wave and the
contraction can be imposed simultaneously. -/
theorem uniform (ha : 0 < α) (h₁ : α < 1) :
    ∃ ε > 0, ∃ Z > 0, ∀ F : Front, ∀ hf : Thin α F, F.ε ≤ ε →
    ∃ he : F.ε ≤ 1/10, ∃ C > 0, ∃ U > 0, ∃ D > 0,
    ∀ a c A, ∀ R : Branch ha h₁ hf a c A, ∀ c₁ > (0:ℝ),
    ∃ B : ℝ, ∃ M J : ℕ → ℝ, 0 ≤ B ∧ (∀ m, 0 ≤ M m) ∧ (∀ m, 0 ≤ J m) ∧
    ∀ᶠ L : ℝ in atTop, ∃ s : Scale, s.L = L ∧ s.l = R.frequency (mu L) ∧
      s.m = FirstScale.waveCount α L ∧ ∀ γ ≤ (1:ℝ)/16, Selected s ha h₁ hf he C Z U D γ c₁ B M J := by

  obtain ⟨ε,hε,Z,hZ,hlin⟩ := FirstRemainder.physical ha h₁
  obtain ⟨δ,hδ,hwave⟩ := StripWaveTail.physical ha h₁
  refine ⟨min ε δ,lt_min hε hδ,Z,hZ,?_⟩
  intro F hf hF
  obtain ⟨C,hC,U,hU,D,hD,hs⟩ := hlin F hf (hF.trans (min_le_left _ _))
  obtain ⟨he,hw⟩ := hwave F (hF.trans (min_le_right _ _)) hf
  refine ⟨he,C,hC,U,hU,D,hD,?_⟩
  intro a c A R c₁ hc₁
  let H := critical ha h₁ hf 0
  have hh : 0 < H := R.critical_pos
  have hlo : 0 < 3/4*H := by positivity
  obtain ⟨T,B,_,M,_,_,_,hselected⟩ := hw R
  obtain ⟨_,_,_,_,_,_,_,_,_,hb,_⟩ := hselected.exists
  have hB := hb.pos.le
  have hM := fun m => (hb.pos_m m).le
  let r := WaveHigh.scale F ha h₁ H B M hh.le hB hM
  have hthreshold : WaveTame.threshold F ha h₁ H M ≤ r :=
    WaveHigh.threshold F ha h₁ hh.le hB hM
  obtain ⟨hr,hk⟩ := WaveHigh.common F ha h₁ hh.le hB hM
  let J := fun m => (hk m).choose
  have hJ : ∀ m, 0 ≤ J m := fun m => (hk m).choose_spec.1
  refine ⟨B,M,J,hB,hM,hJ,?_⟩
  filter_upwards [hs a c A R,hselected,rate R,StripWave.wave_radius hr.1 H,
    prepare_scale he ha h₁ hlo hh.le hr.1 hc₁ (hJ 1) (FirstLinear.coeff H C) Z D,
    eventually_ge_atTop (2:ℝ)] with L hscale hsel hrate hrad hprep hL
  obtain ⟨s,hLs,hfreqs,hms,hlin⟩ := hscale
  refine ⟨s,hLs,hfreqs,hms,?_⟩
  intro γ hγ
  have hL' : 2 ≤ s.L := by rw [hLs]; exact hL
  have hμ : s.μ ∈ Ioc (0:ℝ) 1 := ⟨s.small,inv_le_one_of_one_le₀ (one_le_pow₀ s.level)⟩
  have hf' : s.l = R.frequency (mu L) := hfreqs
  have hν : s.μ = mu L := by change mu s.L = _; rw [hLs]
  have hfreq : s.l ∈ Ico (3/4*H) H := by rw [hf']; exact hsel.1
  have hneg := (CriticalWindow.critical_spec ha h₁ hf (le_refl 0)).left s.l
    ⟨s.weight,hfreq.2⟩
  have hsrate : WaveSpectrum.rate F ha h₁ s.l = s.μ := by rw [hf',hν]; exact hrate
  have hselection : StripWaveTail.Selected F he ha h₁ s.L s.l T B M := by
    rw [hf',hLs]; exact hsel.2.2
  obtain ⟨_,hpos,k,g,z,v,hb',hchoose⟩ := hselection
  refine ⟨hfreq,hneg,hsrate,⟨k,g,z,v⟩,?_⟩
  intro k' g' z' v'
  obtain ⟨V,_,hv,_⟩ := hchoose k' g' z' v'
  have hj (m : ℕ) (x : ℝ) (hx : x ∈ Icc 0 (radius r*s.μ)) :
      Bound (shift (V.A m)) (shift (V.B m)) s.μ x (J m) :=
    (hk m).choose_spec.2 (he := he) (hl := s.weight.le)
      hb' hpos hfreq.2.le V.leading hv (V.lift m) (V.formal m) hμ hx
  have hsol := WavePhysical.solves (V.first hv) hb' hfreq.2.le hthreshold hμ hpos
  have hrad' : 2 * Real.exp (s.l/16) * s.r ≤ radius r * s.μ := by
    change 2 * Real.exp (s.l/16) * terminal s.L ≤ radius r * mu s.L
    rw [hLs]
    exact (hrad s.l hpos hfreq.2.le).1
  have hR : 2*s.r ≤ radius r*s.μ := by
    refine le_trans ?_ hrad'
    have h : 1 ≤ Real.exp (s.l/16) := Real.one_le_exp_iff.mpr (by linarith)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) h) s.radius.le
  refine ⟨V,hL',hlin,?_,hv,hb',⟨radius r*s.μ,hsol,hR,hj⟩⟩
  exact hprep s hLs hms ⟨hfreq.1,hfreq.2.le⟩ γ hγ V hv hb' (hj 1)

/-- The joint choices can be made below any further prescribed front
thickness, with one front and one positive-frequency branch for all L. -/
theorem physical (ha : 0 < α) (h₁ : α < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Z > 0, ∃ F : Front, ∃ hf : Thin α F, F.ε ≤ δ ∧
    ∃ he : F.ε ≤ 1/10, ∃ C > 0, ∃ U > 0, ∃ D > 0,
    ∃ a c A, ∃ R : Branch ha h₁ hf a c A, ∀ c₁ > (0:ℝ),
    ∃ B : ℝ, ∃ M J : ℕ → ℝ, 0 ≤ B ∧ (∀ m, 0 ≤ M m) ∧ (∀ m, 0 ≤ J m) ∧
    ∀ᶠ L : ℝ in atTop, ∃ s : Scale, s.L = L ∧ s.l = R.frequency (mu L) ∧
      s.m = FirstScale.waveCount α L ∧ ∀ γ ≤ (1:ℝ)/16, Selected s ha h₁ hf he C Z U D γ c₁ B M J := by
  obtain ⟨ε,hε,Z,hZ,h⟩ := uniform ha h₁
  obtain ⟨F,hf,hF,a,c,A,R⟩ := EvolutionFrozen.physical_inputs ha h₁ (lt_min hδ hε)
  obtain ⟨he,C,hC,U,hU,D,hD,hu⟩ := h F hf (hF.trans (min_le_right _ _))
  exact ⟨Z,hZ,F,hf,hF.trans (min_le_left _ _),he,C,hC,U,hU,D,hD,a,c,A,R,hu a c A R⟩

end Gsqg.FirstTowerRate
