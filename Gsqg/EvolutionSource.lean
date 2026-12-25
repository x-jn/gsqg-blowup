module

public import Gsqg.EvolutionBudget
public import Gsqg.EvolutionDuhamel

@[expose] public section

/-!
# Essential weighted source norm

The pointwise formulation of 4.4(i) quantifies over all upper bounds N.
For an arbitrary essentially bounded source the least such nonnegative
bound is precisely the essential supremum of the ratio in (ev:star).
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Gsqg.EvolutionFrozen
open Weighted WeightedBlock

variable {F : Front} {κ h r₀ T N : ℝ} {G : ℝ → Pair F}

theorem starNorm_upper (hk : 0 < κ) (X : Pair F) :
    starNorm κ X ≤ (2 + κ⁻¹) * ‖X‖ := by
  unfold starNorm
  linarith only [WithLp.norm_snd_le (H F) X, mul_le_mul_of_nonneg_left (WithLp.norm_fst_le (H F) X)
    (show 0 ≤ 1 + κ⁻¹ by positivity)]

def ratio (κ h r₀ : ℝ) (G : ℝ → Pair F) (u : ℝ) :=
  starNorm κ (G u) / radius h r₀ u

def sourceNorm (κ h r₀ T : ℝ) (G : ℝ → Pair F) :=
  (eLpNormEssSup (ratio κ h r₀ G) (volume.restrict (Icc (-T) 0))).toReal

lemma ae_le_real {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {m : Measure ℝ}
    (hf : eLpNormEssSup f m < ∞) :
    ∀ᵐ t ∂m, ‖f t‖ ≤ (eLpNormEssSup f m).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f)] with t h
  simpa only [toReal_eNorm] using ENNReal.toReal_mono hf.ne h

theorem ratio_finite (hk : 0 < κ) (hh : 0 ≤ h) (hr : 0 < r₀)
    (hG : MemLp G ∞ (volume.restrict (Icc (-T) 0))) :
    eLpNormEssSup (ratio κ h r₀ G) (volume.restrict (Icc (-T) 0)) < ∞ := by
  have hfin := hG.eLpNorm_lt_top
  rw [eLpNorm_exponent_top hG.aestronglyMeasurable] at hfin
  refine eLpNormEssSup_lt_top_of_ae_bound
    (C := (2 + κ⁻¹) * (eLpNormEssSup G (volume.restrict (Icc (-T) 0))).toReal /
      radius h r₀ (-T)) ?_
  filter_upwards [ae_le_real hfin,ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht hmem
  rw [ratio,Real.norm_of_nonneg (div_nonneg (starNorm_nonneg hk _) (radius_pos hr h t).le)]
  have hle : radius h r₀ (-T) ≤ radius h r₀ t :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmem.1 hh)) hr.le
  exact div_le_div₀ (by positivity)
    ((starNorm_upper hk _).trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    (radius_pos hr _ _) hle

theorem source_of_memLp (hk : 0 < κ) (hh : 0 ≤ h) (hr : 0 < r₀)
    (hG : MemLp G ∞ (volume.restrict (Icc (-T) 0))) :
    Source κ h r₀ T (sourceNorm κ h r₀ T G) G := by
  refine ⟨hG.aestronglyMeasurable,(ae_restrict_iff' measurableSet_Icc).mp ?_⟩
  filter_upwards [ae_le_real (ratio_finite hk hh hr hG)] with t ht
  exact (div_le_iff₀ (radius_pos hr h t)).mp ((le_abs_self _).trans ht)

theorem Source.minimal (hk : 0 < κ) (hr : 0 < r₀) (hN : 0 ≤ N)
    (hG : Source κ h r₀ T N G) : sourceNorm κ h r₀ T G ≤ N := by
  have h : eLpNormEssSup (ratio κ h r₀ G) (volume.restrict (Icc (-T) 0)) ≤ ENNReal.ofReal N := by
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mpr hG.bound] with t ht
    rw [ratio,Real.norm_of_nonneg (div_nonneg (starNorm_nonneg hk _) (radius_pos hr h t).le)]
    exact (div_le_iff₀ (radius_pos hr _ _)).mpr ht
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (ENNReal.toReal_ofReal hN).le

/-- Output norm with an ordinary supremum, including the endpoint values. -/
def responseNorm (h r₀ T : ℝ) (X : ℝ → Pair F) :=
  sSup (Set.range fun t : Icc (-T) 0 => ‖X t‖ / radius h r₀ t)

lemma responseNorm_upper (hr : 0 < r₀) (hT : 0 ≤ T) {X : ℝ → Pair F}
    (hX : ∀ t ∈ Icc (-T) 0, ‖X t‖ ≤ N * radius h r₀ t) : responseNorm h r₀ T X ≤ N := by
  have : Nonempty (Icc (-T) 0) := ⟨⟨0,right_mem_Icc.mpr (neg_nonpos.mpr hT)⟩⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t,rfl⟩
  exact (div_le_iff₀ (radius_pos hr h t)).mpr (hX t t.property)

/-- For every L∞ source, its weighted norm is the least nonnegative
admissible bound in the solution estimate. -/
theorem least_bound (hk : 0 < κ) (hh : 0 ≤ h) (hr : 0 < r₀)
    (hG : MemLp G ∞ (volume.restrict (Icc (-T) 0))) :
    IsLeast {N : ℝ | 0 ≤ N ∧ Source κ h r₀ T N G} (sourceNorm κ h r₀ T G) :=
  ⟨⟨ENNReal.toReal_nonneg,source_of_memLp hk hh hr hG⟩,
    fun _ hN => Source.minimal hk hr hN.1 hN.2⟩

/-- The weighted operator inequality in the paper's norm notation,
deduced from the estimate with arbitrary admissible bound. -/
theorem actual_norm {P : Data} {p : H F × H F} {τ Z : ℝ} (hh : 0 ≤ h)
    (hr : 0 < r₀) (hT : 0 ≤ T) (hG : MemLp G ∞ (volume.restrict (Icc (-T) 0)))
    (hbound : ∀ N ≥ 0, Source P.κ h r₀ T N G → ∀ s ∈ Icc (-T) 0,
      ‖solution F P p τ h T G s‖ ≤ Z * N * radius h r₀ s) :
    responseNorm h r₀ T (solution F P p τ h T G) ≤ Z * sourceNorm P.κ h r₀ T G := by
  have hs := (least_bound P.hk hh hr hG).1
  exact responseNorm_upper hr hT (hbound _ hs.1 hs.2)

open Dispersion SpectralBounds CriticalBand CriticalWindow

/-- Lemma 4.4(i) in norm notation for every L∞ source. Both constants
are chosen before the front, the rate data and the scales. -/
theorem physical_norm {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∃ ε > 0, ε ≤ 1/4 ∧ ∃ Z > 0, ∀ F : Front, ∀ ht : Thin α F, F.ε ≤ ε →
      ∀ κ₂ c C, ∀ D : RateData α κ₂ (critical ha h1 ht 0) c C
        (branchRate ha h1 ht (le_refl 0)),
      ∀ᶠ L : ℝ in atTop,
        let μ := (L^40)⁻¹
        let l := D.frequency μ
        ∀ B, ∀ hb : 0 ≤ B, B ≤ shearCap L → ∀ k ∈ Ioc 0 (7/2 : ℝ),
        ∀ c₀ ∈ Ioc 0 (1:ℝ),
          let T := c₀*L/(l*μ)
          let P := input ha h1 hb (l*k)
          let τ := branchRate ha h1 ht hb (l*k)
          ∀ r₀ > 0, ∀ G : ℝ → Pair F, MemLp G ∞ (volume.restrict (Icc (-T) 0)) →
            let X := solution F P (modes F P) τ (l*μ) T G
            GraphExistence.Solves
              (fun _ => (WeightedConjugacy.block F P).restrictScalars ℝ) G (-T) 0
              (-T) (X (-T)) X ∧
            responseNorm (l*μ) r₀ T X ≤ budget Z k μ L / 4 * sourceNorm (l*k) (l*μ) r₀ T G := by
  obtain ⟨ε,hε,hε',Z,hZ,h⟩ := physical_frozen_uniform ha h1
  refine ⟨ε,hε,hε',Z,hZ,?_⟩
  intro F ht hF κ₂ c C D
  filter_upwards [h F ht hF κ₂ c C D, eventually_gt_atTop (0:ℝ)] with L hl hL
  intro μ l B hb hB k hk c₀ hc₀ T P τ r₀ hr G hG X
  have hμ : 0 < μ := by unfold μ; positivity
  have hpos : 0 < l := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) hl.1) hZ.le
  have hκ := mul_pos hpos hk.1
  have he : P.κ = l*k := ite_eq_left hκ
  have hT : 0 ≤ T := by
    have := hc₀.1
    unfold T
    positivity
  have hs := source_of_memLp hκ (mul_pos hpos hμ).le hr hG
  have hb' := (hl.2 B hb hB k hk c₀ hc₀).1
  constructor
  · have hp : Source P.κ (l*μ) r₀ T (sourceNorm (l*k) (l*μ) r₀ T G) G := by
      rw [he]
      exact hs
    exact solution_solves hp hT (modes F P) τ
  · exact responseNorm_upper hr hT (hb' r₀ hr _ ENNReal.toReal_nonneg G hs)

end Gsqg.EvolutionFrozen
