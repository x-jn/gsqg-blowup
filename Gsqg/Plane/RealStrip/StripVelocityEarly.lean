module

public import Gsqg.StripVelocityEarly
public import Gsqg.Plane.RealStrip.ComparisonResidual

@[expose] public section

/-!
# Pre-wave matrix estimates for an arbitrary real scalar

The bound uses the common range and plateau. The horizontal shear
comes from the unchanged odd density in the background.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.StripVelocityEarly

open Set Filter MeasureTheory Real MovingFrame
open StripTimes (q epsilon)
open EarlyNumerics (target)
open StripVelocityCore (background beta)
open LevelVelocity (Kd)
open Gsqg.ComparisonResidual (joined slab)
open Gsqg.StripVelocityEarly (matrix length length_pos sizes rapid before_wave)
open Gsqg.Plane.RealStrip.ComparisonResidual (Profile)

variable {c α : ℝ}

/-- Pre-wave assertion in (S4). The inputs here are precisely the
early pointwise estimate of EarlyGraph.of_graphs, the graph and clock
on the late interval and the profile and regularity of the joined
scalar from (S1). Neither the constants nor the threshold depend
on any one of the assigned data. -/
theorem st_S4_early (P : Weighted.Front) (he : P.ε ≤ 1/10)
    {ρ : ℝ → ℝ} {Cρ : ℝ}
    (hρ : HeatCutoff.Cutoff ρ Cρ) (hχ : TruncatedDrift.Window ρ)
    (hα : 0 < α) (h1 : α < 1) (hc : 0 < c) (M : ℝ) :
    0 < beta α P.ε (Weighted.p P) ∧
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ᶠ l : ℝ in atTop,
      ∀ {τ T f S A Q : ℝ} {ν lam : ℝ → ℝ} {Z : LevelGraph.Point → ℝ}
        {Z₁ : ℝ → ℝ → ℝ} {w : EarlyKernel.Domain τ → ℝ},
      (∀ (t : Icc 0 τ) x, |w (t,x) - LevelComparison.scalar (Weighted.p P) 0 x| ≤
        target l c + epsilon l ^ 2) →
      TimeChange.Change τ T ν →
      LevelGraph.Admissible P.ε (Icc τ T) (Weighted.p P) Z →
      ComparisonLate.Windows l f S τ T A P.ε ν Z Z₁ →
      let U := joined w (LevelGraph.W (Weighted.p P) lam Z)
      ContinuousOn U.uncurry (slab (Icc 0 T)) → Profile (Icc 0 T) Q U →
      ∀ t ∈ Icc 0 T, TimeChange.clock T ν t ≤ -S → ∀ n : ℕ,
        ‖fderiv ℝ (Kd ρ α (length α M l) (U t)) 0 -
          EarlyStretch.base (beta α P.ε (Weighted.p P))‖ ≤ C n * (q l)⁻¹ ^ n := by
  have hp := KernelProfile.Signed.front P he
  obtain ⟨B,hB⟩ := LevelVelocity.front_bound P
  have hb (y) : |Weighted.p P y| ≤ (B:ℝ) := by simpa [Real.norm_eq_abs] using hB y
  obtain ⟨K,hK,hk⟩ := StripVelocityJets.matrix_error hρ hα h1 hχ hp
  obtain ⟨C,hC,hrapid⟩ := rapid
  let R := max 2 (2 * (B:ℝ))
  let E := TruncatedDrift.errorConst α (Weighted.p P) 1
  have hR : 0 < R := lt_max_of_lt_left (by norm_num)
  have hpos := add_pos_of_pos_of_nonneg (mul_pos hK hR) (abs_nonneg E)
  refine ⟨StripVelocityCore.beta_pos hα h1 hp,
    fun n => (K * R + |E|) * C n,fun n => mul_pos hpos (hC n),?_⟩
  filter_upwards [sizes hα hc M] with l h
  intro τ T f S A Q ν lam Z Z₁ w hw hclock ha hz U hu hprof t ht hs n
  have hm : Continuous (U t) :=
    hu.comp_continuous (continuous_const.prodMk continuous_id) (fun z => ⟨ht,trivial⟩)
  have hdiff : ∀ z, |U t z - background (Weighted.p P) z| ≤ R * epsilon l ^ 2 :=
    before_wave hb h.2.2.1 hw hclock ha hz t ht hs
  refine (hk h.2.1 hm.aestronglyMeasurable (hprof.range t ht) (hprof.plateau t ht)
    (hprof.support t ht) hdiff).trans ?_
  have hd : 0 ≤ length α M l ^ (-1-α) := rpow_nonneg (length_pos _ _ _).le _
  calc
    _ ≤ K * (R * epsilon l ^ 2) + |E| * epsilon l ^ 2 :=
      add_le_add le_rfl (mul_le_mul (le_abs_self E) h.2.2.2 hd (abs_nonneg _))
    _ = (K*R + |E|) * epsilon l ^ 2 := by ring
    _ ≤ (K*R + |E|) * (C n * (q l)⁻¹ ^ n) :=
      mul_le_mul_of_nonneg_left (hrapid l h.1 n) hpos.le
    _ = _ := by ring

theorem continuous_trace {T Q d : ℝ} {U : Path} (h1 : α < 1) (hd : 0 < d)
    (hu : ContinuousOn U.uncurry (slab (Icc 0 T))) (hp : Profile (Icc 0 T) Q U) :
    ContinuousOn (matrix α d U) (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, traceless (matrix α d U t) := by
  have hc : Continuous (fun q : Icc 0 T × Point => U q.1 q.2) :=
    hu.comp_continuous (continuous_fst.subtypeVal.prodMk continuous_snd)
      (fun q => ⟨q.1.property,trivial⟩)
  have h := MatrixContinuity.strip_gradient (W := fun t : Icc 0 T => U t)
    (GevreyBump.cutoff.smooth.of_le (by simp)) GevreyBump.cutoff.support
    (HeatKernel.coefficient α) h1 hd hc (fun t => hp.range t t.property)
    (fun t z hz => hp.plateau t t.property z (by linarith))
  unfold Gsqg.StripVelocityEarly.matrix
  simp only [LevelVelocity.Kd_matrix,LevelVelocity.Gd]
  exact ⟨continuousOn_iff_continuous_domRestrict.mpr h.1,fun t ht => h.2 ⟨t,ht⟩⟩

end Gsqg.Plane.RealStrip.StripVelocityEarly
