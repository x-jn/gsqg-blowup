module

public import Gsqg.GraphCoupling
public import Gsqg.CompositionSeries

@[expose] public section

/-!
# Common analytic envelopes for strip sources

Apply the exponential weight at a single time to all factors, then
compare each with a frequency majorant independent of time. The
frequency moment is applied after this comparison. Both strip spectra
include their zero atoms.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Gsqg.SourceMajorant
open Mixed GraphFrequency
open Wiener (analytic measurable_analytic analytic_add star starPow sandwich envelope
  measurable_star measurable_envelope measurable_starPow bracket)

abbrev Profile := ℝ → ℝ≥0∞

def moment (μ : Measure ℝ) (f : Profile) : ℝ≥0∞ := ∫⁻ k, (1 + ‖k‖ₑ) * f k ∂μ

variable {μ : Measure ℝ} {f g u v : Profile} {a b d : ℝ≥0∞} {ρ : ℝ}

theorem moment_zero : moment μ 0 = 0 := by simp [moment]

theorem moment_mono (h : f ≤ᵐ[μ] g) : moment μ f ≤ moment μ g :=
  lintegral_mono_ae (h.mono fun _ hk => mul_le_mul_right hk _)

theorem moment_add (hf : Measurable f) (g : Profile) :
    moment μ (f + g) = moment μ f + moment μ g := by
  simp only [moment,Pi.add_apply,mul_add]
  rw [lintegral_add_left ((by fun_prop : Measurable fun k : ℝ => (1:ℝ≥0∞)+‖k‖ₑ).fun_mul hf)]

theorem moment_scale (a : ℝ≥0∞) (hf : Measurable f) :
    moment μ (a • f) = a * moment μ f := by
  simp only [moment,Pi.smul_apply,smul_eq_mul]
  simp_rw [mul_left_comm (1 + ‖_‖ₑ) a]
  rw [lintegral_const_mul _ ((by fun_prop : Measurable fun k : ℝ => (1:ℝ≥0∞)+‖k‖ₑ).fun_mul hf)]

theorem moment_zero_bound (hf : Measurable f) : bracket μ 0 f ≤ moment μ f := by
  rw [Wiener.bracket_eq hf]
  refine lintegral_mono fun k => ?_
  simp only [analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,mul_one,add_mul,one_mul]
  exact le_self_add

variable [SigmaFinite μ]

theorem moment_star (hm : StripMeasure μ) (hf : Measurable f) (hg : Measurable g) :
    moment μ (star μ f g) ≤ moment μ f * moment μ g := by
  let w : Profile := fun k => 1 + ‖k‖ₑ
  have hw : Measurable w := by unfold w; fun_prop
  have ht (h : Profile) : bracket μ 0 (w * h) = moment μ h := by
    simp [Wiener.bracket,Wiener.mass,analytic,moment,w,withDensity_apply]
  have hadd (x y : ℝ) : w (x+y) ≤ w x * w y := by
    have eq (z : ℝ) : Wiener.joint 1 0 1 z = w z := by
      simp [Wiener.joint,analytic,Wiener.horizontal,w,← ofReal_norm,Real.norm_eq_abs]
    simpa only [eq] using Wiener.joint_add 1 (le_refl (0:ℝ)) zero_le_one x y
  rw [← ht,← ht f,← ht g]
  exact (Wiener.bracket_mono (Wiener.weighted_star_le (GraphCoupling.conv hm)
    hf hg hw hw hw hadd) 0).trans (Wiener.bracket_star (GraphCoupling.conv hm) le_rfl _ _)

omit [SigmaFinite μ] in
theorem at_zero (hm : StripMeasure μ) : μ {0} = 1 := by
  rcases hm with rfl|⟨N,hN,rfl⟩ <;> simp

theorem moment_pow (hm : StripMeasure μ) (hf : Measurable f) (n : ℕ) :
    moment μ (starPow μ f n) ≤ moment μ f ^ n := by
  induction n with
  | zero =>
    have hs := CompositionSeries.power_zero (at_zero hm) f
    apply le_trans (moment_mono hs.symm.le)
    change moment μ (({0} : Set ℝ).indicator (fun _ => (1 : ℝ≥0∞))) ≤ _
    unfold moment
    simp_rw [← indicator_mul_right _ (fun k : ℝ => (1 : ℝ≥0∞) + ‖k‖ₑ)]
    rw [lintegral_indicator (measurableSet_singleton 0),lintegral_singleton]
    simp [← ofReal_norm,at_zero hm]
  | succ n ih =>
    rw [starPow,pow_succ]
    exact (moment_star hm (measurable_starPow _ _ _) hf).trans (mul_le_mul_left ih _)

theorem moment_series (hm : StripMeasure μ) (hf : Measurable f) (hs : moment μ f ≤ 1/32) :
    moment μ (envelope μ f) ≤ 2 := by
  have hsmall : (16 : ℝ≥0∞) * moment μ f ≤ 2⁻¹ := by
    refine (mul_le_mul_right hs 16).trans ?_
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]
  rw [← ENNReal.tsum_geometric_two]
  unfold moment envelope
  simp_rw [← ENNReal.tsum_mul_left, mul_left_comm (1 + ‖_‖ₑ) ((16 : ℝ≥0∞)^_)]
  have hw : Measurable fun k : ℝ => (1 : ℝ≥0∞) + ‖k‖ₑ := by fun_prop
  rw [lintegral_tsum (f := fun n k => 16 ^ n * ((1+‖k‖ₑ) * starPow μ f n k))
    (fun n => (measurable_const.fun_mul (hw.fun_mul (measurable_starPow _ _ _))).aemeasurable)]
  refine tsum_le_tsum fun n => ?_
  rw [lintegral_const_mul _ (hw.fun_mul (measurable_starPow _ _ _))]
  refine (mul_le_mul_right (moment_pow hm hf n) _).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ zero_le hsmall n

theorem star_both (hm : StripMeasure μ) (hu : Measurable u) (hv : Measurable v) (a b : ℝ≥0∞) :
    star μ (a • u) (b • v) =ᵐ[μ] (a*b) • star μ u v := by
  apply (withDensity_eq_iff_of_sigmaFinite (measurable_star _ _ _).aemeasurable
    (measurable_const.fun_mul (measurable_star _ _ _)).aemeasurable).mp
  change μ.withDensity (star μ (a • u) (b • v)) = μ.withDensity ((a*b) • star μ u v)
  rw [Wiener.star_spec (GraphCoupling.conv hm),withDensity_smul _ hu,withDensity_smul _ hv,
    withDensity_smul _ (measurable_star _ _ _),Wiener.star_spec (GraphCoupling.conv hm),
    Measure.conv_smul_left,Measure.conv_smul_right,smul_smul]

theorem star_add (hm : StripMeasure μ) (hf : Measurable f) (g u : Profile) :
    star μ (f+g) u =ᵐ[μ] star μ f u + star μ g u := by
  apply (withDensity_eq_iff_of_sigmaFinite (measurable_star _ _ _).aemeasurable
    ((measurable_star _ _ _).add (measurable_star _ _ _)).aemeasurable).mp
  rw [Wiener.star_spec (GraphCoupling.conv hm),withDensity_add_left hf _,
    withDensity_add_left (measurable_star _ _ _) _,Wiener.star_spec (GraphCoupling.conv hm),
    Wiener.star_spec (GraphCoupling.conv hm),Measure.add_conv]

structure Scaled (μ : Measure ℝ) (ρ : ℝ) (f : Profile) (a : ℝ≥0∞) (u : Profile) : Prop where
  left : Measurable f
  right : Measurable u
  bound : analytic ρ * f ≤ᵐ[μ] a • u

theorem Scaled.conv (h : Scaled μ ρ f a u) (i : Scaled μ ρ g b v) (hm : StripMeasure μ)
    (hρ : 0 ≤ ρ) : Scaled μ ρ (star μ f g) (a*b) (star μ u v) :=
  ⟨measurable_star _ _ _,measurable_star _ _ _,
    (Wiener.weighted_star_le (GraphCoupling.conv hm) h.left i.left (measurable_analytic _)
      (measurable_analytic _) (measurable_analytic _) (analytic_add hρ)).trans
      ((CompositionSeries.star_mono (GraphCoupling.conv hm) h.bound i.bound).trans
        (star_both hm h.right i.right a b).le)⟩

theorem Scaled.three {F U : Profile} (h : Scaled μ ρ f a u) (i : Scaled μ ρ g b v)
    (j : Scaled μ ρ F d U) (hm : StripMeasure μ) (hρ : 0 ≤ ρ) :
    Scaled μ ρ (sandwich μ f g F) (a*b*d) (sandwich μ u v U) :=
  (h.conv i hm hρ).conv j hm hρ

theorem Scaled.series (h : Scaled μ ρ f 1 u) (hm : StripMeasure μ) (hρ : 0 ≤ ρ) :
    Scaled μ ρ (envelope μ f) 1 (envelope μ u) := by
  have hp (n : ℕ) : Scaled μ ρ (starPow μ f n) 1 (starPow μ u n) := by
    induction n with
    | zero =>
      refine ⟨measurable_starPow _ _ _,measurable_starPow _ _ _,?_⟩
      filter_upwards [CompositionSeries.power_zero (at_zero hm) f,
        CompositionSeries.power_zero (at_zero hm) u] with k hf hu
      simp only [Pi.mul_apply,one_smul,← hf,← hu]
      by_cases he : k = 0
      · simp [he,analytic]
      · simp [spike_ne _ he]
    | succ n ih =>
      simp only [starPow]
      simpa only [mul_one] using ih.conv h hm hρ
  refine ⟨measurable_envelope _ _,measurable_envelope _ _,?_⟩
  filter_upwards [ae_all_iff.mpr fun n => (hp n).bound] with k hk
  simp only [Pi.mul_apply,one_smul,envelope,← ENNReal.tsum_mul_left] at hk ⊢
  refine tsum_le_tsum fun i => ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (hk i) _

omit [SigmaFinite μ] in
theorem Scaled.mono (h : Scaled μ ρ f a u) (hg : Measurable g)
    (hv : Measurable v) (hf : g ≤ᵐ[μ] f) (hs : a • u ≤ᵐ[μ] b • v) :
    Scaled μ ρ g b v :=
  ⟨hg,hv,by
    filter_upwards [hf,h.bound,hs] with k h₁ h₂ h₃
    exact (mul_le_mul_right h₁ (analytic ρ k)).trans (h₂.trans h₃)⟩

omit [SigmaFinite μ] in
theorem Scaled.relax (h : Scaled μ ρ f a u) (ha : a ≤ b)
    (hv : Measurable v) (hu : u ≤ᵐ[μ] v) : Scaled μ ρ f b v :=
  h.mono h.left hv (Eventually.of_forall fun _ => le_rfl)
    (hu.mono fun _ hk => mul_le_mul' ha hk)

omit [SigmaFinite μ] in
theorem Scaled.unit (h : Scaled μ ρ f a u) : Scaled μ ρ f 1 (a • u) :=
  ⟨h.left,measurable_const.fun_mul h.right,by rw [one_smul]; exact h.bound⟩

omit [SigmaFinite μ] in
theorem Scaled.add (h : Scaled μ ρ f a u) (i : Scaled μ ρ g b v) :
    Scaled μ ρ (f + g) 1 (a • u + b • v) :=
  ⟨h.left.add i.left,h.unit.right.add i.unit.right,by
    rw [one_smul,mul_add]
    filter_upwards [h.bound,i.bound] with k hk hj
    exact add_le_add hk hj⟩

omit [SigmaFinite μ] in
theorem Scaled.mass (h : Scaled μ ρ f a u) :
    bracket μ ρ f ≤ a * moment μ u := by
  rw [Wiener.bracket_eq h.left,← moment_scale (μ := μ) a h.right]
  refine lintegral_mono_ae ?_
  filter_upwards [h.bound] with k hk
  rw [mul_comm]
  exact hk.trans ((one_mul _).symm.trans_le (mul_le_mul_left le_self_add _))

end Gsqg.SourceMajorant
