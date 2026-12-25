module

public import Gsqg.CompositionFirst
public import Gsqg.CompositionDifference
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# Exterior fields need a horizontal moment (Remark 3.15(i))

We first prove the two positive estimates for arbitrary frequency measures.
The example then uses a pure Lebesgue density in the mixed spectrum.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace Gsqg.ExteriorMomentExample
open AnalyticGraph Mixed StarProduct

variable {ρ σ L η : ℝ} {μ : Measure ℝ} {X : Type*} [NormedAddCommGroup X]
  {f : ℝ → X}

theorem derivative_loss (hs : σ < ρ) (k : ℝ) :
    |k| * Real.exp (σ * |k|) ≤ Real.exp (ρ * |k|) / (Real.exp 1 * (ρ - σ)) := by
  have hd : 0 < ρ - σ := sub_pos.mpr hs
  have he : (ρ - σ) * |k| ≤ Real.exp ((ρ - σ) * |k| - 1) := by
    simpa using Real.add_one_le_exp ((ρ - σ) * |k| - 1)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ((ρ - σ) * |k|) * (Real.exp (σ * |k|) * Real.exp 1) := by ring
    _ ≤ Real.exp ((ρ - σ) * |k| - 1) * (Real.exp (σ * |k|) * Real.exp 1) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private theorem joint_one (hL : 0 ≤ L) (ρ k : ℝ) :
    Wiener.joint 1 ρ L k = ENNReal.ofReal (Real.exp (ρ * |k|) * (1 + L * |k|)) := by
  simp only [Wiener.joint, Wiener.analytic, Wiener.horizontal, pow_one,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_add zero_le_one
    (mul_nonneg hL (abs_nonneg k)), ENNReal.ofReal_one]

private theorem mass_control {C : ℝ}
    (h : ∀ᵐ k ∂μ, f k ≠ 0 → Wiener.joint 1 σ L k ≤
      ENNReal.ofReal C * Wiener.joint 0 ρ L k) :
    mass μ 1 σ L f ≤ ENNReal.ofReal C * mass μ 0 ρ L f := by
  rw [mass, mass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [h] with k hk
  by_cases hz : f k = 0
  · simp [hz]
  rw [mul_left_comm]
  exact mul_le_mul_right (hk hz) _

/-- A loss of analytic radius recovers the missing moment with the stated constant. -/
theorem radius_loss (hs : σ < ρ) (hL : 0 ≤ L) (μ : Measure ℝ) (f : ℝ → X) :
    mass μ 1 σ L f ≤ ENNReal.ofReal (1 + L / (Real.exp 1 * (ρ - σ))) * mass μ 0 ρ L f := by
  have hd : 0 < ρ - σ := sub_pos.mpr hs
  apply mass_control
  refine ae_of_all _ fun k _ => ?_
  rw [joint_one hL]
  simp only [Wiener.joint, Wiener.analytic, pow_zero, mul_one]
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.le (abs_nonneg k))
  have hk := mul_le_mul_of_nonneg_left (derivative_loss hs k) hL
  calc
    _ = Real.exp (σ * |k|) + L * (|k| * Real.exp (σ * |k|)) := by ring
    _ ≤ _ := (add_le_add he hk).trans_eq (by ring)

/-- Low-frequency support recovers the moment at the original radius. -/
theorem low_support (h : ∀ᵐ k ∂μ, 1 ≤ L * |k| → f k = 0) (ρ : ℝ) :
    mass μ 1 ρ L f ≤ 2 * mass μ 0 ρ L f := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  apply mass_control
  filter_upwards [h] with k hk
  intro hn
  have h1 : Wiener.horizontal L k ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (lt_of_not_ge (mt hk hn)).le
  simp only [Wiener.joint, pow_one, pow_zero, mul_one]
  rw [mul_comm (ENNReal.ofReal 2)]
  exact mul_le_mul_right ((add_le_add_right h1 1).trans_eq (by norm_num)) _

theorem recover (hs : σ < ρ) (hL : 0 ≤ L) (hf : IsGraph μ 0 ρ L f) :
    IsGraph μ 1 σ L f :=
  ⟨hf.measurable, lt_of_le_of_lt (radius_loss hs hL μ f)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.finite)⟩

/-- One positive-frequency tail before erasing the countable set of integers. -/
def tail : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (fun k => k ^ (-2 : ℝ))

theorem tail_integrable : Integrable tail volume :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).integrable_indicator
    measurableSet_Ioi

theorem tail_nonneg (k : ℝ) : 0 ≤ tail k := by
  by_cases hk : 1 < k
  · rw [tail, indicator_of_mem (mem_Ioi.mpr hk)]
    have : 0 < k := by linarith
    positivity
  simp [tail, hk]

def raw (ρ k : ℝ) := (tail k + tail (-k)) * Real.exp (-(ρ * |k|))

/-- The even density, with zero integer atoms, used for the exterior field. -/
def theta (ρ : ℝ) := ofDensity (raw ρ)

theorem theta_int (ρ : ℝ) (n : ℤ) : theta ρ n = 0 := ofDensity_int _ _

theorem theta_measurable (ρ : ℝ) : Measurable (theta ρ) := by
  have ht : Measurable tail := (by fun_prop : Measurable fun k : ℝ => k ^ (-2 : ℝ)).indicator
    measurableSet_Ioi
  have hr : Measurable (raw ρ) := by unfold raw; fun_prop
  have eq : theta ρ = (range integers)ᶜ.indicator (raw ρ) := by
    funext k
    by_cases hk : k ∈ range integers
    · obtain ⟨n,rfl⟩ := hk
      simp [theta]
    simp [theta, ofDensity, assemble, hk]
  rw [eq]
  exact hr.indicator (countable_range _).measurableSet.compl

theorem theta_nonneg (ρ k : ℝ) : 0 ≤ theta ρ k := by
  by_cases hk : k ∈ range integers
  · obtain ⟨n,rfl⟩ := hk
    simp [theta]
  simpa [theta, ofDensity, assemble, hk, raw] using
    mul_nonneg (add_nonneg (tail_nonneg k) (tail_nonneg (-k))) (Real.exp_pos (-(ρ * |k|))).le

theorem theta_even (ρ k : ℝ) : theta ρ (-k) = theta ρ k := by
  by_cases hk : k ∈ range integers
  · obtain ⟨n,rfl⟩ := hk
    rw [integers_apply, ← Int.cast_neg, theta_int, theta_int]
  have hn : -k ∉ range integers := by
    rintro ⟨n,hn⟩
    apply hk
    exact ⟨-n, by simpa [integers_apply] using congrArg Neg.neg hn⟩
  simp [theta, ofDensity, assemble, hk, hn, raw, add_comm]

theorem weighted_ae (ρ : ℝ) :
    (fun k => theta ρ k * Real.exp (ρ * |k|)) =ᵐ[volume] fun k => tail k + tail (-k) := by
  filter_upwards [assemble_ae (raw ρ) 0] with k hk
  change theta ρ k = _ at hk
  rw [hk, raw, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

theorem weighted_integrable (ρ : ℝ) :
    Integrable (fun k => theta ρ k * Real.exp (ρ * |k|)) mixed := by
  apply integrable_mixed_iff.mpr
  exact ⟨(tail_integrable.add tail_integrable.comp_neg).congr (weighted_ae ρ).symm,
    by simp [theta_int]⟩

theorem no_moment (ρ : ℝ) :
    ¬ Integrable (fun k => |k| * (theta ρ k * Real.exp (ρ * |k|))) volume := by
  intro h
  have hr : IntegrableOn (fun k : ℝ => k ^ (-1 : ℝ)) (Ioi 1) := by
    refine h.integrableOn.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (weighted_ae ρ)]
      with k hk he
    have hp : 0 < k := lt_trans zero_lt_one (mem_Ioi.mp hk)
    have hn : -k ∉ Ioi (1 : ℝ) := show ¬ 1 < -k by linarith
    rw [he, abs_of_pos hp, tail, indicator_of_mem hk, indicator_of_notMem hn, add_zero]
    conv_lhs => lhs; rw [← Real.rpow_one k]
    rw [← Real.rpow_add hp]
    norm_num
  exact (lt_irrefl _) ((integrableOn_Ioi_rpow_iff zero_lt_one).mp hr)

theorem theta_graph (ρ L : ℝ) : IsGraph mixed 0 ρ L (theta ρ) := by
  refine ⟨(theta_measurable ρ).aestronglyMeasurable, ?_⟩
  have h := hasFiniteIntegral_iff_eNorm.mp (weighted_integrable ρ).hasFiniteIntegral
  simpa only [mass, Wiener.joint, Wiener.analytic, pow_zero, mul_one, eNorm_mul,
    ← ofReal_norm (Real.exp _), Real.norm_of_nonneg (Real.exp_pos _).le] using h

theorem weighted_one {u : ℝ → ℝ} (hL : 0 ≤ L) (hu : IsGraph mixed 1 ρ L u) :
    Integrable (fun k => u k * Real.exp (ρ * |k|) * (1 + L * |k|)) volume := by
  have hm : Measurable (fun k : ℝ => Real.exp (ρ * |k|) * (1 + L * |k|)) := by fun_prop
  have hi : Integrable (fun k => u k * (Real.exp (ρ * |k|) * (1 + L * |k|))) mixed := by
    refine ⟨hu.measurable.mul hm.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    convert hu.finite using 1
    apply lintegral_congr
    intro k
    rw [eNorm_mul, joint_one hL, ← ofReal_norm, ← ofReal_norm,
      Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp (ρ * |k|) * (1 + L * |k|))]
  simpa only [mul_assoc] using (integrable_mixed_iff.mp hi).1

/-- A cosine of amplitude η shifts the spectrum by one in either direction. -/
def shifted (ρ η k : ℝ) := η / 2 * (theta ρ (k-1) + theta ρ (k+1))

theorem shifted_int (ρ η : ℝ) (n : ℤ) : shifted ρ η n = 0 := by
  have h₁ := theta_int ρ (n - 1)
  have h₂ := theta_int ρ (n + 1)
  rw [Int.cast_sub, Int.cast_one] at h₁
  rw [Int.cast_add, Int.cast_one] at h₂
  rw [shifted, h₁, h₂, add_zero, mul_zero]

theorem shifted_integrable (hρ : 0 ≤ ρ) (η : ℝ) :
    Integrable (shifted ρ η) mixed := by
  have hi := (integrable_mixed_iff.mp ((theta_graph ρ 1).integrable hρ)).1
  refine integrable_mixed_iff.mpr ⟨?_, by simp [shifted_int]⟩
  have h (x : ℝ) : Integrable (fun k => theta ρ (k+x)) volume :=
    (measurePreserving_add_right volume x).integrable_comp_of_integrable hi
  unfold shifted
  simpa only [sub_eq_add_neg, Pi.add_apply] using ((h (-1)).add (h 1)).const_mul (η/2)

theorem shifted_infinite (hρ : 0 ≤ ρ) (hη : 0 < η) (hL : 0 < L) :
    mass mixed 1 ρ L (shifted ρ η) = ⊤ := by
  by_contra hc
  have hi := weighted_one hL.le (show IsGraph mixed 1 ρ L (shifted ρ η) from
    ⟨(shifted_integrable hρ η).aestronglyMeasurable, lt_top_iff_ne_top.mpr hc⟩)
  have ht := (measurePreserving_add_right volume (1 : ℝ)).integrable_comp_of_integrable hi
  apply no_moment ρ
  rw [← integrable_const_mul_iff (c := L * (η / 2)) (isUnit_iff_ne_zero.mpr (by positivity))]
  have hm := theta_measurable ρ
  refine (ht.const_mul (Real.exp ρ * (1 + L))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun k => ?_)
  have hp := theta_nonneg ρ k
  have hb : η / 2 * theta ρ k ≤ shifted ρ η (k+1) := by
    rw [shifted, add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (theta_nonneg _ _)) (by positivity)
  have hd : |k| ≤ 1 + |k+1| := by
    simpa [add_comm] using abs_sub (k+1) 1
  have he : Real.exp (ρ * |k|) ≤ Real.exp ρ * Real.exp (ρ * |k+1|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hd hρ).trans_eq (by ring))
  have hw : L * |k| ≤ (1 + L) * (1 + L * |k+1|) := by
    exact (mul_le_mul_of_nonneg_left hd hL.le).trans (by
      nlinarith [mul_nonneg (sq_nonneg L) (abs_nonneg (k+1))])
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ = (η / 2 * theta ρ k) * Real.exp (ρ * |k|) * (L * |k|) := by ring
    _ ≤ shifted ρ η (k+1) * (Real.exp ρ * Real.exp (ρ * |k+1|)) *
        ((1 + L) * (1 + L * |k+1|)) :=
      mul_le_mul (mul_le_mul hb he (Real.exp_pos _).le (le_trans (by positivity) hb))
        hw (by positivity) (mul_nonneg (le_trans (by positivity) hb) (by positivity))
    _ = _ := by simp only [Function.comp_apply]; ring

section Inversion

private theorem complex_integrable {u : ℝ → ℝ} (h : Integrable u μ) :
    Integrable (fun k => (u k : ℂ)) μ := h.ofReal

private theorem from_volume {u : ℝ → ℝ} (h : Integrable u mixed)
    (hz : ∀ n : ℤ, u n = 0) (x : ℝ) :
    synth mixed (fun k => (u k : ℂ)) x =
      ∫ k : ℝ, Complex.exp (↑(k*x) * Complex.I) * (u k : ℂ) := by
  rw [synth, integral_mixed (Push.integrable_phase (S := fun k => k) (complex_integrable h) measurable_id x)]
  simp [hz]

/-- Reality follows by reflection in the Lebesgue part of the spectrum. -/
theorem real_theta (hρ : 0 ≤ ρ) (x : ℝ) :
    ((synth mixed (fun k => (theta ρ k : ℂ)) x).re : ℂ) =
      synth mixed (fun k => (theta ρ k : ℂ)) x := by
  rw [from_volume ((theta_graph ρ 1).integrable hρ) (theta_int ρ)]
  apply Complex.conj_eq_iff_re.mp
  rw [← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  simp [theta_even, ← Complex.exp_conj]

private theorem translate (ρ x a : ℝ) :
    (∫ k : ℝ, Complex.exp (↑(k*x) * Complex.I) * (theta ρ (k-a) : ℂ)) =
      Complex.exp (↑(a*x) * Complex.I) *
        ∫ k : ℝ, Complex.exp (↑(k*x) * Complex.I) * (theta ρ k : ℂ) := by
  conv_lhs => rw [← integral_add_right_eq_self _ a]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  dsimp only
  rw [add_sub_cancel_right, add_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

set_option maxHeartbeats 400000 in
/-- Formula for the transform of the composition difference, including the integer atoms. -/
theorem modulation (hρ : 0 ≤ ρ) (η x : ℝ) :
    synth mixed (fun k => (shifted ρ η k : ℂ)) x =
      (η : ℂ) * Real.cos x * synth mixed (fun k => (theta ρ k : ℂ)) x := by
  have ht := (theta_graph ρ 1).integrable hρ
  rw [from_volume ht (theta_int ρ), from_volume (shifted_integrable hρ η) (shifted_int ρ η)]
  let u (a k : ℝ) := Complex.exp (↑(k*x) * Complex.I) * (theta ρ (k-a) : ℂ)
  have hu (a : ℝ) : Integrable (u a) volume := by
    have hi : Integrable (fun k => theta ρ (k-a)) volume := by
      simpa only [sub_eq_add_neg] using (integrable_mixed_iff.mp ht).1.comp_add_right (-a)
    exact Push.integrable_phase (S := fun k => k) (complex_integrable hi) measurable_id x
  have eq : (fun k : ℝ => Complex.exp (↑(k*x) * Complex.I) * (shifted ρ η k : ℂ)) =
      fun k => ((η : ℂ) / 2) * (u 1 k + u (-1) k) := by
    funext k
    simp only [u, shifted, sub_neg_eq_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_add]
    ring
  rw [eq, integral_const_mul, integral_add (hu _) (hu _)]
  unfold u
  rw [translate, translate, Complex.ofReal_cos, Complex.cos]
  simp only [one_mul, Complex.ofReal_neg, neg_mul]
  ring

/-- No other integrable representative of the difference can have finite first moment. -/
theorem no_representative (hρ : 0 ≤ ρ) (hη : 0 < η) (hL : 0 < L)
    {u : ℝ → ℂ} (hu : Integrable u mixed)
    (he : ∀ x, synth mixed u x =
      (η : ℂ) * Real.cos x * synth mixed (fun k => (theta ρ k : ℂ)) x) :
    mass mixed 1 ρ L u = ⊤ := by
  have ha := synth_injective_ae hu (complex_integrable (shifted_integrable hρ η))
    (funext fun x => (he x).trans (modulation hρ η x).symm)
  rw [← shifted_infinite hρ hη hL]
  apply lintegral_congr_ae
  filter_upwards [ha] with k hk
  simp only [hk, ← ofReal_norm, Complex.norm_real]

end Inversion

open scoped Gsqg.CompositionCauchy
open CompositionCauchy (disc_inclusion)
open ExteriorJets (discs)
open ModeLeibniz (profile)
open CompositionFirst (part)
open VerticalJet (Jet)
open Metric

section Field

/-- An entire vertical profile, linear in its second variable. -/
def field (ρ : ℝ) : CompositionCauchy.Field :=
  CompositionCauchy.Field.ofFunction (fun k z => z * (theta ρ k : ℂ))
    (fun _ _ => by have := theta_measurable ρ; fun_prop)
    (fun _ => by fun_prop)
    (fun _ => by fun_prop)

theorem hat (ρ k : ℝ) {z : ℂ} (hz : z ∈ discs) :
    (field ρ).hat k z = z * (theta ρ k : ℂ) :=
  Compactness.rep_of_mem _ hz

theorem value (ρ x : ℝ) {z : ℂ} (hz : z ∈ discs) :
    (field ρ).value mixed x z = z * synth mixed (fun k => (theta ρ k : ℂ)) x := by
  rw [synth, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  dsimp only
  rw [hat ρ k hz, smul_eq_mul]
  ring

theorem real_value (hρ : 0 ≤ ρ) (x y : ℝ) (hy : (y : ℂ) ∈ discs) :
    (field ρ).value mixed x y =
      ((y * (synth mixed (fun k => (theta ρ k : ℂ)) x).re : ℝ) : ℂ) := by
  rw [value ρ x hy, Complex.ofReal_mul, real_theta hρ]

private def vertical : C(discs, ℂ) := ⟨Subtype.val,continuous_subtypeVal⟩

private theorem psi (ρ k : ℝ) :
    (field ρ).ψ k = ‖vertical‖ * theta ρ k := by
  have eq : (field ρ).data k = (theta ρ k : ℂ) • vertical := by
    ext z
    change (z : ℂ) * (theta ρ k : ℂ) = (theta ρ k : ℂ) * (z : ℂ)
    exact mul_comm ..
  rw [CompositionCauchy.Field.ψ, eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (theta_nonneg ..), mul_comm]

theorem epsilon (ρ L : ℝ) : IsGraph mixed 0 ρ L (field ρ).ψ := by
  refine ⟨(field ρ).ψ_measurable.aestronglyMeasurable, ?_⟩
  have h : ∀ᵐ k ∂mixed, ‖(field ρ).ψ k‖ ≤ ‖vertical‖ * ‖theta ρ k‖ :=
    ae_of_all _ fun k => by
      rw [psi, norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
  exact lt_of_le_of_lt (mass_map_le (norm_nonneg _) h)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (theta_graph ρ L).finite)

theorem epsilon_one (ρ : ℝ) (hL : 0 < L) :
    mass mixed 1 ρ L (field ρ).ψ = ⊤ := by
  by_contra he
  have h := weighted_one hL.le (show IsGraph mixed 1 ρ L (field ρ).ψ from
    ⟨(field ρ).ψ_measurable.aestronglyMeasurable, lt_top_iff_ne_top.mpr he⟩)
  have hz : (1 : ℂ) ∈ discs := Or.inl (mem_closedBall_self (by norm_num))
  apply no_moment ρ
  rw [← integrable_const_mul_iff (c := L) (isUnit_iff_ne_zero.mpr hL.ne')]
  have hm := theta_measurable ρ
  refine h.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun k => ?_)
  have hp := theta_nonneg ρ k
  have hb := (field ρ).hat_bound k hz
  rw [hat ρ k hz, one_mul, Complex.norm_real, Real.norm_of_nonneg hp] at hb
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ = theta ρ k * Real.exp (ρ * |k|) * (L * |k|) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
      (le_add_of_nonneg_left zero_le_one) (by positivity)
      (mul_nonneg ((field ρ).ψ_nonneg k) (Real.exp_pos _).le)

end Field

section Graph

/-- A vertical jet with constant value and zero first derivative. -/
public def flat (E : Set ℝ) (b : ℂ) : Jet E 1 :=
  VerticalJet.mk E 1 (fun i => if i = 0 then ContinuousMap.const E b else 0) (by
    intro i y hy
    fin_cases i
    change HasDerivWithinAt (Compactness.rep (ContinuousMap.const E b))
      (Compactness.rep (0 : C(E,ℂ)) y) E y
    rw [VerticalJet.rep_zero]
    exact (hasDerivWithinAt_const y E b).congr_of_mem
      (fun _ ht => Compactness.rep_of_mem _ ht) hy)

public def two {Y : Type*} [AddZeroClass Y] (v : Y) : ℝ → Y :=
  ({1} : Set ℝ).indicator (fun _ => v) + ({-1} : Set ℝ).indicator (fun _ => v)

private theorem unit_pos : mixed {1} = 1 := by simpa using mixed_singleton 1
private theorem unit_neg : mixed {-1} = 1 := by simpa using mixed_singleton (-1)

private theorem two_integrable (v : X) : Integrable (two v) mixed := by
  have h {a : ℝ} (ha : mixed {a} = 1) :
      Integrable (({a} : Set ℝ).indicator (fun _ => v)) mixed :=
    (integrableOn_const (by simp [ha])).integrable_indicator (measurableSet_singleton a)
  exact (h unit_pos).add (h unit_neg)

private theorem two_mass (a : ℕ) (ρ L : ℝ) (v : X) :
    mass mixed a ρ L (two v) = 2 * (‖v‖ₑ * Wiener.joint a ρ L 1) := by
  let u := fun _ : ℝ => ‖v‖ₑ * Wiener.joint a ρ L 1
  have hu : Measurable u := measurable_const
  have h : (fun k => ‖two v k‖ₑ * Wiener.joint a ρ L k) =
      fun k => ({1} : Set ℝ).indicator u k + ({-1} : Set ℝ).indicator u k := by
    funext k
    by_cases h : k = 1
    · norm_num [two, u, h]
    by_cases j : k = -1
    · norm_num [two, u, j, Wiener.joint, Wiener.analytic, Wiener.horizontal]
    simp [two,h,j]
  rw [mass, h, lintegral_add_left (hu.indicator (measurableSet_singleton _))]
  unfold u
  rw [lintegral_indicator_const (measurableSet_singleton _),
    lintegral_indicator_const (measurableSet_singleton _),unit_pos,unit_neg,mul_one,two_mul]

def cosine (E : Set ℝ) (η : ℝ) : ℝ → Jet E 1 :=
  two (flat E (η / 2 : ℝ))

theorem cosine_graph (E : Set ℝ) [CompactSpace E] (η ρ L : ℝ) :
    IsGraph mixed 1 ρ L (cosine E η) := by
  refine ⟨(two_integrable _).aestronglyMeasurable, ?_⟩
  rw [cosine, two_mass, Wiener.joint, Wiener.analytic, Wiener.horizontal, pow_one]
  exact ENNReal.mul_lt_top (by norm_num)
    (ENNReal.mul_lt_top eNorm_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)))

private theorem part_cosine (E : Set ℝ) [CompactSpace E] (η : ℝ) :
    part 0 (cosine E η) = two (ContinuousMap.const E (↑(η/2 : ℝ) : ℂ)) := by
  funext k
  by_cases h : k = 1
  · norm_num [part, cosine, two, h, flat]
  by_cases j : k = -1
  · norm_num [part, cosine, two, j, flat]
  simp [part, cosine, two, h, j]

theorem cosine_small (E : Set ℝ) [CompactSpace E] (hη : 0 < η)
    (hs : η ≤ Real.exp (-ρ) / 32) (L : ℝ) : CompositionFirst.Small mixed ρ L (cosine E η) := by
  rw [CompositionFirst.Small, part_cosine, two_mass]
  have hn : ‖ContinuousMap.const E (↑(η/2 : ℝ) : ℂ)‖ ≤ η/2 :=
    (ContinuousMap.norm_le _ (by positivity)).mpr fun _ => by
      rw [ContinuousMap.const_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [Wiener.joint, Wiener.analytic, abs_one, mul_one, pow_zero]
  rw [← ofReal_norm, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 2 * (η / 2 * Real.exp ρ) := by gcongr
    _ = η * Real.exp ρ := by ring
    _ ≤ Real.exp (-ρ) / 32 * Real.exp ρ :=
      mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
    _ = _ := by rw [div_mul_eq_mul_div, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

end Graph

theorem cosine_synth (E : Set ℝ) [CompactSpace E] (η x : ℝ) (y : E) :
    synth mixed (part 0 (cosine E η)) x y = (η : ℂ) * Real.cos x := by
  rw [part_cosine]
  let v := ContinuousMap.const E (↑(η/2 : ℝ) : ℂ)
  let phase (k : ℝ) := Complex.exp (↑(k*x) * Complex.I)
  let term (u : ℝ) := ({u} : Set ℝ).indicator (fun _ => phase u • v)
  have it {u : ℝ} (hu : mixed {u} = 1) : Integrable (term u) mixed :=
    (integrableOn_const (by simp [hu])).integrable_indicator (measurableSet_singleton u)
  have ev {u : ℝ} (hu : mixed {u} = 1) : (∫ k, term u k ∂mixed) = phase u • v := by
    unfold term
    rw [integral_indicator (measurableSet_singleton _), integral_singleton]
    simp [measureReal_def, hu]
  have e : (fun k => phase k • two v k) = term 1 + term (-1) := by
    funext k
    have aux (u : ℝ) :
        phase k • (({u} : Set ℝ).indicator (fun _ => v) k) = term u k := by
      by_cases h : k = u
      · subst k
        simp [term]
      · simp [term, h]
    simp only [two, Pi.add_apply, smul_add, aux]
  change (∫ k, phase k • two v k ∂mixed) y = _
  rw [e, integral_add' (it unit_pos) (it unit_neg), ev unit_pos, ev unit_neg,
    Complex.ofReal_cos, Complex.cos]
  simp only [add_apply, smul_apply, v, phase, smul_eq_mul,
    ContinuousMap.const_apply, Complex.ofReal_div, Complex.ofReal_ofNat, one_mul,
    Complex.ofReal_neg, neg_mul]
  ring

section Full

variable {δ : ℝ}
open CompositionDifference (Composed)

theorem epsilon_eq_zero (P : CompositionCauchy.Field) (μ : Measure ℝ) (ρ L : ℝ) :
    mass μ 0 ρ L P.ψ = Wiener.bracket μ ρ (fun k => ENNReal.ofReal (P.ψ k)) := by
  rw [mass_bracket P.ψ_measurable.aestronglyMeasurable]
  congr 1
  funext k
  rw [pow_zero, mul_one, ← ofReal_norm, Real.norm_of_nonneg (P.ψ_nonneg k)]

/-- Exact epsilon-bound in the notation of Remark 3.15(i). -/
theorem radius_bracket (P : CompositionCauchy.Field) (μ : Measure ℝ)
    (hs : σ < ρ) (hL : 0 ≤ L) :
    Wiener.bracket μ σ (fun k => (1 + Wiener.horizontal L k) * ENNReal.ofReal (P.ψ k)) ≤
      ENNReal.ofReal (1 + L / (Real.exp 1 * (ρ - σ))) *
      Wiener.bracket μ ρ (fun k => ENNReal.ofReal (P.ψ k)) := by
  rw [← CompositionFirst.epsilon_eq, ← epsilon_eq_zero P μ ρ L]
  exact radius_loss hs hL μ P.ψ

theorem low_bracket (P : CompositionCauchy.Field) (ρ : ℝ)
    (h : ∀ᵐ k ∂μ, 1 ≤ L * |k| → P.ψ k = 0) :
    Wiener.bracket μ ρ (fun k => (1 + Wiener.horizontal L k) * ENNReal.ofReal (P.ψ k)) ≤
      2 * Wiener.bracket μ ρ (fun k => ENNReal.ofReal (P.ψ k)) := by
  rw [← CompositionFirst.epsilon_eq, ← epsilon_eq_zero P μ ρ L]
  exact low_support h ρ

private theorem value_composed (he : δ ≤ 1/10) (hρ : 0 ≤ ρ)
    {Z U : ℝ → C(profile δ,ℂ)} (hu : Composed (field ρ) he mixed ρ Z U)
    (hs : CompositionDifference.size mixed ρ Z ≤ 1/32)
    (x : ℝ) (y : profile δ) :
    synth mixed U x y = ((y : ℂ) + synth mixed Z x y) *
      synth mixed (fun k => (theta ρ k : ℂ)) x := by
  rw [hu.value]
  apply value
  apply disc_inclusion he y.property
  apply mem_closedBall.mpr
  rw [dist_eq_norm, add_sub_cancel_left]
  exact (CompositionSeries.small_graph hρ hs x y).le

private theorem mass_eval (U : ℝ → C(profile δ,ℂ)) (y : profile δ) (ρ L : ℝ) :
    mass mixed 1 ρ L (fun k => U k y) ≤ mass mixed 1 ρ L U := by
  apply lintegral_mono
  intro k
  apply mul_le_mul_left
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((U k).norm_coe_le_norm y)

set_option maxHeartbeats 600000 in
/-- Exact difference for every pair of outputs of Proposition 3.14(a), independent of
the choice of representatives, and divergence for their full C⁰-valued difference. -/
theorem composed_difference (hd : 0 ≤ δ) (he : δ ≤ 1/10)
    (hρ : 0 ≤ ρ) (hL : 0 < L) (hη : 0 < η) (hs : η ≤ Real.exp (-ρ) / 32)
    {U V : ℝ → C(profile δ,ℂ)}
    (hu : Composed (field ρ) he mixed ρ (part 0 (cosine (profile δ) η)) U)
    (hv : Composed (field ρ) he mixed ρ 0 V) :
    (∀ x y, synth mixed (U-V) x y =
      (η : ℂ) * Real.cos x * synth mixed (fun k => (theta ρ k : ℂ)) x) ∧
    (∀ᵐ k ∂mixed, ∀ y, (U-V) k y = (shifted ρ η k : ℂ)) ∧
    mass mixed 1 ρ L (U-V) = ⊤ := by
  have hz := (CompositionFirst.small_iff (cosine_graph (profile δ) η ρ L)).mp
    (cosine_small _ hη hs L)
  have hw : CompositionDifference.size mixed ρ (0 : ℝ → C(profile δ,ℂ)) ≤ 1/32 := by
    simp [CompositionDifference.size, Wiener.bracket, Wiener.mass]
  have hy (x : ℝ) (y : profile δ) : synth mixed (U-V) x y =
      (η : ℂ) * Real.cos x * synth mixed (fun k => (theta ρ k : ℂ)) x := by
    rw [CompositionFirst.synthesis_sub hu.integrable hv.integrable, sub_apply,
      value_composed he hρ hu hz, value_composed he hρ hv hw, cosine_synth]
    have z : synth mixed (0 : ℝ → C(profile δ,ℂ)) x = 0 := by simp [synth]
    rw [z, zero_apply]
    ring
  have hi : Integrable (U-V) mixed := hu.integrable.sub hv.integrable
  have hall : ∀ᵐ k ∂mixed, ∀ y, (U-V) k y = (shifted ρ η k : ℂ) := by
    let T : ℂ →L[ℂ] C(profile δ,ℂ) := ContinuousLinearMap.const ℂ (profile δ)
    have hi' := complex_integrable (shifted_integrable hρ η)
    have ha := synth_injective_ae hi (T.integrable_comp hi') (by
      funext x
      rw [synth_map T hi', modulation hρ η]
      ext y
      exact hy x y)
    filter_upwards [ha] with k hk
    rw [hk]
    exact fun _ => rfl
  refine ⟨hy, hall, ?_⟩
  let y : profile δ := ⟨1, Or.inl (show (1 : ℝ) ∈ Icc (1-δ) (1+δ) from ⟨by linarith, by linarith⟩)⟩
  have hm := mass_eval (U-V) y ρ L
  have eq : mass mixed 1 ρ L (fun k => (U-V) k y) = mass mixed 1 ρ L (shifted ρ η) := by
    apply lintegral_congr_ae
    filter_upwards [hall] with k hk
    simp only [hk y, ← ofReal_norm, Complex.norm_real]
  rw [eq, shifted_infinite hρ hη hL] at hm
  exact top_unique hm

set_option maxHeartbeats 600000 in
/-- Remark 3.15(i) on the actual two bands and the mixed measure. All graph inputs
are real, small and have finite first-order norms. The weaker conclusion of (b)
holds on this example, but even the vertically undifferentiated first norm diverges. -/
theorem nl_N4rem_i (hd : 0 ≤ δ) (he : δ ≤ 1/10)
    (hρ : 0 ≤ ρ) (hL : 0 < L) (hη : 0 < η) (hs : η ≤ Real.exp (-ρ) / 32) :
    let Z := cosine (profile δ) η
    let ε := Wiener.bracket mixed ρ (fun k => ENNReal.ofReal ((field ρ).ψ k))
    ε < ⊤ ∧ mass mixed 1 ρ L (field ρ).ψ = ⊤ ∧
    IsGraph mixed 1 ρ L Z ∧ CompositionFirst.Small mixed ρ L Z ∧
    (∀ x y, synth mixed (part 0 Z) x y = (η : ℂ) * Real.cos x) ∧
    IsGraph mixed 1 ρ L (0 : ℝ → Jet (profile δ) 1) ∧
    CompositionFirst.Small mixed ρ L (0 : ℝ → Jet (profile δ) 1) ∧
    ∃ U V, Composed (field ρ) he mixed ρ (part 0 Z) U ∧
      Composed (field ρ) he mixed ρ 0 V ∧
      CompositionDifference.Difference mixed ρ ε (part 0 Z) 0 U V ∧
      (∀ x y, synth mixed (U-V) x y =
        (η : ℂ) * Real.cos x * synth mixed (fun k => (theta ρ k : ℂ)) x) ∧
      (∀ᵐ k ∂mixed, ∀ y, (U-V) k y = (shifted ρ η k : ℂ)) ∧
      mass mixed 1 ρ L (U-V) = ⊤ := by
  have hz := cosine_graph (profile δ) η ρ L
  have sz := cosine_small (profile δ) hη hs L
  have hw : IsGraph mixed 1 ρ L (0 : ℝ → Jet (profile δ) 1) :=
    ⟨aestronglyMeasurable_zero, by simp [mass, ← ofReal_norm]⟩
  have sw : CompositionFirst.Small mixed ρ L (0 : ℝ → Jet (profile δ) 1) := by
    simp [CompositionFirst.Small, part, mass]
  have hp := (epsilon ρ L).finite
  rw [epsilon_eq_zero] at hp
  refine ⟨hp, epsilon_one ρ hL, hz, sz, cosine_synth _ _, hw, sw, ?_⟩
  have sz' := (CompositionFirst.small_iff hz).mp sz
  have sw' : CompositionDifference.size mixed ρ (0 : ℝ → C(profile δ,ℂ)) ≤ 1/32 := by
    simpa only [CompositionDifference.size, part, Pi.zero_apply, map_zero] using
      (CompositionFirst.small_iff hw).mp sw
  obtain ⟨U,V,hu,hv,hb⟩ := CompositionDifference.nl_N4b (field ρ) he (Or.inl rfl) hρ
    (CompositionFirst.graph_part hz 0).measurable aestronglyMeasurable_zero sz' sw' hp
  exact ⟨U,V,hu,hv,hb,composed_difference hd he hρ hL hη hs hu hv⟩

/-- Evaluation on either band rules out any better jet-valued representative.
This uses Fourier uniqueness for the mixed measure. -/
private theorem no_jet (hρ : 0 ≤ ρ) (y : profile δ) {u : ℝ → ℝ} (hi : Integrable u mixed)
    (hm : mass mixed 1 ρ L u = ⊤) {H : ℝ → Jet (profile δ) 1} (hh : IsGraph mixed 1 ρ L H)
    (he : ∀ x, synth mixed (part 0 H) x y = synth mixed (fun k => (u k : ℂ)) x) : False := by
  let T := ContinuousMap.evalCLM ℂ (M := ℂ) y
  have hg := CompositionFirst.graph_part hh 0
  have ha := synth_injective_ae (T.integrable_comp (hg.integrable hρ)) (complex_integrable hi)
    (by
      funext x
      rw [synth_map T (hg.integrable hρ)]
      exact he x)
  have eq : mass mixed 1 ρ L (fun k => part 0 H k y) = mass mixed 1 ρ L u := by
    apply lintegral_congr_ae
    filter_upwards [ha] with k hk
    change part 0 H k y = (u k : ℂ) at hk
    simp only [hk, ← ofReal_norm, Complex.norm_real]
  exact ((mass_eval (part 0 H) y ρ L).trans_lt hg.finite).ne (eq.trans hm)

/-- The single-output inequality in (d) also fails with only the zeroth
field norm, already on the zero graph. -/
theorem single_fails (hd : 0 ≤ δ) (hρ : 0 ≤ ρ) (hL : 0 < L) :
    ¬ ∃ H : ℝ → Jet (profile δ) 1, IsGraph mixed 1 ρ L H ∧
      CompositionFirst.Represents (field ρ) mixed 0 H := by
  rintro ⟨H,hH,he⟩
  have hinf : mass mixed 1 ρ L (theta ρ) = ⊤ := by
    by_contra h
    have hc : ∀ᵐ k ∂mixed, ‖(field ρ).ψ k‖ ≤ ‖vertical‖ * ‖theta ρ k‖ :=
      ae_of_all _ fun k => by
        rw [psi, norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
    exact (lt_of_le_of_lt (mass_map_le (norm_nonneg _) hc)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr h))).ne (epsilon_one ρ hL)
  let y : profile δ := ⟨1, Or.inl (show (1 : ℝ) ∈ Icc (1-δ) (1+δ) from ⟨by linarith, by linarith⟩)⟩
  apply no_jet hρ y ((theta_graph ρ L).integrable hρ) hinf hH
  intro x
  have hzero : synth mixed (part 0 (0 : ℝ → Jet (profile δ) 1)) x y = 0 := by simp [synth, part]
  have hz : (1 : ℂ) ∈ discs := Or.inl (mem_closedBall_self (by norm_num))
  rw [he x y, hzero, add_zero]
  change (field ρ).value mixed x ((1 : ℝ) : ℂ) = _
  rw [Complex.ofReal_one, value ρ x hz, one_mul]

/-- The full (1,1) norm cannot be saved by choosing another representative
of the difference of the physical compositions. -/
theorem difference_fails (hd : 0 ≤ δ) (he : δ ≤ 1/10)
    (hρ : 0 ≤ ρ) (hL : 0 < L) (hη : 0 < η) (hs : η ≤ Real.exp (-ρ) / 32) :
    ¬ ∃ H : ℝ → Jet (profile δ) 1, IsGraph mixed 1 ρ L H ∧
      ∀ x : ℝ, ∀ y : profile δ, synth mixed (part 0 H) x y =
        (field ρ).value mixed x ((y : ℂ) + (η : ℂ) * Real.cos x) -
        (field ρ).value mixed x y := by
  rintro ⟨H,hH,hx⟩
  let y : profile δ := ⟨1, Or.inl (show (1 : ℝ) ∈ Icc (1-δ) (1+δ) from ⟨by linarith, by linarith⟩)⟩
  apply no_jet hρ y (shifted_integrable hρ η) (shifted_infinite hρ hη hL) hH
  intro x
  have hsmall := (CompositionFirst.small_iff (cosine_graph (profile δ) η ρ L)).mp
    (cosine_small _ hη hs L)
  have ha : (y : ℂ) + (η : ℂ) * Real.cos x ∈ discs := by
    apply disc_inclusion he y.property
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, ← cosine_synth (profile δ) η x y]
    exact (CompositionSeries.small_graph hρ hsmall x y).le
  have hb : (y : ℂ) ∈ discs :=
    disc_inclusion he y.property (mem_closedBall_self (by norm_num))
  rw [hx, value ρ x ha, value ρ x hb, modulation hρ η x]
  ring

/-- After decreasing the radius one can apply both estimates of Proposition 3.14(d)
to the same pair of graphs. The two field norms are related by the sharp
elementary exponential bound. -/
theorem recovered_composition [SigmaFinite μ] (P : CompositionCauchy.Field)
    (hm : GraphFrequency.StripMeasure μ) (hd : 0 < δ) (he : δ ≤ 1/10)
    (hs : σ < ρ) (hσ : 0 ≤ σ) (hL : 0 ≤ L)
    (hp : Wiener.bracket μ ρ (fun k => ENNReal.ofReal (P.ψ k)) < ⊤)
    {z w : ℝ → Jet (profile δ) 1}
    (hz : IsGraph μ 1 ρ L z) (hw : IsGraph μ 1 ρ L w)
    (sz : CompositionFirst.Small μ ρ L z) (sw : CompositionFirst.Small μ ρ L w) :
    let S := @CompositionFirst.size μ σ L (Jet (profile δ) 1) _
    let C := 8 * CompositionFirst.bound * CompositionFirst.size μ σ L P.ψ
    mass μ 1 σ L P.ψ < ⊤ ∧
    mass μ 1 σ L P.ψ ≤ ENNReal.ofReal (1 + L / (Real.exp 1 * (ρ - σ))) *
      Wiener.bracket μ ρ (fun k => ENNReal.ofReal (P.ψ k)) ∧
    ∃ U V, IsGraph μ 1 σ L U ∧ IsGraph μ 1 σ L V ∧
      CompositionFirst.Represents P μ z U ∧ CompositionFirst.Represents P μ w V ∧
      S U ≤ C * (1 + S z)^2 ∧ S V ≤ C * (1 + S w)^2 ∧
      IsGraph μ 1 σ L (U-V) ∧ S (U-V) ≤ C * (1 + S z + S w)^2 * S (z-w) := by
  have h := radius_loss hs hL μ P.ψ
  rw [epsilon_eq_zero] at h
  have hf := h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp)
  refine ⟨hf, h, CompositionFirst.first P he hm hσ hL hd hf (hz.mono le_rfl hs.le)
    (hw.mono le_rfl hs.le) ?_ ?_⟩
  · exact (mass_mono (a := 0) le_rfl hs.le μ L (part 0 z)).trans sz
  · exact (mass_mono (a := 0) le_rfl hs.le μ L (part 0 w)).trans sw

end Full

end Gsqg.ExteriorMomentExample
