module

public import Gsqg.Plane.Seed.KernelDefs

/-!
# Absolute convolution on horizontal layers

All radii in the support conditions refer to the product norm. The
kernel majorant uses the Euclidean radius. Its integral is uniformly
bounded on every translate of an infinite horizontal layer.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace Gsqg.Plane.Seed.SlabKernel

open GevreyBump (ρ)
open Kernel (radius singular norm_le_radius)

/-- Reciprocal width zero includes the untruncated plane kernel. -/
def J (α σ : ℝ) : Point → Point :=
  Kernel.velocity (Kernel.potential α (HeatKernel.coefficient α) ρ σ)

variable {α C σ B d : ℝ} {q : Field}

theorem odd (α σ : ℝ) (z : Point) : J α σ (-z) = -J α σ z :=
  Kernel.velocity_odd _ _ GevreyBump.even σ z

theorem zero_of_odd {v : Point} (h : v = -v) : v = 0 := by
  have hz : (2:ℝ) • v = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact h
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem zero (α σ : ℝ) : J α σ 0 = 0 :=
  zero_of_odd (by simpa only [neg_zero] using odd α σ 0)

theorem smooth (α σ : ℝ) :
    ContDiffOn ℝ 1 (J α σ) ({0}ᶜ : Set Point) :=
  Kernel.velocity_contDiffOn _ _ (GevreyBump.cutoff.smooth.of_le (by simp)) σ

theorem measurable (α σ : ℝ) : Measurable (J α σ) :=
  Kernel.velocity_measurable _ _ (GevreyBump.cutoff.smooth.of_le (by simp)) σ

structure Bounds (α C : ℝ) : Prop where
  pos : 0 < C
  size : ∀ σ, 0 ≤ σ → ∀ z, ‖J α σ z‖ ≤ C * singular α z
  grad : ∀ σ, 0 ≤ σ → ∀ z, z ≠ 0 → ‖fderiv ℝ (J α σ) z‖ ≤ C * radius z ^ (-2 - α)

theorem bounds (α : ℝ) : ∃ C, Bounds α C := by
  obtain ⟨C,hC,h⟩ := Kernel.velocity_bounds α (HeatKernel.coefficient α)
    (GevreyBump.cutoff.smooth.of_le (by simp)) (fun t ht => GevreyBump.cutoff.support t ht.le)
  refine ⟨C,hC,?_,fun σ hσ z hz => (h σ hσ z hz).2⟩
  intro σ hσ z
  rcases eq_or_ne z 0 with rfl|hz
  · rw [zero,norm_zero]
    exact mul_nonneg hC.le (Kernel.singular_nonneg _ _)
  · exact (h σ hσ z hz).1

theorem agree (α : ℝ) (hd : 0 < d) {z : Point} (hz : ‖z‖ < d/2) :
    J α d⁻¹ =ᶠ[𝓝 z] J α 0 := by
  let P := Kernel.potential α (HeatKernel.coefficient α) ρ
  have h : P d⁻¹ =ᶠ[𝓝 z] P 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with w hw
    have hρ (r : ℝ) (hr : |r| ≤ ‖w‖) : ρ (d⁻¹*r) = 1 := by
      apply GevreyBump.cutoff.plateau
      rw [abs_mul,abs_of_pos (inv_pos.mpr hd),inv_mul_le_iff₀ hd]
      exact hr.trans (by linarith)
    simp only [P,Kernel.potential,hρ _ (norm_fst_le w),hρ _ (norm_snd_le w),
      zero_mul,GevreyBump.cutoff.plateau 0 (by norm_num)]
  filter_upwards [h.fderiv (𝕜 := ℝ)] with w hw
  exact congrArg (fun A : Point →L[ℝ] ℝ => (-A (0,1),A (1,0))) hw

def mass (α : ℝ) := 8 / (1 - α) + 4 * (1 + 1 / α)

theorem mass_pos (ha : 0 < α) (hu : α < 1) : 0 < mass α := by
  have : 0 < 1 - α := sub_pos.mpr hu
  unfold mass
  positivity

def weight (α B : ℝ) (x z : Point) :=
  ({w : Point | |w.2 - x.2| ≤ B}).indicator (singular α) (x-z)

theorem weight_nonneg (α B : ℝ) (x z : Point) : 0 ≤ weight α B x z :=
  indicator_nonneg (fun _ _ => Kernel.singular_nonneg _ _) _

theorem weight_eq (α : ℝ) (x : Point) {z : Point} (hz : |z.2| ≤ B) :
    weight α B x z = singular α (x-z) := by
  apply indicator_of_mem
  simpa only [mem_ofPred_eq,Prod.snd_sub,sub_right_comm,sub_self,zero_sub,abs_neg] using hz

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

theorem translated_mass (ha : 0 < α) (hu : α < 1) (hB : 0 < B) (x : Point) :
    Integrable (weight α B x) ∧ (∫ z, weight α B x z) ≤ mass α * B ^ (1-α) := by
  let S := {w : Point | |w.2 - x.2| ≤ B}
  have hm : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  obtain ⟨hi,h⟩ := Kernel.strip_mass ha hu hB x.2
  have hsi : Integrable (S.indicator (singular α)) := (integrable_indicator_iff hm).mpr hi
  refine ⟨hsi.comp_sub_left x,?_⟩
  change (∫ z, S.indicator (singular α) (x-z)) ≤ _
  rw [integral_sub_left_eq_self,integral_indicator hm]
  exact h

theorem power_width (ha : 0 < α) (hB : 1 ≤ B) : B ^ (1-α) ≤ B := by
  simpa using Real.rpow_le_rpow_of_exponent_le hB (show 1-α ≤ 1 by linarith)

theorem integral_weight (ha : 0 < α) (hu : α < 1) (hB : 1 ≤ B) (x : Point) :
    Integrable (weight α B x) ∧ (∫ z, weight α B x z) ≤ mass α * B := by
  obtain ⟨hi,h⟩ := translated_mass ha hu (zero_lt_one.trans_le hB) x
  exact ⟨hi,h.trans (mul_le_mul_of_nonneg_left (power_width ha hB) (mass_pos ha hu).le)⟩

/-- The uncentred integral converges absolutely for signed bounded inputs
and satisfies the same estimate at every reciprocal width. -/
theorem Bounds.absolute (h : Bounds α C) (ha : 0 < α) (hu : α < 1)
    {M : ℝ} (hB : 0 < B) (hM : 0 ≤ M) (hm : Measurable q)
    (hs : ∀ z : Point, B ≤ |z.2| → q z = 0) (hb : ∀ z, |q z| ≤ M)
    (hσ : 0 ≤ σ) (x : Point) :
    Integrable (fun z => q z • J α σ (x-z)) ∧
    ‖Kernel.convolve (J α σ) q x‖ ≤ C * mass α * B ^ (1-α) * M := by
  have he : Measurable (fun z => q z • J α σ (x-z)) :=
    hm.smul ((measurable _ _).comp (measurable_const.sub measurable_id))
  have hc := h.pos
  have hz : ∀ᵐ z, ‖q z • J α σ (x-z)‖ ≤ M*C * weight α B x z := by
    refine ae_of_all _ fun z => ?_
    by_cases hy : |z.2| ≤ B
    · rw [weight_eq α x hy,norm_smul,Real.norm_eq_abs,mul_assoc]
      exact mul_le_mul (hb z) (h.size σ hσ _) (norm_nonneg _) hM
    · rw [hs z (le_of_not_ge hy),zero_smul,norm_zero]
      exact mul_nonneg (by positivity) (weight_nonneg ..)
  obtain ⟨hi,hv⟩ := translated_mass ha hu hB x
  refine ⟨(hi.const_mul (M*C)).mono' he.aestronglyMeasurable hz,?_⟩
  rw [Kernel.convolve_eq]
  refine (norm_integral_le_of_norm_le (hi.const_mul (M*C)) hz).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)

theorem Bounds.integral (h : Bounds α C) (ha : 0 < α) (hu : α < 1)
    (hB : 1 ≤ B) (hq : Layer B q) (hσ : 0 ≤ σ) (x : Point) :
    Integrable (fun z => q z • J α σ (x-z)) ∧
    ‖Kernel.convolve (J α σ) q x‖ ≤ C * mass α * B := by
  obtain ⟨hi,hv⟩ := h.absolute ha hu (zero_lt_one.trans_le hB) zero_le_one
    hq.continuous.measurable hq.support
    (fun z => (abs_of_nonneg (hq.range z).1).trans_le (hq.range z).2) hσ x
  rw [mul_one] at hv
  exact ⟨hi,hv.trans (mul_le_mul_of_nonneg_left (power_width ha hB)
    (mul_nonneg h.pos.le (mass_pos ha hu).le))⟩

end Gsqg.Plane.Seed.SlabKernel
