module

public import Gsqg.HeatKernel
public import Gsqg.TorusKernel

@[expose] public section

/-!
# Periodic convolution of integrable kernels

Lemma 6.2(a). Translate whole copies of the periodic cell before applying
Fubini. The tensor arguments only use the input on the fixed cell, so no
regularity of its extension across a seam is necessary.
-/

noncomputable section

open MeasureTheory Set Real
open scoped Real

namespace Gsqg.TorusConvolution

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

private def base : Set Point := Ico (-π) π ×ˢ Ico (-π) π

private theorem base_measurable : MeasurableSet base := measurableSet_Ico.prod measurableSet_Ico

private theorem base_eq : base =ᵐ[volume] cell := by
  rw [cell, Icc_prod_eq, Measure.volume_eq_prod ℝ ℝ]
  exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc

private theorem reduce (x : Point) : ∃! j : Mode, x - lattice j ∈ base := by
  have hc (t : ℝ) : ∃! n : ℤ, t - 2*π*n ∈ Ico (-π) π := by
    simpa only [zsmul_eq_mul, mul_comm _ (2 * π), show -π + 2*π = π by ring] using
      existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos t (-π)
  obtain ⟨j,hj,huj⟩ := hc x.1
  obtain ⟨l,hl,hul⟩ := hc x.2
  exact ⟨(j,l), ⟨hj,hl⟩, fun m hm ↦ Prod.ext (huj m.1 hm.1) (hul m.2 hm.2)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem periodize {g : Point → E} (hp : Periodic g) (x : Point) :
    (∑' j, base.indicator g (x + lattice j)) = g x := by
  obtain ⟨j,hj,huniq⟩ := reduce x
  rw [← (Equiv.neg Mode).tsum_eq (fun l ↦ base.indicator g (x + lattice l))]
  have he (l : Mode) : x + lattice (-l) = x - lattice l := by
    ext <;> simp [lattice, sub_eq_add_neg]
  rw [tsum_eq_single j]
  · rw [Equiv.neg_apply, indicator_of_mem ((he j).symm ▸ hj), hp x (-j)]
  · intro l hl
    rw [Equiv.neg_apply, he]
    exact indicator_of_notMem (fun h ↦ hl (huniq l h)) _

theorem integral_sub_right {g : Point → E} (hp : Periodic g) (hi : IntegrableOn g cell)
    (y : Point) : (∫ x in cell, g (x-y)) = ∫ x in cell, g x := by
  have hbase : IntegrableOn g base := by
    rwa [integrableOn_congr_set_ae base_eq]
  have h := (HeatKernel.unfold_integral (((integrable_indicator_iff base_measurable).mpr hbase).comp_sub_right y)).2
  have he (x : Point) : (∑' j : Mode, base.indicator g (x + lattice j - y)) = g (x-y) := by
    simp only [← sub_add_eq_add_sub]
    exact periodize hp _
  simp only [he, integral_sub_right_eq_self, integral_indicator base_measurable,
    setIntegral_congr_set base_eq] at h
  exact h

private theorem area_positive : 0 < volume.real cell := by
  rw [measureReal_def, cell, Icc_prod_eq, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [pi_pos])]
  exact mul_pos (by linarith [pi_pos]) (by linarith [pi_pos])

/-- Adding a constant if necessary gives a nonzero integral. Hence the
translated integral identity also proves actual integrability. -/
theorem integrable_sub_right {g : Field} (hp : Periodic g) (hi : IntegrableOn g cell)
    (y : Point) : IntegrableOn (fun x ↦ g (x-y)) cell := by
  have haux {h : Field} (hp' : Periodic h) (hi' : IntegrableOn h cell)
      (hne : (∫ x in cell, h x) ≠ 0) : IntegrableOn (fun x ↦ h (x-y)) cell := by
    by_contra hbad
    exact hne ((integral_sub_right hp' hi' y).symm.trans (integral_undef hbad))
  by_cases h : (∫ x in cell, g x) = 0
  · have hu : IntegrableOn (fun _ : Point ↦ (1:ℝ)) cell :=
      integrableOn_const (isCompact_Icc.measure_lt_top.ne)
    have h' : IntegrableOn (fun x ↦ g (x-y) + 1) cell := by
      apply haux (h := fun x ↦ g x + 1) (fun x j ↦ by simp only [hp x j]) (hi.add hu)
      rw [integral_add hi hu, h, zero_add, setIntegral_const, smul_eq_mul, mul_one]
      exact area_positive.ne'
    exact (Integrable.sub h' hu).congr (.of_forall fun x ↦ add_sub_cancel_right _ _)
  exact haux hp hi h


public abbrev μ := volume.restrict cell

local instance : IsFiniteMeasure μ := ⟨by
  rw [μ, Measure.restrict_apply_univ]
  exact isCompact_Icc.measure_lt_top⟩

variable {g f : Field}

/-- Simultaneous Fubini bound for two L¹ factors on the torus. -/
theorem integrable_kernel (hm : Measurable g) (hp : Periodic g) (hi : IntegrableOn g cell)
    (hf : IntegrableOn f cell) :
    Integrable (fun p : Point × Point ↦ f p.2 * g (p.1 - p.2)) (μ.prod μ) := by
  have ha : AEStronglyMeasurable (fun p : Point × Point ↦ f p.2 * g (p.1 - p.2))
      (μ.prod μ) := (hf.comp_snd μ).aestronglyMeasurable.mul
    (hm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  rw [integrable_prod_iff' ha]
  constructor
  · exact .of_forall fun y ↦ (integrable_sub_right hp hi y).const_mul (f y)
  · have he (y : Point) := integral_sub_right (g := fun x ↦ ‖g x‖)
      (fun x j ↦ congrArg norm (hp x j)) hi.norm y
    simp_rw [norm_mul, integral_const_mul, he]
    exact hf.norm.mul_const _

def convolution (g f : Field) (x : Point) : ℝ := ∫ y in cell, f y * g (x-y)

def transform (g : Field) (k : Mode) : ℂ := ∫ x in cell, (g x : ℂ) * Shift.phase k x

private theorem phase_mul (k : Mode) (x y : Point) :
    Shift.phase k x = Shift.phase k (x-y) * Shift.phase k y := by
  rw [Shift.phase, Shift.phase, Shift.phase, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

private theorem kernel_transform (hp : Periodic g) (hi : IntegrableOn g cell) (k : Mode)
    (y : Point) :
    (∫ x in cell, ((f y * g (x-y) : ℝ) : ℂ) * Shift.phase k x) =
      transform g k * ((f y : ℂ) * Shift.phase k y) := by
  let h := fun x ↦ (g x : ℂ) * Shift.phase k x
  have hp' : Periodic h := by
    intro x j
    simp only [h, hp x j, HeatKernel.phase_periodic k x j]
  have hi' : IntegrableOn h cell := by
    refine hi.norm.mono' (hi.ofReal.aestronglyMeasurable.mul
      (Shift.continuous_phase k).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    simp [h, HeatKernel.phase_norm]
  change _ = (∫ x in cell, h x) * _
  rw [← integral_sub_right hp' hi' y, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.ofReal_mul, phase_mul k x y]
  unfold h
  ring

/-- The coefficient of the convolution contains one unnormalized kernel
transform. There is no extra volume factor in the velocity coefficients. -/
theorem fourier_convolution (hm : Measurable g) (hp : Periodic g) (hi : IntegrableOn g cell)
    (hf : IntegrableOn f cell) (k : Mode) :
    fourier (convolution g f) k = transform g k * fourier f k := by
  let F := fun x y ↦ ((f y * g (x-y) : ℝ) : ℂ) * Shift.phase k x
  have hi' := integrable_kernel hm hp hi hf
  have hF : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine hi'.norm.mono' (hi'.ofReal.aestronglyMeasurable.mul
      ((Shift.continuous_phase k).comp continuous_fst).aestronglyMeasurable) ?_
    exact .of_forall fun p ↦ by simp [Function.uncurry, F, HeatKernel.phase_norm]
  change (((2*π)^2)⁻¹ : ℝ) • (∫ x in cell, (convolution g f x : ℂ) * Shift.phase k x) =
    transform g k * ((((2*π)^2)⁻¹ : ℝ) • transform f k)
  simp_rw [convolution, ← integral_complex_ofReal, ← integral_mul_const]
  rw [integral_integral_swap hF, mul_smul_comm]
  simp_rw [F, kernel_transform hp hi, integral_const_mul]
  rfl


variable {B α : ℝ} {K : Point → Point}

theorem integrable_velocity (hm : Measurable K) (hp : Periodic K)
    (ho : ∀ x, K (-x) = -K x) (hi : IntegrableOn K cell)
    (hf : AEStronglyMeasurable f μ) (hbd : ∀ᵐ z ∂μ, ‖f z‖ ≤ B) (x : Point) :
    IntegrableOn (fun y ↦ f y • K (x-y)) cell := by
  have hnorm := integrable_sub_right (g := fun x ↦ ‖K x‖)
    (fun x k ↦ congrArg norm (hp x k)) hi.norm x
  refine (hnorm.const_mul B).mono' (hf.smul
    (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable) ?_
  filter_upwards [hbd] with y hy
  rw [norm_smul, ← neg_sub y x, ho, norm_neg]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

/-- The two coordinate transforms of the kernel suffice to recover the exact
Fourier law of in:eq for every bounded measurable datum on the cell. -/
theorem velocity_law (hm : Measurable K) (hp : Periodic K)
    (ho : ∀ x, K (-x) = -K x) (hi : IntegrableOn K cell)
    (ht₁ : ∀ k, transform (fun x ↦ (K x).1) k = -(k.2 : ℂ) * Complex.I * symbol α k)
    (ht₂ : ∀ k, transform (fun x ↦ (K x).2) k = (k.1 : ℂ) * Complex.I * symbol α k)
    (hf : AEStronglyMeasurable f μ) (hbd : ∀ᵐ z ∂μ, ‖f z‖ ≤ B) :
    VelocityLaw α f (TorusKernel.velocity K f) := by
  have hv := integrable_velocity hm hp ho hi hf hbd
  have hif : IntegrableOn f cell := (integrable_const B).mono' hf hbd
  have e₁ : (fun x ↦ (TorusKernel.velocity K f x).1) = convolution (fun x ↦ (K x).1) f := by
    funext x
    exact fst_integral (hv x)
  have e₂ : (fun x ↦ (TorusKernel.velocity K f x).2) = convolution (fun x ↦ (K x).2) f := by
    funext x
    exact snd_integral (hv x)
  intro k
  constructor
  · rw [e₁, fourier_convolution hm.fst (fun x j ↦ congrArg Prod.fst (hp x j)) hi.fst hif, ht₁]
  · rw [e₂, fourier_convolution hm.snd (fun x j ↦ congrArg Prod.snd (hp x j)) hi.snd hif, ht₂]

end Gsqg.TorusConvolution
