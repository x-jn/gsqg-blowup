module

public import Gsqg.Plane.Multiplier.Pairing
public import Gsqg.Plane.KernelDerivative
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Moving the spatial derivative from the potential to the datum

Regularize the squared radius by adding a positive constant. The potential
and its directional derivative have bounds independent of this constant
by powers of orders `α` and `1 + α`. Both are locally integrable in the
plane. Taking the limit after integration by parts fixes the sign of the
rotated gradient, including for nonzero-mean data.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Real FourierTransform RealInnerProductSpace Topology

namespace Gsqg.Plane.Multiplier

variable {α δ : ℝ}

private def regular (α δ : ℝ) (z : E) : ℝ :=
  rieszConstant α * (‖z‖ ^ 2 + δ) ^ (-α / 2)

private def regularD (α : ℝ) (d : E) (δ : ℝ) (z : E) : ℝ :=
  -α * rieszConstant α * (‖z‖ ^ 2 + δ) ^ (-α / 2 - 1) * ⟪z,d⟫

private theorem regular_hasFDerivAt (α : ℝ) (hδ : 0 < δ) (z : E) :
    HasFDerivAt (regular α δ)
      ((-α * rieszConstant α * (‖z‖ ^ 2 + δ) ^ (-α / 2 - 1)) • innerSL ℝ z) z := by
  have hp : 0 < ‖z‖ ^ 2 + δ := by positivity
  have hd := (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const δ).rpow_const
    (p := -α / 2) (Or.inl hp.ne')).const_mul (rieszConstant α)
  rw [two_smul, smul_add, ← add_smul, smul_smul] at hd
  unfold regular
  convert hd using 2
  ring

private theorem regular_fderiv (α : ℝ) (hδ : 0 < δ) (z d : E) :
    fderiv ℝ (regular α δ) z d = regularD α d δ z := by
  rw [(regular_hasFDerivAt α hδ z).fderiv]
  rfl

private theorem norm_regular_le (ha : 0 < α) (hu : α < 1) (hδ : 0 < δ)
    {z : E} (hz : z ≠ 0) :
    ‖regular α δ z‖ ≤ rieszConstant α * ‖z‖ ^ (-α) := by
  have hc := rieszConstant_pos ha hu
  rw [regular, Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hc.le
  refine (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (norm_pos_iff.mpr hz))
    (le_add_of_nonneg_right hδ.le) (show -α / 2 ≤ 0 by linarith)).trans_eq ?_
  rw [← Real.rpow_natCast_mul (norm_nonneg _), Nat.cast_ofNat,
    show 2 * (-α / 2) = -α by ring]

private theorem norm_regularD_le (ha : 0 < α) (hu : α < 1) (hδ : 0 < δ)
    (d : E) {z : E} (hz : z ≠ 0) :
    ‖regularD α d δ z‖ ≤
      α * rieszConstant α * ‖d‖ * ‖z‖ ^ (-(1 + α)) := by
  have hc := rieszConstant_pos ha hu
  have hp : 0 < ‖z‖ ^ 2 + δ := by positivity
  have hb := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (norm_pos_iff.mpr hz))
    (le_add_of_nonneg_right hδ.le) (show -α / 2 - 1 ≤ 0 by linarith)
  rw [← Real.rpow_natCast_mul (norm_nonneg _), Nat.cast_ofNat,
    show 2 * (-α / 2 - 1) = -2 - α by ring] at hb
  rw [regularD, norm_mul, norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hb (mul_pos ha hc).le)
    (norm_inner_le_norm z d) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show -(1 + α) = -2 - α + 1 by ring, Real.rpow_add_one (norm_ne_zero_iff.mpr hz)]
  ring

private theorem add_sq_rpow_limit (p : ℝ) {z : E} (hz : z ≠ 0) :
    Tendsto (fun δ : ℝ => (‖z‖ ^ 2 + δ) ^ p) (𝓝[>] 0) (𝓝 (‖z‖ ^ (2 * p))) := by
  have h : Tendsto (fun δ : ℝ => ‖z‖ ^ 2 + δ) (𝓝[>] 0) (𝓝 (‖z‖ ^ 2)) := by
    have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [add_zero] using hδ.const_add (‖z‖ ^ 2)
  have hp := h.rpow_const (p := p) (Or.inl (sq_pos_of_pos (norm_pos_iff.mpr hz)).ne')
  rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two]
  exact hp

private theorem regular_limit (α : ℝ) {z : E} (hz : z ≠ 0) :
    Tendsto (fun δ => regular α δ z) (𝓝[>] 0) (𝓝 (potentialKernel α z)) := by
  have hp := (add_sq_rpow_limit (-α / 2) hz).const_mul (rieszConstant α)
  rw [show 2 * (-α / 2) = -α by ring] at hp
  exact hp

theorem rot_inner_rot (d z : E) : ⟪rot d, rot z⟫ = ⟪d,z⟫ :=
  rotLI.inner_map_map d z

private theorem regularD_limit (α : ℝ) (d : E) {z : E} (hz : z ≠ 0) :
    Tendsto (fun δ => regularD α d δ z) (𝓝[>] 0)
      (𝓝 ⟪rot d, kernel α z⟫) := by
  have hp := ((add_sq_rpow_limit (-α / 2 - 1) hz).const_mul
    (-α * rieszConstant α)).mul_const ⟪z,d⟫
  rw [show 2 * (-α / 2 - 1) = -2 - α by ring] at hp
  rw [kernel, real_inner_smul_right, rot_inner_rot, real_inner_comm z d]
  exact hp

theorem potentialKernel_derivative (α : ℝ) {z : E} (hz : z ≠ 0) :
    HasFDerivAt (potentialKernel α)
      ((-α * rieszConstant α * ‖z‖ ^ (-2 - α)) • innerSL ℝ z) z := by
  have h := (hasFDerivAt_norm_rpow (-α) hz).const_mul (rieszConstant α)
  rw [smul_smul, smul_smul, show -α - 2 = -2 - α by ring] at h
  unfold potentialKernel
  convert h using 2
  ring

private theorem regularized_limit {P : ℝ → E → ℝ} {p g : E → ℝ} {β A B : ℝ}
    (hβ : 0 < β) (h₂ : β < 2) (hi : Integrable g) (hb : ∀ z, ‖g z‖ ≤ B)
    (hm : ∀ δ, Measurable (P δ))
    (hP : ∀ δ, 0 < δ → ∀ z : E, z ≠ 0 → ‖P δ z‖ ≤ A * ‖z‖ ^ (-β))
    (hp : ∀ z : E, z ≠ 0 → Tendsto (fun δ => P δ z) (𝓝[>] 0) (𝓝 (p z))) :
    (∀ δ, 0 < δ → Integrable (fun z => P δ z * g z)) ∧
    Tendsto (fun δ => ∫ z, P δ z * g z) (𝓝[>] 0) (𝓝 (∫ z, p z * g z)) := by
  have hz : ∀ᵐ z : E ∂volume, z ≠ 0 := by simp [ae_iff]
  have hw := (radial_weight_integrable hβ h₂ hi hb).const_mul A
  have hme (δ : ℝ) : AEStronglyMeasurable (fun z => P δ z * g z) volume :=
    (hm δ).aestronglyMeasurable.mul hi.aestronglyMeasurable
  have hh (δ : ℝ) (hδ : 0 < δ) :
      ∀ᵐ z ∂volume, ‖P δ z * g z‖ ≤ A * (‖z‖ ^ (-β) * ‖g z‖) := by
    filter_upwards [hz] with z hz
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hP δ hδ z hz) (norm_nonneg _)
  refine ⟨fun δ hδ => hw.mono' (hme δ) (hh δ hδ), ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => A * (‖z‖ ^ (-β) * ‖g z‖)) (Eventually.of_forall hme) ?_ hw ?_
  · filter_upwards [eventually_mem_nhdsWithin] with δ hδ
    exact hh δ hδ
  · filter_upwards [hz] with z hz
    exact (hp z hz).mul_const _

private theorem reflected_derivative (f : Data) (x z : E) :
    HasFDerivAt (fun y => f (x - y)) (-(fderiv ℝ f (x - z))) z := by
  have h := (f.differentiable (x - z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_sub x)
  convert h using 1
  · rfl
  ext v
  change -(fderiv ℝ f (x - z) v) = fderiv ℝ f (x - z) (-v)
  rw [map_neg]

private theorem regularized_parts (f : Data) (x d : E) (hδ : 0 < δ)
    (hi : Integrable (fun z => regular α δ z * f (x - z)))
    (hd : Integrable (fun z => regularD α d δ z * f (x - z)))
    (hf : Integrable (fun z => regular α δ z * fderiv ℝ f (x - z) d)) :
    (∫ z, regularD α d δ z * f (x - z)) =
      ∫ z, regular α δ z * fderiv ℝ f (x - z) d := by
  have h₁ : Integrable (fun z => fderiv ℝ (regular α δ) z d * f (x - z)) := by
    simp only [regular_fderiv α hδ]
    exact hd
  have he (z : E) : fderiv ℝ (fun y => f (x - y)) z d = -(fderiv ℝ f (x - z) d) := by
    rw [(reflected_derivative f x z).fderiv]
    rfl
  have h₂ : Integrable (fun z => regular α δ z * fderiv ℝ (fun y => f (x - y)) z d) := by
    simp only [he, mul_neg]
    exact hf.neg
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := regular α δ) (g := fun z => f (x - z)) (v := d) h₁ h₂ hi
    (fun z _ => (regular_hasFDerivAt α hδ z).differentiableAt)
    (fun z _ => (reflected_derivative f x z).differentiableAt)
  simp only [he, mul_neg, integral_neg, regular_fderiv α hδ, neg_inj] at h
  exact h.symm

/-- The quarter-turn of the potential gradient, as a genuine convolution.
The minus from reflecting the spatial variable cancels the one from
integration by parts. -/
theorem velocity_direction (ha : 0 < α) (hu : α < 1) (f : Data) (x d : E) :
    ⟪rot d, velocity α f x⟫ = ∫ z, potentialKernel α z * fderiv ℝ f (x - z) d := by
  have hi := (f.integrable (μ := volume)).comp_sub_left x
  have hb (z : E) : ‖f (x - z)‖ ≤ SchwartzMap.seminorm ℝ 0 0 f :=
    f.norm_le_seminorm ℝ _
  have hj : Integrable (fun z => fderiv ℝ f (x - z) d) :=
    (((SchwartzMap.fderivCLM ℝ E ℝ f).integrable (μ := volume)).apply_continuousLinearMap
      d).comp_sub_left x
  have hk (z : E) : ‖fderiv ℝ f (x - z) d‖ ≤ SchwartzMap.seminorm ℝ 0 1 f * ‖d‖ :=
    ((fderiv ℝ f (x - z)).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right (f.norm_fderiv_le_seminorm ℝ _) (norm_nonneg _))
  have hm (δ : ℝ) : Measurable (regular α δ) := by unfold regular; fun_prop
  have hl (δ : ℝ) : Measurable (regularD α d δ) := by unfold regularD; fun_prop
  have h₁ := regularized_limit ha (by linarith) hi hb hm
    (fun _ hδ _ hz => norm_regular_le ha hu hδ hz) (fun _ hz => regular_limit α hz)
  have h₂ := regularized_limit (show 0 < 1 + α by linarith) (by linarith) hi hb hl
    (fun _ hδ _ hz => norm_regularD_le ha hu hδ d hz) (fun _ hz => regularD_limit α d hz)
  have h₃ := regularized_limit ha (by linarith) hj hk hm
    (fun _ hδ _ hz => norm_regular_le ha hu hδ hz) (fun _ hz => regular_limit α hz)
  have he : (∫ z, ⟪rot d, kernel α z⟫ * f (x - z)) =
      ∫ z, potentialKernel α z * fderiv ℝ f (x - z) d := by
    refine tendsto_nhds_unique (h₂.2.congr' ?_) h₃.2
    filter_upwards [eventually_mem_nhdsWithin] with δ hδ
    exact regularized_parts f x d hδ (h₁.1 δ hδ) (h₂.1 δ hδ) (h₃.1 δ hδ)
  rw [← he]
  change innerSL ℝ (rot d) (∫ y, f y • kernel α (x - y)) = _
  rw [← (innerSL ℝ (rot d)).integral_comp_comm (velocity_integrable ha hu f x),
    ← integral_sub_left_eq_self (fun y => innerSL ℝ (rot d) (f y • kernel α (x - y))) volume x]
  simp only [innerSL_apply_apply, sub_sub_cancel, real_inner_smul_right, mul_comm]

end Gsqg.Plane.Multiplier
