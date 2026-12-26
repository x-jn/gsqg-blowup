module

public import Gsqg.Plane.Recovery.KernelBase
public import Gsqg.Plane.Increments
public import Gsqg.Plane.Core.Packets.Waves

/-! # Centered convolution and the frame transformation on the plane -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped Topology Real
namespace Gsqg.Plane.Recovery

open HeatAnalytic MovingFrame Local

variable {α : ℝ} {f : Field}

theorem K_frame {S w t : ℝ} {M : ℝ → Mat} (F : Frame S M) (hw : 0 < w)
    (ht : t ∈ Icc 0 S) (f : Field) (x : Point) :
    F.B w t (Local.K α f (F.A w t x)) = (F.δ w t)^(-α) • Local.K α (f ∘ F.A w t) x := by
  rw [K_eq, K_eq]
  have hpot (σ : ℝ) :
      Kernel.potential α (HeatKernel.coefficient α) (fun _ => 1) σ =
        HeatAnalytic.planePotential α := by
    funext z
    simp [Kernel.potential, HeatAnalytic.planePotential]
  have hr := HeatCutoff.localized_eq (F.unit t ht) α (fun _ => 1) 1
  have hl : HeatCutoff.localized α (fun _ => 1) 1 (F.e t) =
      HeatAnalytic.planePotential α := by
    funext z
    simp [HeatCutoff.localized]
  rw [hpot,hl] at hr
  have ht := Kernel.convolution_scale α (HeatKernel.coefficient α) (fun _ => 1) 0 (F.δ_pos hw ht)
    (HeatCutoff.frame (F.unit t ht)) (HeatCutoff.frame_det (F.unit t ht)) f x
  rw [hpot,hr,hpot] at ht
  exact ht

theorem K_integrable (ha : 0 < α) (hu : α < 1)
    (hf : Continuous f) (hc : HasCompactSupport f) (x : Point) :
    Integrable (fun z => f z • plane α (x-z)) := by
  rw [← pointKernel_eq]
  exact Local.K_integrable ha hu (Core.BddInput_of_compact hf hc) x

private theorem increment_eq (α : ℝ) (x z : Point) :
    plane α (x-z) - plane α (0-z) =
      L.symm (kernelIncrement α (L x) 0 (L z)) := by
  rw [← pointKernel_eq]
  simp only [pointKernel, kernelIncrement, map_sub, map_zero]

theorem plane_increment (ha : 0 < α) (hu : α < 1) (x : Point) :
    Integrable (fun z => plane α (x-z) - plane α (0-z)) ∧
    (∫ z, plane α (x-z) - plane α (0-z)) = 0 := by
  let φ := kernelIncrement α (L x) 0
  simp only [increment_eq]
  constructor
  · have h : Integrable (L.symm ∘ φ) :=
      L.symm.integrable_comp_iff.mpr (kernelIncrement_integrable ha hu (L x) 0)
    exact (Exterior.measurePreserving_L.integrable_comp_emb
      L.toHomeomorph.measurableEmbedding).mpr h
  · have h := Exterior.measurePreserving_L.integral_comp
      L.toHomeomorph.measurableEmbedding (fun z => L.symm (φ z))
    rw [L.symm.integral_comp_comm φ, show (∫ z, φ z) = 0 from
      integral_kernelIncrement_eq_zero ha hu (L x) 0, map_zero] at h
    exact h

theorem K_sub_one_integrable (ha : 0 < α) (hu : α < 1)
    (hf : Continuous f) (hc : HasCompactSupport f) (x : Point) :
    Integrable (fun z => (f z-1) • (plane α (x-z) - plane α (0-z))) := by
  simp only [sub_smul, one_smul]
  simp only [smul_sub]
  exact ((K_integrable ha hu hf hc x).sub
    (K_integrable ha hu hf hc 0)).sub (plane_increment ha hu x).1

theorem K_sub_one (ha : 0 < α) (hu : α < 1)
    (hf : Continuous f) (hc : HasCompactSupport f) (x : Point) :
    Local.K α f x - Local.K α f 0 =
    ∫ z, (f z-1) • (plane α (x-z) - plane α (0-z)) := by
  have h := K_integrable ha hu hf hc
  rw [K_eq, Kernel.convolve_eq, Kernel.convolve_eq]
  simp only [sub_smul, one_smul]
  simp only [smul_sub]
  have hi : Integrable (fun z => f z • plane α (x-z) - f z • plane α (0-z)) :=
    (h x).sub (h 0)
  rw [integral_sub hi (plane_increment ha hu x).1,
    (plane_increment ha hu x).2, sub_zero, integral_sub (h x) (h 0)]


theorem K_sub_eq_centered (ha : 0 < α) (hu : α < 1)
    (hf : Continuous f) (hc : HasCompactSupport f) (x : Point) :
    Local.K α f x - Local.K α f 0 = L.symm (centeredVelocity α (f ∘ L.symm) (L x)) := by
  let φ := fun z : E => f (L.symm z) • kernelIncrement α (L x) 0 z
  have h := Exterior.measurePreserving_L.integral_comp
    L.toHomeomorph.measurableEmbedding (fun z => L.symm (φ z))
  rw [L.symm.integral_comp_comm φ] at h
  rw [K_eq, Kernel.convolve_eq, Kernel.convolve_eq,
    ← integral_sub (K_integrable ha hu hf hc x) (K_integrable ha hu hf hc 0)]
  simp only [← smul_sub, increment_eq]
  simpa only [φ, L.symm_apply_apply, map_smul, centeredVelocity, Function.comp_apply] using h

theorem K_holder (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Field} {B : ℝ}, Continuous f → HasCompactSupport f →
      (∀ z, |f z| ≤ B) → ∀ x : Point,
        ‖Local.K α f x - Local.K α f 0‖ ≤ C * B * ‖x‖ ^ (1-α) := by
  have hc := incrementConstant_nonneg ha hu
  refine ⟨(incrementConstant α + 1) * 2 ^ (1-α),by positivity,?_⟩
  intro f B hf hk hb x
  have hB := (abs_nonneg (f 0)).trans (hb 0)
  rw [K_sub_eq_centered ha hu hf hk]
  have hm : Measurable (f ∘ L.symm) := (hf.comp L.symm.continuous).measurable
  have h := norm_centeredVelocity_le ha hu hm (M := B)
    (fun z => by rw [Real.norm_eq_abs]; exact hb _) (L x)
  have hl (z : E) : ‖L.symm z‖ ≤ ‖z‖ := by
    simpa only [radius_eq,L.apply_symm_apply] using Kernel.norm_le_radius (L.symm z)
  refine (hl _).trans (h.trans ?_)
  have hx : ‖L x‖ ≤ 2 * ‖x‖ := by rw [← radius_eq]; exact Kernel.radius_le x
  calc
    _ ≤ (incrementConstant α + 1) * B * (2 * ‖x‖) ^ (1-α) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hB)
        (Real.rpow_le_rpow (norm_nonneg _) hx (sub_nonneg.mpr hu.le)) (by positivity)
        (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]; ring

end Gsqg.Plane.Recovery
