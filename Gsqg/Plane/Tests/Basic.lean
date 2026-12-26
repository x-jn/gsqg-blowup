module

public import Gsqg.Plane.SobolevScaleTransfer

/-!
# Local test functions

No global regularity assumption is placed on a test. The integral
against the final perturbation is required to be absolutely convergent.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Gsqg.Plane.Tests

variable {ι : Type} {δ r : ℝ} {φ : ι → E → ℝ} {q b : Data}

def Scaled (φ : ι → E → ℝ) (δ : ℝ) (f : Data) : Prop :=
  Vanishes (fun i x => φ i (δ • x)) f

theorem Scaled.dilate (h : Scaled φ (δ*r) q) (hr : 0 < r)
    {A : ℝ} (hb : ∀ x : E, b x = A * q (r⁻¹ • x)) : Scaled φ δ b := by
  intro i
  obtain ⟨hi, he⟩ := h i
  have hf : (fun x => φ i (δ • x) * b x) =
      (fun x => A * (φ i ((δ*r) • r⁻¹ • x) * q (r⁻¹ • x))) := by
    funext x
    rw [hb, mul_smul, smul_inv_smul₀ hr.ne']
    ring
  change Integrable (fun x => φ i (δ • x) * b x) ∧ (∫ x, φ i (δ • x) * b x) = 0
  rw [hf]
  refine ⟨(hi.comp_smul (inv_ne_zero hr.ne')).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y : E => φ i ((δ*r) • y) * q y) hr.le, he, smul_zero, mul_zero]

theorem Scaled.perturb (h : Scaled φ δ q) (α N : ℝ) (hd : 0 < δ) :
    Vanishes φ (Spatial.perturb α N hd q) := by
  have h' : Scaled φ (1 * δ) q := by rw [one_mul]; exact h
  have hb := h'.dilate hd (Spatial.perturb_apply α N hd q)
  simpa only [Scaled,one_smul] using hb

end Gsqg.Plane.Tests
