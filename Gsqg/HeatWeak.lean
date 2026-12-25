module

public import Gsqg.HeatVelocity
public import Gsqg.Shear
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Prod

@[expose] public section

/-!
# Weak derivatives of the periodic potential

Lemma 6.2(a). The distributional identities are tested on arbitrary
smooth periodic scalar functions, including those of nonzero mean.
Both kernels are integrated over the physical cell with Lebesgue measure.
In particular no boundary or point mass is discarded at the origin.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace Gsqg.HeatWeak
open HeatVelocity

variable {α : ℝ} {f : Field}

theorem potential_differentiation (hα : α ≤ 2) (hf : SmoothPeriodic f) (v : Point) :
    (fun z => fderiv ℝ (Synthesis.potential α f) z v) =
      Synthesis.potential α (fun z => fderiv ℝ f z v) := by
  have hp := Synthesis.potential_regular hα hf
  have h₁ := Decay.smooth_periodic_deriv hp v
  have hd := Decay.smooth_periodic_deriv hf v
  have h₂ := Synthesis.potential_regular hα hd
  refine FourierUnique.fourier_injective h₁.1.continuous h₂.1.continuous h₁.2 h₂.2 ?_
  intro k
  rw [Shear.fourier_derivative hp,Synthesis.potential_law hα hf,
    Synthesis.potential_law hα hd,Shear.fourier_derivative hf]
  ring

theorem potential_test (hα : 0 < α) (h1 : α < 1) (hf : SmoothPeriodic f) :
    (∫ z in cell, HeatPotential.potential α z * f z) = Synthesis.potential α f 0 := by
  have h : MeasurePreserving Neg.neg (volume : Measure Point) volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have he : Neg.neg ⁻¹' cell = cell := by
    ext z
    rw [mem_preimage,cell,neg_mem_Icc_iff]
    simp
  rw [← HeatPotential.potential_convolution hα h1 hf, HeatPotential.convolve]
  have hr := h.setIntegral_preimage_emb measurableEmbedding_neg
    (fun z => HeatPotential.potential α z * f z) cell
  rw [he] at hr
  simpa only [zero_sub,HeatPotential.potential_even] using hr.symm

theorem velocity_test (hα : 0 < α) (h1 : α < 1) (hf : SmoothPeriodic f) :
    (∫ z in cell, f z • kernel α z) = -Synthesis.velocity α f 0 := by
  rw [← velocity_eq_synthesis hα h1 hf,TorusKernel.velocity]
  simp only [zero_sub,kernel_odd,smul_neg,integral_neg,neg_neg]

/-- The L¹ kernel is the distributional rotated gradient of the actual
zero-mean potential. This also fixes the sign of the singular part. -/
theorem weak_gradient (hα : 0 < α) (h1 : α < 1) (hf : SmoothPeriodic f) :
    (∫ z in cell, f z • kernel α z) =
      -(∫ z in cell, HeatPotential.potential α z • Synthesis.rotatedGradient f z) := by
  have h₂ : α ≤ 2 := by linarith
  have hx := Decay.smooth_periodic_deriv hf (1,0)
  have hy := Decay.smooth_periodic_deriv hf (0,1)
  have hc : Continuous (Synthesis.rotatedGradient f) :=
    hy.1.continuous.neg.prodMk hx.1.continuous
  have hi := (HeatPotential.potential_integrable hα h1).smul_continuousOn
    hc.continuousOn isCompact_Icc
  rw [velocity_test hα h1 hf,Synthesis.velocity_as_potential h₂ hf]
  apply congrArg Neg.neg
  apply Prod.ext
  · rw [fst_integral hi]
    change -fderiv ℝ (Synthesis.potential α f) 0 (0,1) =
      ∫ z in cell, HeatPotential.potential α z * -fderiv ℝ f z (0,1)
    simp only [mul_neg,integral_neg,potential_test hα h1 hy]
    exact congrArg Neg.neg (congrFun (potential_differentiation h₂ hf (0,1)) 0)
  · rw [snd_integral hi]
    exact (congrFun (potential_differentiation h₂ hf (1,0)) 0).trans
      (potential_test hα h1 hx).symm

private theorem split (L : Point →L[ℝ] ℝ) (z : Point) :
    L z = (L (1,0) • z).1 + (L (0,1) • z).2 := by
  have h : z.1 • ((1,0) : Point) + z.2 • ((0,1) : Point) = z := by ext <;> simp
  calc
    _ = L (z.1 • ((1,0) : Point) + z.2 • ((0,1) : Point)) := congrArg L h.symm
    _ = _ := by simp only [map_add,map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring

theorem test_integrable (hα : 0 < α) (h1 : α < 1) (hf : SmoothPeriodic f) (v : Point) :
    IntegrableOn (fun z => fderiv ℝ f z v • kernel α z) cell :=
  (kernel_integrable hα h1).continuousOn_smul
    (Decay.smooth_periodic_deriv hf v).1.continuous.continuousOn isCompact_Icc

/-- Distributional incompressibility on the torus, also at the singularity. -/
theorem weak_divergence (hα : 0 < α) (h1 : α < 1) (hf : SmoothPeriodic f) :
    (∫ z in cell, fderiv ℝ f z (kernel α z)) = 0 := by
  have h₂ : α ≤ 2 := by linarith
  have hx := test_integrable hα h1 hf (1,0)
  have hy := test_integrable hα h1 hf (0,1)
  have hc := Synthesis.velocity_smooth h₂ hf
  have hd := congrFun (FourierDeriv.divergence_free (hc.of_le (by simp))
    (Synthesis.velocity_periodic α f) (Synthesis.velocity_law h₂ hf)) 0
  have hp := (hc.differentiable (by simp) 0).hasFDerivAt
  unfold FourierDeriv.divergence at hd
  rw [hp.fst.fderiv,hp.snd.fderiv] at hd
  simp_rw [split (fderiv ℝ f _) (kernel α _)]
  rw [integral_add hx.fst hy.snd,← fst_integral hx,← snd_integral hy,
    velocity_test hα h1 (Decay.smooth_periodic_deriv hf (1,0)),
    velocity_test hα h1 (Decay.smooth_periodic_deriv hf (0,1)),
    ← Shear.velocity_differentiation hf h₂,← Shear.velocity_differentiation hf h₂]
  rw [Prod.fst_neg,Prod.snd_neg,← neg_add]
  exact neg_eq_zero.mpr hd

end Gsqg.HeatWeak
