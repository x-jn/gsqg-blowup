module

public import Gsqg.HeatGradient
public import Gsqg.Reflection
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section

/-! # Even essentially bounded data in Lemma 6.2(d)

Equality under reflection is a property of a class on the period cell.
Changing its representative on a cell-null set leaves the convolution
unchanged at every point of the plane, including lattice points.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Gsqg.HeatHolderAE
open HeatVelocity (kernel)
open TorusKernel (velocity)

variable {α : ℝ} {f g : Field}

theorem cell_neg {P : Point → Prop} (h : ∀ᵐ z ∂volume.restrict cell, P z) :
    ∀ᵐ z ∂volume.restrict cell, P (-z) := by
  have hp : MeasurePreserving Neg.neg (volume : Measure Point) volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  rw [ae_restrict_iff' (show MeasurableSet cell from measurableSet_Icc)] at h ⊢
  filter_upwards [hp.quasiMeasurePreserving.ae h] with z hz
  intro hm
  exact hz (show z ∈ Neg.neg ⁻¹' cell by rwa [Reflection.cell_reflected])

theorem even_congr (h : f =ᵐ[volume.restrict cell] g)
    (he : ∀ᵐ z ∂volume.restrict cell, f (-z) = f z) :
    ∀ᵐ z ∂volume.restrict cell, g (-z) = g z := by
  filter_upwards [h,cell_neg (P := fun z => f z = g z) h,he] with z hz hn hf
  exact hn.symm.trans (hf.trans hz)

/-- Set both members of every discrepant pair to zero. This construction
also handles the two copies of an edge of the closed period cell. -/
def representative (f : Field) : Field :=
  fun z => if f (-z) = f z then f z else 0

theorem representative_even (f : Field) (z : Point) :
    representative f (-z) = representative f z := by
  by_cases h : f (-z) = f z
  · simp [representative,h]
  simp [representative,h,Ne.symm h]

theorem representative_ae (he : ∀ᵐ z ∂volume.restrict cell, f (-z) = f z) :
    representative f =ᵐ[volume.restrict cell] f := by
  filter_upwards [he] with z h
  exact ite_eq_left h

theorem velocity_congr (k : Point → Point) (h : f =ᵐ[volume.restrict cell] g) :
    velocity k f = velocity k g := by
  funext x
  apply integral_congr_ae
  filter_upwards [h] with z hz
  rw [hz]

/-- The exceptional set of the input only concerns the integration
variable. Both output assertions hold pointwise, for every x in ℝ². -/
theorem velocity_holder_ae (hα : 0 < α) (h1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Field) (B : ℝ), AEStronglyMeasurable f (volume.restrict cell) →
      0 ≤ B → (∀ᵐ z ∂volume.restrict cell, ‖f z‖ ≤ B) →
      (∀ᵐ z ∂volume.restrict cell, f (-z) = f z) → ∀ x : Point,
      velocity (kernel α) f (-x) = -velocity (kernel α) f x ∧
      ‖velocity (kernel α) f x‖ ≤ C * B * Kernel.radius x ^ (1-α) := by
  obtain ⟨C,hC,h⟩ := HeatGradient.velocity_holder hα h1
  refine ⟨C,hC,fun f B hf hB hbd he x => ?_⟩
  have heq := representative_ae he
  rw [← velocity_congr (kernel α) heq]
  refine h (representative f) B (hf.congr heq.symm) hB ?_ (representative_even f) x
  filter_upwards [heq,hbd] with z hz h
  exact hz.symm ▸ h

/-- The constant is uniform over the even subspace of L∞, with the
essential supremum itself as the right-hand norm. -/
theorem velocity_holder_linf (hα : 0 < α) (h1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Lp ℝ ∞ (volume.restrict cell),
      (∀ᵐ z ∂volume.restrict cell, f (-z) = f z) → ∀ x : Point,
      velocity (kernel α) f (-x) = -velocity (kernel α) f x ∧
      ‖velocity (kernel α) f x‖ ≤ C * ‖f‖ * Kernel.radius x ^ (1-α) := by
  obtain ⟨C,hC,h⟩ := velocity_holder_ae hα h1
  refine ⟨C,hC,fun f => h f ‖f‖ (Lp.aestronglyMeasurable f) (norm_nonneg _) ?_⟩
  rw [Lp.norm_def,toReal_eLpNorm]
  exact ae_le_lpNorm_exponent_top (Lp.memLp f)

end Gsqg.HeatHolderAE
