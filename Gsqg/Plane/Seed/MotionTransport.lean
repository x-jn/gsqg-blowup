module

public import Gsqg.Plane.Core.Motion
public import Gsqg.Plane.Exterior.TimeMeasure

/-!
# Transport by an area-preserving motion

These identities use the inverse motion and preservation of area.
They apply in a frame following a material point. We use the same
change of variables as for the symmetric flow in Core.Tail.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace Gsqg.Plane.Core
variable {T t : ℝ} {v Φ Ψ : Velocity}

def Motion.homeomorph (h : Motion T v Φ Ψ) (ht : t ∈ Icc 0 T) : Point ≃ₜ Point where
  toFun := Φ t
  invFun := Ψ t
  left_inv := h.left t ht
  right_inv := h.right t ht
  continuous_toFun := h.forward.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,trivial⟩)
  continuous_invFun := h.backward.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,trivial⟩)

theorem Motion.transported (h : Motion T v Φ Ψ) (ht : t ∈ Icc 0 T)
    {q : Field} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    ContDiff ℝ ∞ (q ∘ Ψ t) ∧ HasCompactSupport (q ∘ Ψ t) := by
  refine ⟨hq.comp ?_,hc.comp_homeomorph (h.homeomorph ht).symm⟩
  exact h.backward.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
    (fun _ => ⟨ht,trivial⟩)

theorem Motion.mass (h : Motion T v Φ Ψ) (ht : t ∈ Icc 0 T) (q : Field) :
    (∫ y : E, ‖q (Ψ t (Local.L.symm y))‖) = ∫ z : Point, ‖q z‖ := by
  have h₁ := Exterior.measurePreserving_L.integral_comp
    Local.L.toHomeomorph.measurableEmbedding (fun y : E => ‖q (Ψ t (Local.L.symm y))‖)
  have h₂ := (h.preserving t ht).integral_comp
    (h.homeomorph ht).measurableEmbedding (fun z : Point => ‖q (Ψ t z)‖)
  rw [← h₁]
  simp only [Local.L.symm_apply_apply]
  rw [← h₂]
  simp only [h.left t ht _]

end Gsqg.Plane.Core
