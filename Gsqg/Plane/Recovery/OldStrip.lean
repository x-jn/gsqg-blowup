module

public import Gsqg.Plane.Recovery.OldPlateau
public import Gsqg.Plane.Recovery.Kernel

@[expose] public section

/-!
# The physical derivative of a single older strip

The matrix used at the center is computed by differentiating the actual
velocity law on the plane. The transported support may be arbitrarily
large, since the bound comes from the centered scalar and an integrable
derivative of the kernel at infinity.
-/

noncomputable section

open Set Filter Metric Real MeasureTheory
open scoped Topology ContDiff
namespace Gsqg.Plane.Recovery.Old
open HeatAnalytic OldStrips

variable {α r : ℝ} {f : Field}

theorem K_derivative (ha : 0 < α) (hu : α < 1) (hr : 0 < r)
    (hf : Continuous f) (hc : HasCompactSupport f) (hb : ∀ z, f z ∈ Icc (0:ℝ) 1)
    (hp : ∀ z, Kernel.radius z < 2*r → f z = 1) :
    fderiv ℝ (Local.K α f) 0 = ∫ z : Point, (f z-1) • fderiv ℝ (plane α) (0-z) :=
  (field_derivative ha hu hr hf hb hp (K_sub_one_integrable ha hu hf hc)
    (K_sub_one ha hu hf hc) (zone_mem hr (by simpa using hr.le))).fderiv

theorem single_bound (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ} {f : Field}, 0 < r → Continuous f →
      HasCompactSupport f → (∀ z, f z ∈ Icc (0:ℝ) 1) →
      (∀ z, Kernel.radius z < 2*r → f z = 1) →
      ∀ {x : Point}, ‖x‖ ≤ r → ∀ n : ℕ,
        ‖iteratedFDeriv ℝ (n+1) (Local.K α f) x‖ ≤ analytic C n * r ^ (-α) * (r^n)⁻¹ := by
  obtain ⟨C,hC,hb⟩ := field_bound ha hu
  refine ⟨C,hC,?_⟩
  intro r f hr hf hc hv hp x hx n
  exact hb hr hf hv hp (K_sub_one_integrable ha hu hf hc) (K_sub_one ha hu hf hc) hx n

theorem K_derivative_continuous {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : X → Field} (ha : 0 < α) (hu : α < 1) (hr : 0 < r)
    (hf : Continuous (Function.uncurry f)) (hc : ∀ t, HasCompactSupport (f t))
    (hb : ∀ t z, f t z ∈ Icc (0:ℝ) 1)
    (hp : ∀ t z, Kernel.radius z < 2*r → f t z = 1) :
    Continuous (fun t => fderiv ℝ (Local.K α (f t)) 0) := by
  apply (integral_continuous ha hu hr hf hb hp).congr
  intro t
  have ht : Continuous (f t) := hf.comp ((continuous_const (y := t)).prodMk continuous_id)
  exact (K_derivative ha hu hr ht (hc t) (hb t) (hp t)).symm

end Gsqg.Plane.Recovery.Old
