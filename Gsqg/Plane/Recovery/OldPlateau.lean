module

public import Gsqg.Plane.Recovery.OldDecay
public import Gsqg.Plane.Recovery.OldIntegral

@[expose] public section

/-!
# A single flat strip

The velocity enters only through its increments. In particular, the
derivative at the center is a genuine absolutely convergent integral of
the differentiated full-plane kernel.
-/

noncomputable section

open Set Filter Metric Real MeasureTheory
open scoped Topology ContDiff
namespace Gsqg.Plane.Recovery.Old
open HeatAnalytic OldStrips

variable {α r : ℝ} {f : Field} {V : Point → Point}

theorem field_derivative (ha : 0 < α) (hu : α < 1) (hr : 0 < r)
    (hf : Continuous f) (hb : ∀ z, f z ∈ Icc (0:ℝ) 1)
    (hp : ∀ z, Kernel.radius z < 2*r → f z = 1)
    (hi : ∀ x, Integrable (fun z : Point => (f z-1) • (plane α (x-z) - plane α (0-z))))
    (he : ∀ x, V x - V 0 = ∫ z : Point, (f z-1) • (plane α (x-z) - plane α (0-z)))
    {x : Point} (hx : x ∈ zone r) :
    HasFDerivAt V (∫ z : Point, (f z-1) • fderiv ℝ (plane α) (x-z)) x := by
  obtain ⟨C,_,hC⟩ := majorant ha hu
  apply (hasFDerivAt_sub_const_iff (V 0)).mp
  rw [funext he]
  refine derivative (f := fun z => f z - 1) (k := plane α) (c := fun z => plane α (0-z))
    (zone_open r) hx (hf.sub continuous_const) (zone_smooth hr hp)
    (tail_integrable ha hr C 0) ?_ (fun y _ => hi y)
  intro y hy z
  rw [← norm_iteratedFDeriv_one]
  exact hC hr hb hp 0 y hy z

theorem field_bound (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ} {f : Field} {V : Point → Point},
      0 < r → Continuous f → (∀ z, f z ∈ Icc (0:ℝ) 1) →
      (∀ z, Kernel.radius z < 2*r → f z = 1) →
      (∀ x, Integrable (fun z : Point => (f z-1) • (plane α (x-z) - plane α (0-z)))) →
      (∀ x, V x - V 0 = ∫ z : Point, (f z-1) • (plane α (x-z) - plane α (0-z))) →
      ∀ {x : Point}, ‖x‖ ≤ r → ∀ n : ℕ,
        ‖iteratedFDeriv ℝ (n+1) V x‖ ≤ analytic C n * r ^ (-α) * (r^n)⁻¹ := by
  obtain ⟨C,hC,hb⟩ := majorant ha hu
  refine ⟨C*(1+8/α), by positivity, ?_⟩
  intro r f V hr hf hv hp hi he x hx n
  have hx' := zone_mem hr hx
  have hd : fderiv ℝ V =ᶠ[𝓝 x] fun y =>
      ∫ z : Point, (f z-1) • fderiv ℝ (plane α) (y-z) := by
    filter_upwards [(zone_open r).mem_nhds hx'] with y hy
    exact (field_derivative ha hu hr hf hv hp hi he hy).fderiv
  rw [← norm_iteratedFDeriv_fderiv, (hd.iteratedFDeriv ℝ n).eq_of_nhds]
  refine (higher (f := fun z => f z - 1) (k := plane α) (zone_open r) hx'
    (hf.sub continuous_const) (zone_smooth hr hp)
    (tail_integrable ha hr C) (hb hr hv hp) n).trans ?_
  rw [tail_value ha hr]
  calc
    _ = analytic C n * (8/α) * r ^ (-α) * (r^n)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (merge hC (show 0 ≤ 8/α by positivity) n)
        (by positivity)) (by positivity)

/-- Uniformly separated plateaux yield continuous central matrices. No
uniform bound on the size of the transported supports is needed. -/
theorem integral_continuous {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : X → Field} (ha : 0 < α) (hu : α < 1) (hr : 0 < r)
    (hf : Continuous (Function.uncurry f))
    (hb : ∀ t z, f t z ∈ Icc (0:ℝ) 1)
    (hp : ∀ t z, Kernel.radius z < 2*r → f t z = 1) :
    Continuous (fun t => ∫ z : Point, (f t z-1) • fderiv ℝ (plane α) (0-z)) := by
  obtain ⟨C,_,hC⟩ := majorant ha hu
  have hz : (0 : Point) ∈ zone r := zone_mem hr (by simpa using hr.le)
  refine continuous_of_dominated
    (F := fun t (z : Point) => (f t z-1) • fderiv ℝ (plane α) (0-z))
    ?_ ?_ (tail_integrable ha hr C 0) ?_
  · intro t
    have ht : Continuous (f t) := hf.comp ((continuous_const (y := t)).prodMk continuous_id)
    exact (ht.sub continuous_const).aestronglyMeasurable.smul
      ((measurable_fderiv ℝ (plane α)).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable
  · intro t
    refine ae_of_all _ fun z => ?_
    rw [norm_smul, ← norm_iteratedFDeriv_one]
    exact hC hr (hb t) (hp t) 0 0 hz z
  · refine ae_of_all _ fun z => ?_
    have ht : Continuous (fun t => f t z) :=
      hf.comp (show Continuous (fun t : X => (t,z)) from continuous_id.prodMk continuous_const)
    exact (ht.sub continuous_const).smul continuous_const

end Gsqg.Plane.Recovery.Old
