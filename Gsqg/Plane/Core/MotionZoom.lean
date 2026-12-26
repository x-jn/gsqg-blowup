module

public import Gsqg.Plane.Core.Motion
public import Gsqg.Plane.Core.Zoom
public import Gsqg.Plane.Exterior.Coordinates

/-!
# Changes of scale in a material frame

Dilation conjugates a general area-preserving motion. The increment kernel
scales with both of its observation points, so the change of length unit
continues to hold when a material point is subtracted. Absolute convergence
is tracked independently for the increment and for each uncentred term.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Core

variable {α T t σ : ℝ} {v V Φ Ψ : Velocity}

private theorem zoom_contDiffOn (σ : ℝ)
    (h : ContDiffOn ℝ ∞ v.uncurry (Local.Slab T)) :
    ContDiffOn ℝ ∞ (zoom σ v).uncurry (Local.Slab T) := by
  let g : Local.Z → Local.Z := fun p => (p.1,σ • p.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk (contDiff_snd.const_smul σ)
  have hm : MapsTo g (Local.Slab T) (Local.Slab T) := fun _ hp => ⟨hp.1,trivial⟩
  exact (h.comp hg.contDiffOn hm).const_smul σ⁻¹

/-- The inverse of any such motion also preserves area. -/
theorem Motion.backward_preserving (h : Motion T v Φ Ψ) (ht : t ∈ Icc 0 T) :
    MeasurePreserving (Ψ t) := by
  have hc {U : Velocity} (hs : ContDiffOn ℝ ∞ U.uncurry (Local.Slab T)) : Measurable (U t) :=
    (hs.continuousOn.comp_continuous ((continuous_const : Continuous (fun _ : Point => t)).prodMk continuous_id)
      (fun _ => ⟨ht,trivial⟩)).measurable
  let e : Point ≃ᵐ Point :=
    { toFun := Φ t
      invFun := Ψ t
      left_inv := h.left t ht
      right_inv := h.right t ht
      measurable_toFun := hc h.forward
      measurable_invFun := hc h.backward }
  exact MeasurePreserving.symm e (h.preserving t ht)

/-- The two-sided motion scales without any reflection condition. -/
theorem Motion.zoom (h : Motion T v Φ Ψ) (hσ : 0 < σ) :
    Motion T (Core.zoom σ v) (Core.zoom σ Φ) (Core.zoom σ Ψ) := by
  refine ⟨h.positive,zoom_contDiffOn σ h.smooth,zoom_contDiffOn σ h.forward,
    zoom_contDiffOn σ h.backward,?_,?_,?_,fun r hr => zoom_preserving hσ (h.preserving r hr),?_⟩
  · funext z
    simp only [Core.zoom,h.initial,id_eq,inv_smul_smul₀ hσ.ne']
  · intro r hr z
    simp only [Core.zoom,smul_inv_smul₀ hσ.ne',h.left r hr _,inv_smul_smul₀ hσ.ne']
  · intro r hr z
    simp only [Core.zoom,smul_inv_smul₀ hσ.ne',h.right r hr _,inv_smul_smul₀ hσ.ne']
  · intro z r hr
    simp only [Core.zoom,smul_inv_smul₀ hσ.ne']
    exact (h.trajectory (σ • z) r hr).const_smul σ⁻¹

/-- In product coordinates, subtract the value of the actual velocity at
the origin. `RelativeLaw` records convergence of both integrals. -/
def relativeK (α : ℝ) (q : Field) (z : Point) : Point :=
  Local.K α q z - Local.K α q 0

@[simp] theorem relativeK_zero (α : ℝ) (q : Field) : relativeK α q 0 = 0 := sub_self _

/-- The increment and the absolute velocity have the same spatial derivative. -/
theorem relativeK_deriv (α : ℝ) (q : Field) (z : Point) :
    fderiv ℝ (relativeK α q) z = fderiv ℝ (Local.K α q) z := by
  unfold relativeK
  rw [fderiv_sub_const]

theorem relativeK_scaledSeed (α : ℝ) (hσ : 0 < σ) (q : Field) (z : Point) :
    relativeK α (scaledSeed α σ q) z = σ⁻¹ • relativeK α q (σ • z) := by
  rw [relativeK,relativeK,K_scaledSeed α hσ,K_scaledSeed α hσ,smul_zero,smul_sub]

/-- The component is transported by the specified inverse motion. Its
absolute convolution converges at every point before the subtraction. -/
structure RelativeLaw (α T : ℝ) (f : Field) (v V Ψ : Velocity) : Prop where
  integrable : ∀ t ∈ Icc 0 T, ∀ z : Point,
    Integrable (fun y : E => (f ∘ Ψ t) (z - Local.L.symm y) • kernel α y)
  law : ∀ t ∈ Icc 0 T, v t = relativeK α (f ∘ Ψ t) + V t

variable {f : Field}

/-- Both the velocity law and the convergence certificate commute with
the common change of length unit. -/
theorem RelativeLaw.zoom (h : RelativeLaw α T f v V Ψ) (hσ : 0 < σ) :
    RelativeLaw α T (scaledSeed α σ f) (Core.zoom σ v) (Core.zoom σ V) (Core.zoom σ Ψ) := by
  constructor
  · intro r hr z
    rw [scaledSeed_comp_zoom α hσ]
    exact (scaledSeed_integrable_iff α hσ _ z).mpr (h.integrable r hr (σ • z))
  · intro r hr
    funext z
    rw [scaledSeed_comp_zoom α hσ,Pi.add_apply,relativeK_scaledSeed α hσ,
      Core.zoom,h.law r hr,Pi.add_apply,smul_add]
    rfl

/-- The actual observations can still be made on the absolute convolution. -/
theorem RelativeLaw.observe (h : RelativeLaw α T f v V Ψ) (ht : t ∈ Icc 0 T) :
    fderiv ℝ (v t) 0 = Core.observe α f Ψ V t := by
  have he : v t = fun z =>
      (Local.K α (f ∘ Ψ t) + V t) z - Local.K α (f ∘ Ψ t) 0 := by
    rw [h.law t ht]
    funext z
    simp only [Pi.add_apply,relativeK,sub_add_eq_add_sub]
  rw [he,fderiv_sub_const]
  rfl

/-- When the two absolute convolutions converge, centering after integration
agrees with taking the difference of kernels before integration. -/
theorem relativeK_eq_inc (α : ℝ) (q : Field)
    (hq : ∀ z : Point, Integrable (fun y : E => q (z - Local.L.symm y) • kernel α y)) :
    relativeK α q = Exterior.inc α (fun y => q (Local.L.symm y)) := by
  let H := fun (z : Point) (y : E) => q (Local.L.symm y) • kernel α (Local.L z - y)
  have hi (z : Point) : Integrable (H z) := by
    rw [← integrable_comp_sub_left (H z) (Local.L z)]
    simpa only [H,map_sub,Local.L.symm_apply_apply,sub_sub_cancel] using hq z
  have he (z : Point) : Local.K α q z = Local.L.symm (∫ y, H z y) := by
    rw [← integral_sub_left_eq_self (H z) volume (Local.L z)]
    simp only [H,Local.K,map_sub,Local.L.symm_apply_apply,sub_sub_cancel]
  funext z
  rw [relativeK,he,he,← map_sub,← integral_sub (hi z) (hi 0)]
  simp only [Exterior.inc,Exterior.inChart,Function.comp_apply,centeredVelocity,
    kernelIncrement,smul_sub,H,map_zero]

theorem relativeK_eq_inc_of_input (ha : 0 < α) (hb : α < 1)
    {q : Field} (hq : Local.BddInput q) :
    relativeK α q = Exterior.inc α (fun y => q (Local.L.symm y)) :=
  relativeK_eq_inc α q (hq.integrable ha hb)

/-- A convergent transported scalar gives the same split in either chart. -/
theorem RelativeLaw.inc (h : RelativeLaw α T f v V Ψ) (ht : t ∈ Icc 0 T) :
    v t = Exterior.inc α (fun y => f (Ψ t (Local.L.symm y))) + V t := by
  rw [h.law t ht,relativeK_eq_inc α _ (h.integrable t ht)]
  rfl

/-- A compact component remains a valid absolutely convergent input when
transported by a motion on the entire plane. -/
theorem Motion.component_input (h : Motion T v Φ Ψ) (ht : t ∈ Icc 0 T)
    (hc : Continuous f) (hk : HasCompactSupport f) : Local.BddInput (f ∘ Ψ t) := by
  have hs {U : Velocity} (hu : ContDiffOn ℝ ∞ U.uncurry (Local.Slab T)) : Continuous (U t) :=
    hu.continuousOn.comp_continuous
      ((continuous_const : Continuous (fun _ : Point => t)).prodMk continuous_id)
      (fun _ => ⟨ht,trivial⟩)
  have hg := hc.comp (hs h.backward)
  have hK : IsCompact (Φ t '' tsupport f) := hk.image (hs h.forward)
  obtain ⟨M,hM⟩ := (hK.image ((Local.continuous_W 2).mul hg.abs)).bddAbove
  refine ⟨hg,max M 0,le_max_right _ _,fun x => ?_⟩
  by_cases he : (f ∘ Ψ t) x = 0
  · rw [he,abs_zero,mul_zero]
    exact le_max_right _ _
  · have hx : x ∈ Φ t '' tsupport f :=
      ⟨Ψ t x,subset_tsupport f he,h.right t ht x⟩
    exact (hM ⟨x,hx,rfl⟩).trans (le_max_left _ _)

/-- A velocity split expressed via kernel increments yields an absolute
relative law for a compact core. Exterior densities need not decay. -/
theorem Motion.relativeLaw_of_inc (h : Motion T v Φ Ψ) (ha : 0 < α) (hb : α < 1)
    (hc : Continuous f) (hk : HasCompactSupport f)
    (he : ∀ t ∈ Icc 0 T, v t = Exterior.inc α (fun y => f (Ψ t (Local.L.symm y))) + V t) :
    RelativeLaw α T f v V Ψ := by
  refine ⟨fun _ ht => (h.component_input ht hc hk).integrable ha hb,?_⟩
  intro r hr
  rw [relativeK_eq_inc_of_input ha hb (h.component_input hr hc hk)]
  exact he r hr

/-- Simultaneous scaling of both observation points in the Euclidean
increment kernel, including at either singularity. -/
theorem kernelIncrement_scale (α : ℝ) (hσ : 0 < σ) (x y z : E) :
    σ ^ (-α) • kernelIncrement α x y z =
      σ • kernelIncrement α (σ • x) (σ • y) (σ • z) := by
  have hk (w : E) : σ ^ (-α) • kernel α w = σ • kernel α (σ • w) := by
    have he := Spatial.kernel_scale (inv_pos.mpr hσ) α (σ • w)
    rwa [inv_smul_smul₀ hσ.ne', inv_inv, Real.inv_rpow hσ.le, ← Real.rpow_neg hσ.le] at he
  rw [kernelIncrement,kernelIncrement,smul_sub,hk,hk,smul_sub,smul_sub,smul_sub]

private theorem increment_integrand (α : ℝ) (hσ : 0 < σ) (q : E → ℝ) (x y : E) :
    (fun z : E => (σ ^ (-α) * q (σ • z)) • kernelIncrement α x y z) =
      (fun z : E => σ • (q (σ • z) • kernelIncrement α (σ • x) (σ • y) (σ • z))) := by
  funext z
  rw [mul_comm, mul_smul, kernelIncrement_scale α hσ, smul_comm]

/-- Convergence of the kernel difference is preserved, even when the two
separate velocity integrals do not exist. -/
theorem increment_integrable_scaled_iff (α : ℝ) (hσ : 0 < σ) (q : E → ℝ) (x y : E) :
    Integrable (fun z => (σ ^ (-α) * q (σ • z)) • kernelIncrement α x y z) ↔
      Integrable (fun z => q z • kernelIncrement α (σ • x) (σ • y) z) := by
  rw [increment_integrand α hσ]
  let g := fun z : E => q z • kernelIncrement α (σ • x) (σ • y) z
  exact (integrable_smul_iff hσ.ne' (fun z => g (σ • z))).trans
    (integrable_comp_smul_iff volume g hσ.ne')

theorem integral_increment_scaled (α : ℝ) (hσ : 0 < σ) (q : E → ℝ) (x y : E) :
    (∫ z, (σ ^ (-α) * q (σ • z)) • kernelIncrement α x y z) =
      σ⁻¹ • ∫ z, q z • kernelIncrement α (σ • x) (σ • y) z := by
  rw [increment_integrand α hσ, integral_smul,
    Measure.integral_comp_smul_of_nonneg volume
      (fun z => q z • kernelIncrement α (σ • x) (σ • y) z) σ (hR := hσ.le),
    finrank_euclideanSpace_fin, smul_smul, show σ * (σ ^ 2)⁻¹ = σ⁻¹ by field_simp]

theorem centeredVelocity_scaled (α : ℝ) (hσ : 0 < σ) (q : E → ℝ) (x : E) :
    centeredVelocity α (fun y => σ ^ (-α) * q (σ • y)) x =
      σ⁻¹ • centeredVelocity α q (σ • x) := by
  simpa only [centeredVelocity, smul_zero] using integral_increment_scaled α hσ q x 0

/-- The product chart commutes with the dilation, also for the densities
obtained by subtracting a constant plateau. -/
theorem inc_scaled (α : ℝ) (hσ : 0 < σ) (q : E → ℝ) (x : Point) :
    Exterior.inc α (fun y => σ ^ (-α) * q (σ • y)) x =
      σ⁻¹ • Exterior.inc α q (σ • x) := by
  simp only [Exterior.inc, Exterior.inChart, Function.comp_apply,
    centeredVelocity_scaled α hσ, map_smul]

end Gsqg.Plane.Core
