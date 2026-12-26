module

public import Gsqg.Plane.Core.Basic
public import Gsqg.Plane.SobolevScale

/-!
# Changing the length unit for all ordinary strips

The scalar has factor σ^(-α) and the velocities and trajectories have
factor σ⁻¹. The two Jacobian factors in the flow cancel, and the
observed matrix stays unchanged. The time interval stays fixed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Core

variable {α C η T σ : ℝ} {v V Φ Ψ : Velocity}

private theorem kernel_integrand (α : ℝ) (hσ : 0 < σ) (q : Field) (z : Point) :
    (fun y : E => scaledSeed α σ q (z - Local.L.symm y) • kernel α y) =
      (fun y : E => σ • (q (σ • z - Local.L.symm (σ • y)) • kernel α (σ • y))) := by
  funext y
  have hk := Spatial.kernel_scale (inv_pos.mpr hσ) α (σ • y)
  rw [inv_smul_smul₀ hσ.ne', inv_inv, Real.inv_rpow hσ.le, ← Real.rpow_neg hσ.le] at hk
  rw [scaledSeed, smul_sub, map_smul, mul_comm, mul_smul, hk, smul_comm]

/-- The change of scale preserves absolute convergence at corresponding points. -/
theorem scaledSeed_integrable_iff (α : ℝ) (hσ : 0 < σ) (q : Field) (z : Point) :
    Integrable (fun y : E => scaledSeed α σ q (z - Local.L.symm y) • kernel α y) ↔
      Integrable (fun y : E => q (σ • z - Local.L.symm y) • kernel α y) := by
  rw [kernel_integrand α hσ]
  let g := fun y : E => q (σ • z - Local.L.symm y) • kernel α y
  exact (integrable_smul_iff hσ.ne' (fun y => g (σ • y))).trans
    (integrable_comp_smul_iff volume g hσ.ne')

/-- Covariance of the actual planar convolution, in product coordinates. -/
theorem K_scaledSeed (α : ℝ) (hσ : 0 < σ) (q : Field) (z : Point) :
    Local.K α (scaledSeed α σ q) z = σ⁻¹ • Local.K α q (σ • z) := by
  unfold Local.K
  rw [kernel_integrand α hσ, integral_smul, Measure.integral_comp_smul_of_nonneg volume
    (fun y : E => q (σ • z - Local.L.symm y) • kernel α y) σ (hR := hσ.le),
    finrank_euclideanSpace_fin, smul_smul,
    show σ * (σ ^ 2)⁻¹ = σ⁻¹ by field_simp, map_smul]

theorem scaledSeed_comp_zoom (α : ℝ) (hσ : 0 < σ) (q : Field) (Ψ : Velocity) (t : ℝ) :
    scaledSeed α σ q ∘ zoom σ Ψ t = scaledSeed α σ (q ∘ Ψ t) := by
  funext z
  simp only [scaledSeed, zoom, Function.comp_apply, smul_inv_smul₀ hσ.ne']

theorem fderiv_zoom (hσ : 0 < σ) (v : Velocity) (t : ℝ) (z : Point) :
    fderiv ℝ (zoom σ v t) z = fderiv ℝ (v t) (σ • z) := by
  change fderiv ℝ (σ⁻¹ • (fun x => v t (σ • x))) z = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, inv_smul_smul₀ hσ.ne']

/-- Observing at the origin commutes with changing the length unit. -/
theorem observe_scaledSeed (α : ℝ) (hσ : 0 < σ) (q : Field) (Ψ V : Velocity) :
    observe α (scaledSeed α σ q) (zoom σ Ψ) (zoom σ V) = observe α q Ψ V := by
  funext t
  let u : Velocity := fun s => Local.K α (q ∘ Ψ s) + V s
  have he : Local.K α (scaledSeed α σ q ∘ zoom σ Ψ t) + zoom σ V t = zoom σ u t := by
    funext z
    rw [scaledSeed_comp_zoom α hσ, Pi.add_apply, K_scaledSeed α hσ]
    exact (smul_add σ⁻¹ _ _).symm
  rw [observe, he, fderiv_zoom hσ, smul_zero]
  rfl

private theorem zoom_smooth (σ : ℝ)
    (h : ContDiffOn ℝ ∞ v.uncurry (Local.Slab T)) :
    ContDiffOn ℝ ∞ (zoom σ v).uncurry (Local.Slab T) := by
  let g : ℝ × Point → ℝ × Point := fun p => (p.1, σ • p.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk (contDiff_snd.const_smul σ)
  have hm : MapsTo g (Local.Slab T) (Local.Slab T) := fun _ hp => ⟨hp.1, trivial⟩
  exact (h.comp hg.contDiffOn hm).const_smul σ⁻¹

private theorem zoom_odd (σ : ℝ)
    (h : ∀ t ∈ Icc 0 T, ∀ z, v t (-z) = -(v t z)) :
    ∀ t ∈ Icc 0 T, ∀ z, zoom σ v t (-z) = -(zoom σ v t z) := by
  intro t ht z
  simp only [zoom, smul_neg, h t ht]

/-- A volume preserving map still preserves volume after conjugation
by a dilation. It preserves the dilated measure since this is a constant
multiple of volume. -/
theorem zoom_preserving (hσ : 0 < σ) {t : ℝ} (h : MeasurePreserving (Φ t)) :
    MeasurePreserving (zoom σ Φ t) := by
  let a : Point → Point := (σ • ·)
  let b : Point → Point := (σ⁻¹ • ·)
  have ha : Measurable a := measurable_const_smul σ
  have hb : Measurable b := measurable_const_smul σ⁻¹
  have hp : MeasurePreserving (Φ t) (Measure.map a volume) (Measure.map a volume) := by
    have hPlane : (volume : Measure Point).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      infer_instance
    unfold a
    rw [Measure.map_addHaar_smul (volume : Measure Point) hσ.ne']
    exact h.smul_measure _
  have hm : MeasurePreserving b (Measure.map a volume) volume := by
    refine ⟨hb, ?_⟩
    rw [Measure.map_map hb ha, show b ∘ a = id from funext (inv_smul_smul₀ hσ.ne'),
      Measure.map_id]
  exact hm.comp (hp.comp (show MeasurePreserving a volume (Measure.map a volume) from ⟨ha,rfl⟩))

theorem Flow.zoom (h : Flow T v Φ Ψ) (hσ : 0 < σ) :
    Flow T (Core.zoom σ v) (Core.zoom σ Φ) (Core.zoom σ Ψ) := by
  refine ⟨h.positive, zoom_smooth σ h.smooth, zoom_smooth σ h.forward,
    zoom_smooth σ h.backward, zoom_odd σ h.odd, zoom_odd σ h.forward_odd,
    ?_, ?_, ?_, fun t ht => zoom_preserving hσ (h.preserving t ht), ?_⟩
  · funext z
    simp only [Core.zoom, h.initial, id_eq, inv_smul_smul₀ hσ.ne']
  · intro t ht z
    simp only [Core.zoom, smul_inv_smul₀ hσ.ne', h.left t ht _, inv_smul_smul₀ hσ.ne']
  · intro t ht z
    simp only [Core.zoom, smul_inv_smul₀ hσ.ne', h.right t ht _, inv_smul_smul₀ hσ.ne']
  · intro z t ht
    simp only [Core.zoom, smul_inv_smul₀ hσ.ne']
    exact (h.trajectory (σ • z) t ht).const_smul σ⁻¹

theorem iteratedFDeriv_zoom (h : ContDiffOn ℝ ∞ V.uncurry (Local.Slab T))
    (σ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) (n : ℕ) (z : Point) :
    iteratedFDeriv ℝ n (zoom σ V t) z =
      (σ⁻¹ * σ ^ n) • iteratedFDeriv ℝ n (V t) (σ • z) := by
  have hs : ContDiff ℝ n (V t) :=
    (h.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
      (fun _ => ⟨ht, trivial⟩)).of_le (by simp)
  have hd : ContDiff ℝ n (fun z => V t (σ • z)) := hs.comp (contDiff_id.const_smul σ)
  unfold zoom
  rw [iteratedFDeriv_const_smul_apply' hd.contDiffAt, iteratedFDeriv_comp_const_smul σ hs,
    smul_smul]

theorem Background.zoom (h : Background C η T V) (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    Background C η T (Core.zoom σ V) := by
  refine ⟨zoom_smooth σ h.smooth, zoom_odd σ h.odd, ?_, ?_, ?_, ?_⟩
  · intro t ht z
    rw [fderiv_zoom hσ]
    exact h.free t ht _
  · intro t ht z
    rw [Core.zoom, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
    refine (mul_le_mul_of_nonneg_left (h.small t ht _) (inv_nonneg.mpr hσ.le)).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg hσ.le, mul_left_comm, inv_mul_cancel_left₀ hσ.ne']
  · intro t ht s hs
    rw [fderiv_zoom hσ, fderiv_zoom hσ, smul_zero]
    exact h.rate _ ht _ hs
  · intro t ht n hn z hz
    rw [iteratedFDeriv_zoom h.smooth σ ht n, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hs : ‖σ • z‖ ≤ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hσ.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hσ').trans hz
    have hp : σ⁻¹ * σ ^ n ≤ 1 :=
      (inv_mul_le_iff₀ hσ).mpr (by rw [mul_one]; exact pow_le_of_le_one hσ.le hσ' hn.ne')
    exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans (h.analytic _ ht _ hn _ hs)

variable {X : Type} [TopologicalSpace X] {f : X → Field}

theorem Joint.zoom {w : X → Velocity} (h : Joint T w) (σ : ℝ) :
    Joint T (fun x => Core.zoom σ (w x)) := by
  let g : X × Icc (0 : ℝ) T × Point → X × Icc (0 : ℝ) T × Point :=
    fun p => (p.1, p.2.1, σ • p.2.2)
  have hg : Continuous g := continuous_fst.prodMk
    (continuous_snd.fst.prodMk (continuous_snd.snd.const_smul σ))
  unfold Joint at h
  exact (h.comp hg).const_smul σ⁻¹

/-- A family satisfying the physical law gives a family satisfying the
same law on the rescaled trial data. -/
def Family.zoom (F : Family α C η T f) (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    Family α C η T (fun x => scaledSeed α σ (f x)) where
  v x := Core.zoom σ (F.v x)
  V x := Core.zoom σ (F.V x)
  Φ x := Core.zoom σ (F.Φ x)
  Ψ x := Core.zoom σ (F.Ψ x)
  flow x := (F.flow x).zoom hσ
  background x := (F.background x).zoom hσ hσ'
  law x t ht := by
    funext z
    rw [scaledSeed_comp_zoom α hσ, Pi.add_apply, K_scaledSeed α hσ,
      Core.zoom, F.law x t ht, Pi.add_apply, smul_add]
    rfl
  continuous_V := F.continuous_V.zoom σ
  continuous_Φ := F.continuous_Φ.zoom σ
  continuous_Ψ := F.continuous_Ψ.zoom σ
  continuous_DV := by
    simp only [fderiv_zoom hσ, smul_zero]
    exact F.continuous_DV

variable (a : StripSpace.Parameters)

private theorem scaledSeed_add_packet (hσ : 0 < σ) (α : ℝ) (q b : Field) :
    scaledSeed α σ (fun z => q z + σ ^ α * b (σ⁻¹ • z)) = scaledSeed α σ q + b := by
  funext z
  rw [scaledSeed, Pi.add_apply, scaledSeed, inv_smul_smul₀ hσ.ne', mul_add, ← mul_assoc (σ ^ (-α)),
    Real.rpow_neg hσ.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hσ α).ne', one_mul]

/-- All the later amplitudes are restored by the same change of units. -/
theorem scaledSeed_trial (hσ : 0 < σ) (q : Field) (x : a.enlarge.space) :
    scaledSeed a.α σ (trial a q σ x) = scaledSeed a.α σ q + rest a x 0 :=
  scaledSeed_add_packet hσ a.α q (rest a x 0)

theorem scaledSeed_partialSum (hσ : 0 < σ) (q : Field) (x : a.enlarge.space) (j : ℕ) :
    scaledSeed a.α σ (partialSum a q σ x j) = prefixField a q σ x j :=
  scaledSeed_add_packet hσ a.α q (block a x j)

theorem observe_prefixField (hσ : 0 < σ) (q : Field) (x : a.enlarge.space) (j : ℕ)
    (Ψ V : Velocity) :
    observe a.α (prefixField a q σ x j) (zoom σ Ψ) (zoom σ V) =
      observe a.α (partialSum a q σ x j) Ψ V := by
  rw [← scaledSeed_partialSum a hσ, observe_scaledSeed _ hσ]

end Gsqg.Plane.Core
