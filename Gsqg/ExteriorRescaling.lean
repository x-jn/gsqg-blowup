module

public import Gsqg.ExteriorZero
public import Gsqg.ExteriorJets
public import Gsqg.Reflection

@[expose] public section

/-!
# Exact spatial scaling of first-strip exterior data

The period cell carries ordinary area. The rescaled, zero-extended
source has L¹ distance δ⁻² times the original distance. Its support,
size and parity conditions are independent of the representative.
-/

noncomputable section
open Set Real Filter MeasureTheory
namespace Gsqg.ExteriorRescaling
open ExteriorGaussian FirstScale

abbrev CellSource := Point →₁[volume.restrict cell] ℝ
variable {δ γ c₁ L : ℝ}

theorem rescale_integrable (hδ : 0 < δ) (θ : CellSource) :
    Integrable fun p : Point => cell.indicator θ (δ • p) := by
  have hPlane : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have hi : IntegrableOn θ cell := memLp_one_iff_integrable.mp (Lp.memLp θ)
  exact ((integrable_indicator_iff measurableSet_Icc).mpr hi).comp_smul hδ.ne'

def rescale (hδ : 0 < δ) (θ : CellSource) : Source :=
  (memLp_one_iff_integrable.mpr (rescale_integrable hδ θ)).toLp _

theorem rescale_ae (hδ : 0 < δ) (θ : CellSource) :
    rescale hδ θ =ᵐ[volume] fun p => cell.indicator θ (δ • p) :=
  MemLp.coeFn_toLp _

theorem rescale_dist (hδ : 0 < δ) (θ ψ : CellSource) :
    dist (rescale hδ θ) (rescale hδ ψ) = (δ^2)⁻¹ * dist θ ψ := by
  have hPlane : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  rw [dist_eq_norm,L1.norm_eq_integral_norm,dist_eq_norm,L1.norm_eq_integral_norm]
  have he : (∫ p, ‖(rescale hδ θ - rescale hδ ψ) p‖) =
      ∫ p : Point, cell.indicator (fun x => ‖θ x - ψ x‖) (δ • p) := by
    apply integral_congr_ae
    filter_upwards [rescale_ae hδ θ,rescale_ae hδ ψ,
      Lp.coeFn_sub (rescale hδ θ) (rescale hδ ψ)] with p hθ hψ h
    rw [h,Pi.sub_apply,hθ,hψ]
    by_cases hmem : δ • p ∈ cell <;> simp [hmem]
  rw [he,Measure.integral_comp_smul_of_nonneg volume _ δ (hR := hδ.le),
    show Module.finrank ℝ Point = 2 by simp [Point,Module.finrank_prod],
    integral_indicator (show MeasurableSet cell from measurableSet_Icc),smul_eq_mul]
  congr 1
  exact integral_congr_ae ((Lp.coeFn_sub θ ψ).mono fun _ h => congrArg norm h.symm)

theorem transfer (hδ : 0 < δ) {Q : Point → Prop}
    (h : ∀ᵐ p ∂volume.restrict cell, Q p) :
    ∀ᵐ p ∂volume, δ • p ∈ cell → Q (δ • p) := by
  apply ae_of_ae_map (f := fun p : Point => δ • p) (p := fun p => p ∈ cell → Q p)
    (by fun_prop)
  have hPlane : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  rw [Measure.map_addHaar_smul volume hδ.ne']
  exact Measure.ae_smul_measure ((ae_restrict_iff' (show MeasurableSet cell from measurableSet_Icc)).mp h) _

theorem rescale_continuous (hδ : 0 < δ) : Continuous (rescale hδ) := by
  apply LipschitzWith.continuous (K := ⟨(δ^2)⁻¹,by positivity⟩)
  exact LipschitzWith.of_dist_le_mul fun θ ψ => (rescale_dist hδ θ ψ).le

theorem rescale_even (hδ : 0 < δ) {θ : CellSource}
    (h : ∀ᵐ p ∂volume.restrict cell, θ (-p) = θ p) :
    ∀ᵐ p ∂volume, rescale hδ θ (-p) = rescale hδ θ p := by
  have hp : MeasurePreserving Neg.neg (volume : Measure Point) volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have he : ∀ᵐ p ∂volume, rescale hδ θ (-p) = cell.indicator θ (δ • -p) :=
    hp.quasiMeasurePreserving.ae (rescale_ae hδ θ)
  filter_upwards [he,rescale_ae hδ θ,transfer hδ h] with p h₁ h₂ h₃
  rw [h₁,h₂,smul_neg]
  have hn : -(δ • p) ∈ cell ↔ δ • p ∈ cell :=
    show δ • p ∈ Neg.neg ⁻¹' cell ↔ δ • p ∈ cell by rw [Reflection.cell_reflected]
  by_cases hx : δ • p ∈ cell
  · rw [indicator_of_mem (hn.mpr hx),indicator_of_mem hx,h₃ hx]
  · rw [indicator_of_notMem (mt hn.mp hx),indicator_of_notMem hx]

theorem rescale_support (hδ : 0 < δ) {θ : CellSource}
    (h : ∀ᵐ p ∂volume.restrict cell, θ p ≠ 0 → |p.2| ≤ 2*γ*δ) :
    ∀ᵐ p ∂volume, rescale hδ θ p ≠ 0 → |p.1| ≤ (2*π/δ)/2 ∧ |p.2| ≤ 2*γ := by
  filter_upwards [rescale_ae hδ θ,transfer hδ h] with p hp hh
  rw [hp]
  intro hn
  have hmem : δ • p ∈ cell := by
    by_contra hbad
    exact hn (indicator_of_notMem hbad _)
  rw [indicator_of_mem hmem] at hn
  have hx : |δ*p.1| ≤ π := abs_le.mpr ⟨hmem.1.1,hmem.2.1⟩
  have hy : |δ*p.2| ≤ 2*γ*δ := hh hmem hn
  rw [abs_mul,abs_of_pos hδ] at hx hy
  constructor
  · rw [show (2*π/δ)/2 = π/δ by ring,le_div_iff₀ hδ]
    exact (mul_comm _ _).trans_le hx
  · exact (mul_le_mul_iff_right₀ hδ).mp (by linarith)

theorem rescale_rough (hδ : 0 < δ) {θ : CellSource}
    (h : ∀ᵐ p ∂volume.restrict cell,
      |θ p| ≤ exp (-(c₁*L)) ∧ (θ p ≠ 0 → |p.2| ≤ 2*γ*δ)) :
    Rough (2*π/δ) γ c₁ L (rescale hδ θ) := by
  constructor
  · filter_upwards [rescale_ae hδ θ,transfer hδ h] with p hp hh
    rw [hp]
    by_cases hmem : δ • p ∈ cell
    · rw [indicator_of_mem hmem]
      exact (hh hmem).1
    · rw [indicator_of_notMem hmem,abs_zero]
      exact (exp_pos _).le
  · have hP : 0 < 2*π/δ := by positivity
    filter_upwards [rescale_support hδ (h.mono fun _ hp => hp.2)] with p hp
    exact fun hn => ⟨(hp hn).1.trans (by linarith), (hp hn).2⟩

open ExteriorZero ExteriorImages
variable {I : Type*} [Nonempty I] {N : ℕ} {f c : ℝ}

def sources (hδ : 0 < δ) (q : I → CellSource) (j : I × Gsqg.ExteriorJets.discs) : Source :=
  rescale hδ (q j.1)

def heights (j : I × Gsqg.ExteriorJets.discs) : ℂ := j.2.val

omit [Nonempty I] in
theorem heights_mem (j : I × Gsqg.ExteriorJets.discs) : heights j ∈ centres :=
  Or.inl j.2.property

theorem psiper {α C : ℝ} (hα : 0 < α) (ha : α < 1) (hc : 0 < c)
    (hc' : c ≤ 1) (hc₁ : 0 < c₁) :
    ∀ᶠ L : ℝ in atTop, ∀ {f γ : ℝ}, f ∈ Icc c C → γ ≤ 1/16 →
      let N := waveCount α L
      ∀ q : I → CellSource,
        (∀ i, ∀ᵐ p ∂volume.restrict cell,
          |q i p| ≤ exp (-(c₁*L)) ∧ (q i p ≠ 0 → |p.2| ≤ 2*γ*(f/N))) →
        ∃ (hN : 0 < N) (hδ : 0 < f/N),
          let θ := sources hδ q
          let ψ := ExteriorLattice.weighted f (valueMode α f N θ heights)
            (verticalMode α f N θ heights)
          Integrable ψ (Mixed.first N hN) ∧
            (∫ k, ψ k ∂Mixed.first N hN) ≤ exp (-(c₁*L)/2) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    ExteriorZero.psiper (J := I × Gsqg.ExteriorJets.discs) (C := C) hα ha hc hc' hc₁]
    with L hL he
  intro f γ hf hγ N q hq
  have hn : 0 < (N:ℝ) := (by linarith : 0 < L).trans_le (waveCount_bounds hα ha hL).2.1
  have hδ := div_pos (hc.trans_le hf.1) hn
  obtain ⟨hN,hi⟩ := he hf hγ (q := sources hδ q) heights_mem
    (fun j => rescale_rough hδ (hq j.1))
  exact ⟨hN,hδ,hi⟩

variable [TopologicalSpace I] [CompactSpace I]

theorem weighted_difference {α : ℝ} (hα : 0 < α) (ha : α < 1)
    (hc : 0 < c) (hc' : c ≤ 1) (hf : c ≤ f) (hN : 0 < N)
    (hp : 16 ≤ period f N) (hδ' : f/N ≤ 1) (q r : C(I,CellSource)) :
    let hδ : 0 < f/N := div_pos (hc.trans_le hf) (by positivity)
    let θ := sources hδ q
    let φ := sources hδ r
    let ψ := ExteriorLattice.weighted f
      (valueMode α f N θ heights - valueMode α f N φ heights)
      (verticalMode α f N θ heights - verticalMode α f N φ heights)
    Integrable ψ (Mixed.first N hN) ∧ (∫ k, ψ k ∂Mixed.first N hN) ≤
      (ExteriorLattice.cost c * ExteriorZero.const α * (f/N)^(-α) *
        (N:ℝ)^3 / period f N * ((f/N)^2)⁻¹) * dist q r := by
  intro hδ θ φ ψ
  have h (j : I × Gsqg.ExteriorJets.discs) : ‖θ j-φ j‖ ≤ ((f/N)^2)⁻¹ * dist q r := by
    rw [← dist_eq_norm]
    exact (rescale_dist hδ (q j.1) (r j.1)).trans_le
      (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (by positivity))
  obtain ⟨hi,hd⟩ := ExteriorZero.weighted_difference hα ha hc hc' hf hN hp hδ' heights_mem
    (by positivity : 0 ≤ ((f/N)^2)⁻¹ * dist q r) h
  exact ⟨hi,hd.trans_eq (by ring)⟩

end Gsqg.ExteriorRescaling
