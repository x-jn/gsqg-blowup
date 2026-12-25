module

public import Gsqg.KernelInfinity
public import Gsqg.KernelSeries

@[expose] public section

/-!
# Finite and infinite cutoff formulas of Proposition 3.9

The finite formula includes the zero atom and the original product
cutoff. The infinite formula restores the scalar multiplier only on
the punctured frequency line, with the separate zero-mode condition.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Gsqg.KernelAssembly
open Multilinear CauchyKernel KernelExpansion KernelInfinity KernelTaylor
open Compactness VerticalJet AnalyticGraph GraphIncrement

variable {α c d ε Q L x y : ℝ} {q : ℝ → ℂ} {ρ χ b : ℝ → ℝ}
    {μ : Measure ℝ} {f : ℝ → Jet (domain ε) 1}

/-- Physical integrand in (r,t) coordinates for a given primitive B. -/
def physical (μ : Measure ℝ) (B : ℝ → ℝ → ℝ) (q : ℝ → ℂ) (L x y : ℝ)
    (f : ℝ → Jet (domain ε) 1) (z : ℝ × ℝ) : ℂ :=
  -q z.2 * ↑(B z.1 (y-z.2 + (GraphIncrement.delta μ L f x z.1 y z.2).re))

theorem physical_integrable (hs : ∀ t ∉ domain ε, q t = 0)
    (he : ε ≤ 1/10) (hy : y ∈ domain ε)
    (hi : Integrable (KernelExpansion.integrand α c χ b q y
      (displacement μ L f x y)) strip) :
    Integrable (physical μ (P α c χ b) q L x y f) (slab (domain ε)) := by
  have hs' : ∀ z, KernelExpansion.integrand α c χ b q y (displacement μ L f x y) z ≠ 0 →
      y-z.2 ∈ domain ε := by
    intro z hz
    by_contra h
    exact hz (by simp [KernelExpansion.integrand, hs _ h])
  refine (ModeContinuity.shifted_integrable hi hs' (domain_diameter he hy)).congr ?_
  exact ae_of_all _ fun z => by
    simp only [KernelExpansion.integrand, displacement, physical, sub_sub_cancel]

/-- A scalar Fourier coefficient cannot be dropped at the origin
without a check on the actual representative. -/
theorem regular_zero (hl : LowFrequency μ α L f) (q : ℝ → ℂ) (y : ℝ) :
    regular α q (L*0) y (f 0) = 0 := by
  have hz : profile (f 0) = 0 := by rw [profile, hl.zero, rep_zero]
  simp [regular, KernelExpansion.symbol, hz]

/-- Recombination in (nl:symbol) using the integral of the regular part
over the whole line and the correction over k≠0. -/
theorem recover_linear (h₀ : 0 < α) (h₁ : α < 1) (hL : 0 < L)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q)
    (hf : AEStronglyMeasurable f μ) (hl : LowFrequency μ α L f)
    (hi : Integrable (fun k => phase (k*x) * regular α q (L*k) y (f k)) μ) :
    let R := fun k => phase (k*x) * regular α q (L*k) y (f k)
    let C := fun k => phase (k*x) * correction α q (L*k) (f k)
    let F := fun k => phase (k*x) * full α q (L*k) y (f k)
    IntegrableOn C ({0}ᶜ : Set ℝ) μ ∧ IntegrableOn F ({0}ᶜ : Set ℝ) μ ∧
      (∫ k, R k ∂μ) + (∫ k in {0}ᶜ, C k ∂μ) = ∫ k in {0}ᶜ, F k ∂μ := by
  intro R C F
  have hc : IntegrableOn C ({0}ᶜ : Set ℝ) μ := correction_integrable h₁ hL hq hqb hf hl x
  have heq : (fun k => R k + C k) =ᵐ[μ.restrict ({0}ᶜ : Set ℝ)] F := by
    filter_upwards [ae_restrict_mem (measurableSet_singleton (0:ℝ)).compl] with k hk
    have h : k ≠ 0 := hk
    unfold R C F
    rw [← mul_add, regular_add_correction h₀ h₁ (mul_ne_zero hL.ne' h) hq]
  have hz : ∀ k ∉ ({0}ᶜ : Set ℝ), R k = 0 := by
    intro k hk
    have h : k = 0 := by simpa using hk
    rw [h]
    unfold R
    rw [regular_zero hl, mul_zero]
  have hir : IntegrableOn R ({0}ᶜ : Set ℝ) μ := hi.integrableOn
  refine ⟨hc, (hir.integrable.add hc).congr heq, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← integral_add hir hc]
  exact integral_congr_ae heq

/-- The regularized double integral before restoring the scalar term. -/
def regularPrimitive (α : ℝ) := P α (coeff α) (fun _ => 1) (offset α)

def regularIntegral (μ : Measure ℝ) (α : ℝ) (q : ℝ → ℂ) (L x y : ℝ)
    (f : ℝ → Jet (domain ε) 1) :=
  ∫ z, physical μ (regularPrimitive α) q L x y f z ∂slab (domain ε)

def zeroTerm (α : ℝ) (q : ℝ → ℂ) (E : Set ℝ) (y : ℝ) : ℂ :=
  ↑(FrozenKernel.C α / (2-α)) * ∫ t in E, q t * (↑(y-t) : ℂ) * ↑(|y-t| ^ (1-α))

def nonlinear (μ : Measure ℝ) (α : ℝ) (q : ℝ → ℂ) (L x y : ℝ)
    (f : ℝ → Jet (domain ε) 1) :=
  ∑' j, form μ α (coeff α) (fun _ => 1) q L x y f j

variable [SigmaFinite μ]

/-- This identity requires no low-frequency restriction. -/
theorem regular_expansion (h₀ : 0 < α) (h₁ : α < 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ domain ε, q t = 0)
    (he : ε ≤ 1/10) (hf : IsGraph μ 1 0 L f) (hL : 0 ≤ L)
    (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32))
    (hr : RealGraph μ f) (hy : y ∈ domain ε) (x : ℝ) :
    let R := fun k => phase (k*x) * regular α q (L*k) y (f k)
    Integrable (physical μ (regularPrimitive α) q L x y f) (slab (domain ε)) ∧
      Integrable R μ ∧ Summable (fun j => ‖form μ α (coeff α) (fun _ => 1) q L x y f j‖) ∧
      regularIntegral μ α q L x y f = zeroTerm α q (domain ε) y +
        (∫ k, R k ∂μ) + nonlinear μ α q L x y f := by
  intro R
  obtain ⟨hi, hR, ha, h⟩ := nl_N0_expansion h₀ h₁ (HeatKernel.coefficient_pos h₀ h₁).le
    (infinite_controlled h₀ h₁) hq hqb hs he hf hL hsmall hr hy x
  have hp := physical_integrable hs he hy hi
  refine ⟨hp, hR, ha, ?_⟩
  refine (integral_prod _ hp).trans ?_
  rw [nl_N0_zero_infinite h₀ h₁ hq hqb hs (domain_compact ε).measurableSet
    (domain_diameter he hy)] at h
  exact h

/-- (nl:Dreg) without any divergent constant. -/
def infinite (μ : Measure ℝ) (α : ℝ) (q : ℝ → ℂ) (L x y : ℝ)
    (f : ℝ → Jet (domain ε) 1) : ℂ :=
  regularIntegral μ α q L x y f + ∫ k in {0}ᶜ, phase (k*x) * correction α q (L*k) (f k) ∂μ

/-- Absolute integrability of both parts of (nl:Dreg) and the pointwise
expansion including the complete nonzero-frequency symbol. -/
theorem nl_N0_infinite (h₀ : 0 < α) (h₁ : α < 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ domain ε, q t = 0)
    (he : ε ≤ 1/10) (hf : IsGraph μ 1 0 L f) (hL : 0 < L)
    (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32))
    (hr : RealGraph μ f) (hl : LowFrequency μ α L f) (hy : y ∈ domain ε) (x : ℝ) :
    let C := fun k => phase (k*x) * correction α q (L*k) (f k)
    let F := fun k => phase (k*x) * full α q (L*k) y (f k)
    Integrable (physical μ (regularPrimitive α) q L x y f) (slab (domain ε)) ∧
      IntegrableOn C ({0}ᶜ : Set ℝ) μ ∧ IntegrableOn F ({0}ᶜ : Set ℝ) μ ∧
      Summable (fun j => ‖form μ α (coeff α) (fun _ => 1) q L x y f j‖) ∧
      infinite μ α q L x y f = zeroTerm α q (domain ε) y +
        (∫ k in {0}ᶜ, F k ∂μ) + nonlinear μ α q L x y f := by
  intro C F
  obtain ⟨hi, hR, ha, h⟩ := regular_expansion h₀ h₁ hq hqb hs he hf hL.le hsmall hr hy x
  obtain ⟨hc, hF, heq⟩ := recover_linear h₀ h₁ hL hq hqb hf.measurable hl hR
  refine ⟨hi, hc, hF, ha, ?_⟩
  rw [infinite, h]
  change _ + ∫ k in {0}ᶜ, C k ∂μ = _
  rw [← heq]
  abel


/-- The primitive of the original product cutoff. -/
def finitePrimitive (ρ : ℝ → ℝ) (d α c r v : ℝ) :=
  ∫ s in (0 : ℝ)..v, cutoff ρ d α c r s

/-- The physical shear for finite d, before horizontal cutoff reduction. -/
def finiteShear (ρ : ℝ → ℝ) (d α c : ℝ) (q : ℝ → ℂ) (E : Set ℝ) (y : ℝ) : ℂ :=
  ∫ z, q z.2 * ↑(cutoff ρ d α c z.1 (y-z.2)) ∂slab E

def finiteSymbol (ρ : ℝ → ℝ) (d α c : ℝ) (q : ℝ → ℂ) (E : Set ℝ)
    (κ y : ℝ) (a : ℝ → ℂ) : ℂ :=
  -finiteShear ρ d α c q E y * a y +
    ∫ t in E, transform (cutoff ρ d α c) κ (y-t) * q t * a t

theorem finite_shear_eq (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hd : 8 ≤ d)
    (he : ε ≤ 1/10) (hy : y ∈ domain ε) (α c : ℝ) (q : ℝ → ℂ) :
    shear α c (fun r => ρ (r/d)) (fun _ => 0) q (domain ε) y =
      finiteShear ρ d α c q (domain ε) y := by
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (domain_compact ε).measurableSet)] with z hz
  have h := domain_diameter he hy z.2 hz
  simp only [G, sub_zero, cutoff_eq α c z.1 hρ hd (by linarith : |y-z.2| ≤ 4)]

theorem finite_symbol_eq (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hd : 8 ≤ d)
    (he : ε ≤ 1/10) (hy : y ∈ domain ε) (α c κ : ℝ) (q a : ℝ → ℂ) :
    KernelExpansion.symbol α c (fun r => ρ (r/d)) (fun _ => 0) q (domain ε) κ y a =
      finiteSymbol ρ d α c q (domain ε) κ y a := by
  rw [KernelExpansion.symbol, finiteSymbol, finite_shear_eq hρ hd he hy]
  congr 1
  refine setIntegral_congr_fun (domain_compact ε).measurableSet fun t ht => ?_
  have h := domain_diameter he hy t ht
  have hG (r : ℝ) : cutoff ρ d α c r (y-t) = ρ (r/d) * potential α c r (y-t) :=
    cutoff_eq α c r hρ hd (by linarith)
  simp only [transform, G, sub_zero, hG]

theorem finite_zero_eq (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hC : Controlled α c (fun r => ρ (r/d)) (fun _ => 0))
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hd : 8 ≤ d)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ domain ε, q t = 0)
    (hdiam : ∀ t ∈ domain ε, |y-t| ≤ 3) :
    (∫ z, pair (P α c (fun r => ρ (r/d)) (fun _ => 0)) q y z ∂strip) =
      ∫ z, row (finitePrimitive ρ d α c) q y z ∂slab (domain ε) := by
  have : IsFiniteMeasure (volume.restrict (domain ε)) :=
    isFiniteMeasure_restrict.mpr (domain_compact ε).measure_lt_top.ne
  have hp := hC.row_P h₀ h₁ hc hq hqb (domain_compact ε).measurableSet hdiam
  rw [pair_eq_row (integrable_pair (hC.integrable_P h₀ h₁ hc) hq hqb y) hp hs hdiam]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (domain_compact ε).measurableSet)] with z hz
  simp only [row, finitePrimitive, P_finite h₀ h₁ hc hρ hd z.1 (hdiam _ hz)]

/-- Proposition 3.9 for finite d. This is the original product cutoff
throughout, including its primitive and its zero-frequency symbol. -/
theorem nl_N0_finite (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hm : Measurable ρ) (hb : ∀ t, |ρ t| ≤ 1)
    (hcut : ∀ t, 1 ≤ |t| → ρ t = 0) (hd : 8 ≤ d)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ domain ε, q t = 0)
    (he : ε ≤ 1/10) (hf : IsGraph μ 1 0 L f) (hL : 0 ≤ L)
    (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32))
    (hr : RealGraph μ f) (hy : y ∈ domain ε) (x : ℝ) :
    let B := finitePrimitive ρ d α c
    let F := fun k => phase (k*x) * finiteSymbol ρ d α c q (domain ε) (L*k) y (profile (f k))
    let A := form μ α c (fun r => ρ (r/d)) q L x y f
    Integrable (physical μ B q L x y f) (slab (domain ε)) ∧ Integrable F μ ∧
      Summable (fun j => ‖A j‖) ∧
      (∫ z, physical μ B q L x y f z ∂slab (domain ε)) =
        (∫ z, row B q y z ∂slab (domain ε)) + (∫ k, F k ∂μ) + ∑' j, A j := by
  intro B F A
  have hC := finite_controlled h₀ h₁ hc hm hb hcut hd
  obtain ⟨hi, hR, ha, h⟩ := nl_N0_expansion h₀ h₁ hc hC hq hqb hs he hf hL hsmall hr hy x
  have hp := physical_integrable hs he hy hi
  have heq : physical μ B q L x y f =ᵐ[slab (domain ε)]
      physical μ (P α c (fun r => ρ (r/d)) (fun _ => 0)) q L x y f := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (domain_compact ε).measurableSet)] with z hz
    have hv := (nl_N0_real he hf hL hsmall hy hz x z.1).2.2.2
    simp only [physical, B, finitePrimitive, P_finite h₀ h₁ hc hρ hd z.1 hv]
  simp_rw [finite_symbol_eq hρ hd he hy] at hR h
  rw [finite_zero_eq h₀ h₁ hc hC hρ hd hq hqb hs (domain_diameter he hy)] at h
  exact ⟨hp.congr heq.symm, hR, ha, (integral_congr_ae heq).trans ((integral_prod _ hp).trans h)⟩


section Derivative

/-- Real displacement in the original (r,t) variables. -/
def shift (μ : Measure ℝ) (L x y : ℝ) (f : ℝ → Jet (domain ε) 1) (z : ℝ × ℝ) : ℝ :=
  (GraphIncrement.delta μ L f x z.1 y z.2).re

omit [SigmaFinite μ] in
theorem shift_measurable (hf : Integrable f μ) (L x y : ℝ) :
    Measurable (shift μ L x y f) := by
  have h := (measurable_delta hf L x y).comp
    (f := fun z : ℝ × ℝ => (z.1,y-z.2)) (by fun_prop)
  unfold shift
  simpa only [Function.comp_def, sub_sub_cancel] using h

omit [SigmaFinite μ] in
theorem synth_profile_deriv (hf : IsGraph μ 1 0 L f) (hL : 0 ≤ L)
    (hy : y ∈ domain ε) (x s : ℝ) :
    HasDerivAt (fun u => profile (StarProduct.synth μ f (x+L*u)) y)
      (profile (StarProduct.synth μ (dX L f) (x+L*s)) y) s := by
  let A := (coordCLM (domain ε) 1 0 ⟨y,hy⟩).restrictScalars ℝ
  simp only [profile, rep_of_mem _ hy]
  exact A.hasFDerivAt.comp_hasDerivAt s (hf.synth_deriv le_rfl hL x s)

omit [SigmaFinite μ] in
theorem shift_deriv (hf : IsGraph μ 1 0 L f) (hL : 0 ≤ L)
    (hy : y ∈ domain ε) {z : ℝ × ℝ} (ht : z.2 ∈ domain ε) (x s : ℝ) :
    HasDerivAt (fun u => shift μ L (x+L*u) y f z)
      (shift μ L (x+L*s) y (dX L f) z) s := by
  have h := (synth_profile_deriv hf hL hy x s).sub
    (synth_profile_deriv hf hL ht (x-L*z.1) s)
  have he : ∀ u, x-L*z.1+L*u = x+L*u-L*z.1 := fun u => by ring
  simp_rw [he] at h
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h

/-- The scaled horizontal derivative of the regularized physical
integrand, prior to any Fourier correction. -/
def physicalDx (μ : Measure ℝ) (α : ℝ) (q : ℝ → ℂ) (L x y : ℝ)
    (f : ℝ → Jet (domain ε) 1) (z : ℝ × ℝ) : ℂ :=
  -q z.2 * ↑(subtracted α z.1 (y-z.2 + shift μ L x y f z)) *
    ↑(shift μ L x y (dX L f) z)

omit [SigmaFinite μ] in
theorem physicalDx_measurable (h₀ : 0 < α) (h₁ : α < 1)
    (hq : Continuous q) (hf : IsGraph μ 1 0 L f) (hL : 0 ≤ L) (x y : ℝ) :
    Measurable (physicalDx μ α q L x y f) := by
  have hm := shift_measurable (hf.integrable le_rfl) L x y
  have hd := shift_measurable ((hf.dx hL).1.integrable le_rfl) L x y
  have hG : Measurable (Function.uncurry (subtracted α)) :=
    (infinite_controlled h₀ h₁).measurable_G
  have hv := hG.comp (f := fun z : ℝ × ℝ => (z.1,y-z.2+shift μ L x y f z)) (by fun_prop)
  exact ((hq.measurable.comp measurable_snd).neg.mul (Complex.measurable_ofReal.comp hv)).mul
    (Complex.measurable_ofReal.comp hd)

omit [SigmaFinite μ] in
theorem physical_deriv (h₀ : 0 < α) (h₁ : α < 1) (hf : IsGraph μ 1 0 L f)
    (hL : 0 ≤ L) (hy : y ∈ domain ε) {z : ℝ × ℝ} (ht : z.2 ∈ domain ε)
    (hz : z.1 ≠ 0) (q : ℝ → ℂ) (x s : ℝ) :
    HasDerivAt (fun u => physical μ (regularPrimitive α) q L (x+L*u) y f z)
      (physicalDx μ α q L (x+L*s) y f z) s := by
  have h := (shift_deriv hf hL hy ht x s).const_add (y-z.2)
  have hd := (P_derivative h₀ h₁ (HeatKernel.coefficient_pos h₀ h₁).le (fun _ => 1)
    (offset α) hz (y-z.2+shift μ L (x+L*s) y f z)).comp s h
  have he := hd.ofReal_comp.const_mul (-q z.2)
  rw [Complex.ofReal_mul, ← mul_assoc] at he
  exact he

/-- Differentiate the original double integral with the common horizontal
majorant. No condition near zero frequency is imposed here. -/
theorem regular_derivative (h₀ : 0 < α) (h₁ : α < 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ domain ε, q t = 0)
    (he : ε ≤ 1/10) (hf : IsGraph μ 1 0 L f) (hL : 0 ≤ L)
    (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32))
    (hr : RealGraph μ f) (hy : y ∈ domain ε) (x : ℝ) :
    Integrable (physicalDx μ α q L x y f) (slab (domain ε)) ∧
      HasDerivAt (fun s => regularIntegral μ α q L (x+L*s) y f)
        (∫ z, physicalDx μ α q L x y f z ∂slab (domain ε)) 0 := by
  let F := fun s => physical μ (regularPrimitive α) q L (x+L*s) y f
  let D := fun s => physicalDx μ α q L (x+L*s) y f
  let M := 2 * (mass μ 0 0 L (dX L f)).toReal
  have hI (s : ℝ) : Integrable (F s) (slab (domain ε)) :=
    (regular_expansion h₀ h₁ hq hqb hs he hf hL hsmall hr hy _).1
  have hE := domain_compact ε
  have : IsFiniteMeasure (volume.restrict (domain ε)) :=
    isFiniteMeasure_restrict.mpr hE.measure_lt_top.ne
  have hm : Integrable (fun _ : ℝ => Q*M) (volume.restrict (domain ε)) := integrable_const _
  obtain ⟨H, hi, hH⟩ := (infinite_controlled h₀ h₁).envelope
  have haz : ∀ᵐ z ∂slab (domain ε), z.2 ∈ domain ε :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE.measurableSet)
  have hH' : ∀ᵐ z ∂slab (domain ε), ∀ v, |v| ≤ 3 → |subtracted α z.1 v| ≤ H z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hH
  have hb : ∀ᵐ z ∂slab (domain ε), ∀ s ∈ (univ : Set ℝ), ‖D s z‖ ≤ H z.1 * (Q*M) := by
    filter_upwards [haz,hH'] with z hz hm'
    intro s _
    have hv := (nl_N0_real he hf hL hsmall hy hz (x+L*s) z.1).2.2.2
    have hu := (Complex.abs_re_le_norm _).trans
      (delta_uniform (x := x+L*s) (r := z.1) (hf.dx hL).1 le_rfl hy hz)
    unfold D physicalDx shift
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_comm ‖q z.2‖, mul_assoc]
    exact mul_le_mul (hm' _ hv) (mul_le_mul (hqb _) hu (abs_nonneg _)
      ((norm_nonneg _).trans (hqb z.2))) (by positivity) ((abs_nonneg _).trans (hm' _ hv))
  have hdiff : ∀ᵐ z ∂slab (domain ε), ∀ s ∈ (univ : Set ℝ),
      HasDerivAt (fun u => F u z) (D s z) s := by
    have hz : ∀ᵐ z ∂slab (domain ε), z.1 ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
    filter_upwards [haz,hz] with z ht hne
    exact fun s _ => physical_deriv h₀ h₁ hf hL hy ht hne q x s
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (x₀ := 0) (s := univ) univ_mem (Eventually.of_forall fun s => (hI s).1)
    (hI 0) (physicalDx_measurable h₀ h₁ hq hf hL _ _).aestronglyMeasurable hb
    (hi.mul_prod hm) hdiff
  simpa only [F, D, mul_zero, add_zero, regularIntegral] using H



omit [SigmaFinite μ] in
/-- The factor |κ| from differentiation absorbs the singular scalar
multiplier near zero. The derivative already present in the graph norm
supplies the integrable majorant at high frequencies. -/
theorem lowFrequency_dx (h₀ : 0 < α) (h₁ : α < 1) (hL : 0 < L)
    (hf : IsGraph μ 1 0 L f) : LowFrequency μ α L (dX L f) := by
  have hd := (hf.dx hL.le).1
  let T := coord (domain ε) 1 0
  have hm : Measurable (fun k : ℝ => |L*k| ^ (-(1-α))) := by fun_prop
  have hu := (T.continuous.comp_aestronglyMeasurable hd.measurable).norm
  refine ⟨by simp [dX], ?_⟩
  have hi := (hf.integrable le_rfl).norm.add (hd.integrable le_rfl).norm
  refine hi.integrableOn.mono' (hm.aestronglyMeasurable.mul hu.restrict) ?_
  filter_upwards [ae_restrict_mem (measurableSet_singleton (0:ℝ)).compl] with k hk
  have hp := abs_pos.mpr (mul_ne_zero hL.ne' (show k ≠ 0 from hk))
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_coord_le _ _ _ _) (by positivity)).trans ?_
  rw [Pi.add_apply, norm_dX hL.le, ← show |L*k| = L * |k| by rw [abs_mul, abs_of_pos hL],
    show -(1-α) = α-1 by ring, Real.rpow_sub_one hp.ne', ← mul_assoc, div_mul_cancel₀ _ hp.ne',
    ← one_add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rcases le_total |L*k| 1 with h|h
  · exact (Real.rpow_le_one hp.le h h₀.le).trans (by linarith)
  · refine (Real.rpow_le_rpow_of_exponent_le h h₁.le).trans ?_
    rw [Real.rpow_one]
    linarith

omit [SigmaFinite μ] in
theorem real_dx (hf : IsGraph μ 1 0 L f) (hL : 0 ≤ L) (hr : RealGraph μ f) :
    RealGraph μ (dX L f) := by
  intro u v hv
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (synth_profile_deriv hf hL hv u 0)
  have h : HasDerivAt (fun _ : ℝ => (0:ℝ))
      (profile (StarProduct.synth μ (dX L f) u) v).im 0 := by
    simp only [mul_zero, add_zero] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s => (hr _ v hv).symm)
  exact h.unique (hasDerivAt_const _ _)

theorem profile_smul (a : ℂ) (u : Jet (domain ε) 1) (v : ℝ) :
    profile (a • u) v = a * profile u v := by
  simp only [profile, map_smul, rep_smul, Pi.smul_apply, smul_eq_mul]

theorem regular_dx (α : ℝ) (q : ℝ → ℂ) (L k y : ℝ) (f : ℝ → Jet (domain ε) 1) :
    regular α q (L*k) y (dX L f k) =
      (↑(k*L) * Complex.I) * regular α q (L*k) y (f k) := by
  simp only [regular, KernelExpansion.symbol, dX, profile_smul]
  rw [mul_add, ← integral_const_mul]
  congr 1
  · ring
  exact integral_congr_ae (ae_of_all _ fun t => by ring)

theorem correction_dx (α : ℝ) (q : ℝ → ℂ) (L k : ℝ) (f : ℝ → Jet (domain ε) 1) :
    correction α q (L*k) (dX L f k) =
      (↑(k*L) * Complex.I) * correction α q (L*k) (f k) := by
  simp only [correction, pairing, dX, profile_smul]
  rw [mul_left_comm (↑(k*L) * Complex.I), ← integral_const_mul (↑(k*L) * Complex.I)]
  exact congrArg (_ * ·) (integral_congr_ae (ae_of_all _ fun t => by ring))

theorem full_dx (α : ℝ) (q : ℝ → ℂ) (L k y : ℝ) (f : ℝ → Jet (domain ε) 1) :
    full α q (L*k) y (dX L f k) =
      (↑(k*L) * Complex.I) * full α q (L*k) y (f k) := by
  simp only [full, dX, profile_smul]
  rw [mul_add, ← integral_const_mul]
  congr 1
  · ring
  exact integral_congr_ae (ae_of_all _ fun t => by ring)

omit [SigmaFinite μ] in
theorem phase_times {a : ℝ → ℂ} (ha : Integrable a μ) (x : ℝ) :
    Integrable (fun k => phase (k*x) * a k) μ :=
  ha.bdd_mul (c := 1) (by unfold phase; fun_prop) (ae_of_all _ fun _ => (norm_phase _).le)

omit [SigmaFinite μ] in
theorem phase_deriv {a b : ℝ → ℂ} (ha : Integrable a μ) (hb : Integrable b μ)
    (he : ∀ k, b k = (↑(k*L) * Complex.I) * a k) (x : ℝ) :
    HasDerivAt (fun s => ∫ k, phase (k*(x+L*s)) * a k ∂μ)
      (∫ k, phase (k*x) * b k ∂μ) 0 := by
  let U := fun s k => phase (k*(x+L*s)) * a k
  let V := fun s k => phase (k*(x+L*s)) * b k
  have hU (s : ℝ) : Integrable (U s) μ := phase_times ha _
  have hV (s : ℝ) : Integrable (V s) μ := phase_times hb _
  have heq : V 0 = fun k => phase (k*x) * b k := by simp [V]
  rw [← heq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := U) (F' := V)
    (s := univ) (x₀ := 0) univ_mem (Eventually.of_forall fun s => (hU s).1)
    (hU 0) (hV 0).1 ?_ hb.norm ?_).2
  · exact ae_of_all _ fun k s _ => by simp [V]
  refine ae_of_all _ fun k s _ => ?_
  have h : HasDerivAt (fun t => k*(x+L*t)) (k*L) s := by
    simpa using ((((hasDerivAt_id' s).const_mul L).const_add x).const_mul k)
  have hd := (h.ofReal_comp.const_mul Complex.I).cexp.mul_const (a k)
  simp only [U, V, phase, he, mul_assoc, mul_comm Complex.I] at hd ⊢
  convert hd using 1


theorem regular_integrable (h₀ : 0 < α) (h₁ : α < 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ domain ε, q t = 0)
    (he : ε ≤ 1/10) (hy : y ∈ domain ε)
    (hf : Integrable f μ) (hr : RealGraph μ f) (L : ℝ) :
    Integrable (fun k => regular α q (L*k) y (f k)) μ := by
  have h := (nl_N0_linear (infinite_controlled h₀ h₁) hq hqb hs he hy hf hr L 0).1
  refine h.congr (ae_of_all _ fun k => ?_)
  simp only [phase, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
  rfl

/-- The linearized coefficient multiplied by iκ. Its value is zero at
k=0, even when the prescribed input has a nonzero atom. -/
def linearDx (α : ℝ) (q : ℝ → ℂ) (L x y : ℝ) (f : ℝ → Jet (domain ε) 1) (k : ℝ) :=
  phase (k*x) * ((↑(k*L) * Complex.I) * full α q (L*k) y (f k))

@[simp] theorem linearDx_zero (α : ℝ) (q : ℝ → ℂ) (L x y : ℝ) (f : ℝ → Jet (domain ε) 1) :
    linearDx α q L x y f 0 = 0 := by simp [linearDx]

/-- The scalar correction after application of λ∂ₓ. -/
def scalarDx (α : ℝ) (q : ℝ → ℂ) (L x : ℝ) (f : ℝ → Jet (domain ε) 1) (k : ℝ) :=
  phase (k*x) * ((↑(k*L) * Complex.I) * correction α q (L*k) (f k))

@[simp] theorem scalarDx_zero (α : ℝ) (q : ℝ → ℂ) (L x : ℝ) (f : ℝ → Jet (domain ε) 1) :
    scalarDx α q L x f 0 = 0 := by simp [scalarDx]

/-- The directly defined scaled derivative in (nl:Dreg), using only
the regularized integral and the differentiated scalar multiplier. -/
def operatorDx (μ : Measure ℝ) (α : ℝ) (q : ℝ → ℂ) (L x y : ℝ)
    (f : ℝ → Jet (domain ε) 1) : ℂ :=
  (∫ z, physicalDx μ α q L x y f z ∂slab (domain ε)) + ∫ k, scalarDx α q L x f k ∂μ

omit [SigmaFinite μ] in
theorem remove_zero {a : ℝ → ℂ} (hi : IntegrableOn a ({0}ᶜ : Set ℝ) μ) (hz : a 0 = 0) :
    Integrable a μ ∧ (∫ k in {0}ᶜ, a k ∂μ) = ∫ k, a k ∂μ := by
  have he : ∀ k ∉ ({0}ᶜ : Set ℝ), a k = 0 := by
    intro k hk
    rwa [show k = 0 by simpa using hk]
  exact ⟨hi.integrable_of_forall_notMem_eq_zero he,
    setIntegral_eq_integral_of_forall_compl_eq_zero he⟩

/-- The recovery of the symbol for differentiated data uses no
undifferentiated low-frequency assumption. -/
theorem recover_dx (h₀ : 0 < α) (h₁ : α < 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ domain ε, q t = 0)
    (he : ε ≤ 1/10) (hf : IsGraph μ 1 0 L f) (hL : 0 < L)
    (hr : RealGraph μ f) (hy : y ∈ domain ε) (x : ℝ) :
    Integrable (scalarDx α q L x f) μ ∧ Integrable (linearDx α q L x y f) μ ∧
      (∫ k, phase (k*x) * regular α q (L*k) y (dX L f k) ∂μ) +
      (∫ k, scalarDx α q L x f k ∂μ) = ∫ k, linearDx α q L x y f k ∂μ := by
  have hd := (hf.dx hL.le).1
  have hreg := regular_integrable h₀ h₁ hq hqb hs he hy (hd.integrable le_rfl)
    (real_dx hf hL.le hr) L
  obtain ⟨hc,hF,h⟩ := recover_linear h₀ h₁ hL hq hqb hd.measurable
    (lowFrequency_dx h₀ h₁ hL hf) (phase_times hreg x)
  simp_rw [correction_dx] at hc h
  simp_rw [full_dx] at hF h
  obtain ⟨hci,hec⟩ := remove_zero (a := scalarDx α q L x f) hc (scalarDx_zero ..)
  obtain ⟨hFi,hef⟩ := remove_zero (a := linearDx α q L x y f) hF (linearDx_zero ..)
  rw [← hec, ← hef]
  exact ⟨hci,hFi,h⟩

/-- The differentiated expansion in Proposition 3.9 without a
low-frequency hypothesis. The last derivative is of the sum itself,
computed along x+λs. In particular the use of deriv here is justified by
a genuine differentiability assertion. -/
theorem nl_N0_no_low (h₀ : 0 < α) (h₁ : α < 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ domain ε, q t = 0)
    (he : ε ≤ 1/10) (hf : IsGraph μ 1 0 L f) (hL : 0 < L)
    (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32))
    (hr : RealGraph μ f) (hy : y ∈ domain ε) (x : ℝ) :
    let S := fun s => nonlinear μ α q L (x+L*s) y f
    Integrable (physicalDx μ α q L x y f) (slab (domain ε)) ∧
      Integrable (scalarDx α q L x f) μ ∧ Integrable (linearDx α q L x y f) μ ∧
      DifferentiableAt ℝ S 0 ∧
      operatorDx μ α q L x y f = (∫ k, linearDx α q L x y f k ∂μ) + deriv S 0 := by
  intro S
  obtain ⟨hp,hD⟩ := regular_derivative h₀ h₁ hq hqb hs he hf hL.le hsmall hr hy x
  obtain ⟨hc,hF,hrec⟩ := recover_dx h₀ h₁ hq hqb hs he hf hL hr hy x
  have hR := regular_integrable h₀ h₁ hq hqb hs he hy (hf.integrable le_rfl) hr L
  have hR' := regular_integrable h₀ h₁ hq hqb hs he hy ((hf.dx hL.le).1.integrable le_rfl)
    (real_dx hf hL.le hr) L
  have hlin := phase_deriv hR hR' (fun k => regular_dx α q L k y f) x
  have hS : HasDerivAt S ((∫ z, physicalDx μ α q L x y f z ∂slab (domain ε)) -
      ∫ k, phase (k*x) * regular α q (L*k) y (dX L f k) ∂μ) 0 := by
    refine ((hD.sub_const (zeroTerm α q (domain ε) y)).sub hlin).congr_of_eventuallyEq ?_
    refine Eventually.of_forall fun s => ?_
    have h := (regular_expansion h₀ h₁ hq hqb hs he hf hL.le hsmall hr hy (x+L*s)).2.2.2
    simp only [Pi.sub_apply, h, S]
    abel
  refine ⟨hp,hc,hF,hS.differentiableAt,?_⟩
  rw [operatorDx, hS.deriv, ← hrec]
  abel

/-- On the smaller domain of the undifferentiated operator the direct
definition agrees with the actual derivative. -/
theorem nl_N0_agreement (h₀ : 0 < α) (h₁ : α < 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ domain ε, q t = 0)
    (he : ε ≤ 1/10) (hf : IsGraph μ 1 0 L f) (hL : 0 < L)
    (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32))
    (hr : RealGraph μ f) (hl : LowFrequency μ α L f) (hy : y ∈ domain ε) (x : ℝ) :
    HasDerivAt (fun s => infinite μ α q L (x+L*s) y f) (operatorDx μ α q L x y f) 0 := by
  have hD := (regular_derivative h₀ h₁ hq hqb hs he hf hL.le hsmall hr hy x).2
  have hC : IntegrableOn (fun k => correction α q (L*k) (f k)) ({0}ᶜ : Set ℝ) μ := by
    simpa only [phase, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul] using
      correction_integrable h₁ hL hq hqb hf.measurable hl 0
  have hC' : IntegrableOn (fun k => correction α q (L*k) (dX L f k)) ({0}ᶜ : Set ℝ) μ := by
    simpa only [phase, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul] using
      correction_integrable h₁ hL hq hqb (hf.dx hL.le).1.measurable
        (lowFrequency_dx h₀ h₁ hL hf) 0
  have hd := phase_deriv hC hC' (fun k => correction_dx α q L k f) x
  have hdx : IntegrableOn (scalarDx α q L x f) ({0}ᶜ : Set ℝ) μ := by
    have h := phase_times hC' x
    simp_rw [correction_dx] at h
    exact h
  have he := (remove_zero hdx (scalarDx_zero ..)).2
  simp_rw [correction_dx] at hd
  rw [operatorDx, ← he]
  exact hD.add hd

end Derivative



section Assembly

open GraphFrequency StarProduct

theorem near_diameter (he : ε ≤ 1/10) (hy : y ∈ domain ε) :
    (∀ t ∈ domain ε, |y-t| ≤ 5/2) ∧
    ∀ᶠ u in 𝓝 y, ∀ t ∈ domain ε, |u-t| ≤ 3 := by
  have h (t : ℝ) (ht : t ∈ domain ε) : |y-t| ≤ 5/2 := by
    linarith [abs_sub y t, abs_vertical he hy, abs_vertical he ht]
  refine ⟨h, ?_⟩
  filter_upwards [Metric.ball_mem_nhds y (by norm_num : (0:ℝ) < 1/2)] with u hu
  have hu' : |u-y| < 1/2 := by simpa [Real.dist_eq] using hu
  intro t ht
  have ht' := h t ht
  rw [abs_le] at ht' ⊢
  rw [abs_lt] at hu'
  constructor <;> linarith

theorem zero_derivative_infinite (h₀ : 0 < α) (h₁ : α < 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ domain ε, q t = 0)
    (he : ε ≤ 1/10) (hy : y ∈ domain ε) :
    HasDerivAt (zeroTerm α q (domain ε))
      (-shear α (coeff α) (fun _ => 1) (offset α) q (domain ε) y) y := by
  obtain ⟨hd, hn⟩ := near_diameter he hy
  have hE := domain_compact ε
  have : IsFiniteMeasure (volume.restrict (domain ε)) :=
    isFiniteMeasure_restrict.mpr hE.measure_lt_top.ne
  have h := nl_N0_zero_derivative h₀ h₁ (HeatKernel.coefficient_pos h₀ h₁).le
    (infinite_controlled h₀ h₁) hq hqb hs hE.measurableSet hd
  refine h.congr_of_eventuallyEq ?_
  exact hn.mono fun u hu => (nl_N0_zero_infinite h₀ h₁ hq hqb hs hE.measurableSet hu).symm

theorem zero_derivative_finite (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hC : Controlled α c (fun r => ρ (r/d)) (fun _ => 0))
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hd : 8 ≤ d)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ domain ε, q t = 0)
    (he : ε ≤ 1/10) (hy : y ∈ domain ε) :
    HasDerivAt (fun u => ∫ z, row (finitePrimitive ρ d α c) q u z ∂slab (domain ε))
      (-finiteShear ρ d α c q (domain ε) y) y := by
  obtain ⟨hd', hn⟩ := near_diameter he hy
  have hE := domain_compact ε
  have : IsFiniteMeasure (volume.restrict (domain ε)) :=
    isFiniteMeasure_restrict.mpr hE.measure_lt_top.ne
  rw [← finite_shear_eq hρ hd he hy]
  have h := nl_N0_zero_derivative h₀ h₁ hc hC hq hqb hs hE.measurableSet hd'
  refine h.congr_of_eventuallyEq ?_
  exact hn.mono fun u hu => (finite_zero_eq h₀ h₁ hc hC hρ hd hq hqb hs hu).symm

/-- Evaluation of the differentiated absolutely convergent graph series.
The derivative is along the scaled coordinate, as in the evolution. -/
theorem nonlinear_deriv {F : ℕ → ℝ → Jet (domain ε) 1}
    (hF : KernelSeries.Series μ 0 L α (coeff α) (fun _ => 1) q f F)
    (hL : 0 ≤ L) (x : ℝ) (y : domain ε) :
    HasDerivAt (fun s => nonlinear μ α q L (x+L*s) y f)
      (coord (domain ε) 1 0 (∑' j, synth μ (dX L (F j)) x) y) 0 := by
  let T := (coordCLM (domain ε) 1 0 y).restrictScalars ℝ
  have h := KernelSeries.derivative_series hF.summable le_rfl hL x 0
  simp only [mul_zero, add_zero] at h
  refine (T.hasFDerivAt.comp_hasDerivAt (0:ℝ) h).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun s => (hF.mode_sum le_rfl (x+L*s) y).tsum_eq

/-- Proposition 3.9 with finite cutoff. The same Fourier series serves
every x and y, converges absolutely in the graph norm and has the actual
product-cutoff symbol at every frequency. -/
theorem proposition_finite {p : ℝ → ℝ} (hp : KernelProfile.Signed ε p)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hm : Measurable ρ) (hb : ∀ t, |ρ t| ≤ 1)
    (hcut : ∀ t, 1 ≤ |t| → ρ t = 0) (hd : 8 ≤ d)
    (hμ : StripMeasure μ) (hf : IsGraph μ 1 0 L f) (hL : 0 < L)
    (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32)) (hr : RealGraph μ f) :
    let q := fun t => (p t : ℂ)
    let B := finitePrimitive ρ d α c
    let Z := fun y => ∫ z, row B q y z ∂slab (domain ε)
    ∃ F, KernelSeries.Series μ 0 L α c (fun r => ρ (r/d)) q f F ∧
      IsGraph μ 1 0 L (fun k => ∑' j, F j k) ∧
      ∀ x (y : domain ε),
        let A := fun k => phase (k*x) * finiteSymbol ρ d α c q (domain ε) (L*k) y (profile (f k))
        HasDerivAt Z (-finiteShear ρ d α c q (domain ε) y) y ∧
        Integrable (physical μ B q L x y f) (slab (domain ε)) ∧ Integrable A μ ∧
        (∫ z, physical μ B q L x y f z ∂slab (domain ε)) =
          Z y + (∫ k, A k ∂μ) + coord (domain ε) 1 0 (synth μ (fun k => ∑' j, F j k) x) y := by
  intro q B Z
  have hC := finite_controlled h₀ h₁ hc hm hb hcut hd
  have H := KernelSeries.of_signed hp h₀ h₁ hc hL.le hC.measurable hC.bounded
  obtain ⟨F,hF⟩ := KernelSeries.nl_N0_absolute H hμ le_rfl hf hsmall
  refine ⟨F,hF,hF.graph le_rfl,fun x y => ?_⟩
  obtain ⟨hi,ha,_,h⟩ := nl_N0_finite h₀ h₁ hc hρ hm hb hcut hd H.regular.continuous
    H.profile_bound H.support H.upper hf hL.le hsmall hr y.property x
  exact ⟨zero_derivative_finite h₀ h₁ hc hC hρ hd H.regular.continuous
    H.profile_bound H.support H.upper y.property,
    hi,ha,h.trans (congrArg (_ + ·) (hF.mode_sum le_rfl x y).tsum_eq)⟩

/-- Proposition 3.9 at infinite cutoff. The derivative is supplied for
all real small graphs. The undifferentiated identity and agreement of
the derivative are asserted on the exact low-frequency domain. -/
theorem proposition_infinite {p : ℝ → ℝ} (hp : KernelProfile.Signed ε p)
    (h₀ : 0 < α) (h₁ : α < 1)
    (hμ : StripMeasure μ) (hf : IsGraph μ 1 0 L f) (hL : 0 < L)
    (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32)) (hr : RealGraph μ f) :
    let q := fun t => (p t : ℂ)
    ∃ F, KernelSeries.Series μ 0 L α (coeff α) (fun _ => 1) q f F ∧
      IsGraph μ 1 0 L (fun k => ∑' j, F j k) ∧
      Wiener.Absolute μ (Wiener.joint 0 0 L) (fun j => dX L (F j)) ∧
      ∀ x (y : domain ε),
        let A := fun k => phase (k*x) * full α q (L*k) y (f k)
        HasDerivAt (zeroTerm α q (domain ε))
          (-shear α (coeff α) (fun _ => 1) (offset α) q (domain ε) y) y ∧
        Integrable (physicalDx μ α q L x y f) (slab (domain ε)) ∧
        Integrable (scalarDx α q L x f) μ ∧ Integrable (linearDx α q L x y f) μ ∧
        operatorDx μ α q L x y f = (∫ k, linearDx α q L x y f k ∂μ) +
          coord (domain ε) 1 0 (∑' j, synth μ (dX L (F j)) x) y ∧
        (LowFrequency μ α L f →
          Integrable (physical μ (regularPrimitive α) q L x y f) (slab (domain ε)) ∧
          IntegrableOn (fun k => phase (k*x) * correction α q (L*k) (f k)) ({0}ᶜ : Set ℝ) μ ∧
          IntegrableOn A ({0}ᶜ : Set ℝ) μ ∧
          infinite μ α q L x y f = zeroTerm α q (domain ε) y +
            (∫ k in {0}ᶜ, A k ∂μ) + coord (domain ε) 1 0 (synth μ (fun k => ∑' j, F j k) x) y ∧
          HasDerivAt (fun s => infinite μ α q L (x+L*s) y f) (operatorDx μ α q L x y f) 0) := by
  intro q
  have H := KernelSeries.of_signed hp h₀ h₁ (HeatKernel.coefficient_pos h₀ h₁).le hL.le
    (χ := fun _ => 1) measurable_const (by simp)
  obtain ⟨F,hF⟩ := KernelSeries.nl_N0_absolute H hμ le_rfl hf hsmall
  refine ⟨F,hF,hF.graph le_rfl,KernelSeries.dX_absolute hF.summable hL.le,fun x y => ?_⟩
  obtain ⟨hi,hc,hlin,_,h⟩ := nl_N0_no_low h₀ h₁ H.regular.continuous H.profile_bound H.support
    H.upper hf hL hsmall hr y.property x
  refine ⟨zero_derivative_infinite h₀ h₁ H.regular.continuous H.profile_bound H.support
    H.upper y.property,hi,hc,hlin,h.trans (congrArg (_ + ·) (nonlinear_deriv hF hL.le x y).deriv),
    fun hl => ?_⟩
  obtain ⟨hi',hc',ha,_,h'⟩ := nl_N0_infinite h₀ h₁ H.regular.continuous H.profile_bound H.support
    H.upper hf hL hsmall hr hl y.property x
  exact ⟨hi',hc',ha,h'.trans (congrArg (_ + ·) (hF.mode_sum le_rfl x y).tsum_eq),
    nl_N0_agreement h₀ h₁ H.regular.continuous H.profile_bound H.support
      H.upper hf hL hsmall hr hl y.property x⟩

end Assembly

end Gsqg.KernelAssembly
