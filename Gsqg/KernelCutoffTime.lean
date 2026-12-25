module

public import Gsqg.KernelLinearCutoff
public import Gsqg.VariableBounds

@[expose] public section

/-!
# Time-uniform cutoff comparison in Proposition 3.16(d)

At a single time the power series gives an estimate by a positive
frequency convolution series. The same series, formed with the
supremum of the complete weighted input, dominates the errors for
all times. The physical error refers to the derivative of the actual
finite kernel and the regularized full operator.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff

namespace Gsqg.KernelCutoffTime

open VerticalJet AnalyticGraph KernelInfinity GraphIncrement
open GraphFrequency (StripMeasure)
open KernelSeries (density Series measurable_density)
open KernelCutoff (term nonlinear profileBound tail)
open KernelLinearCutoff
open TruncatedDrift (Window)
open StarProduct (synth)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {μ : Measure ℝ} {α ε d L : ℝ} {p ρ : ℝ → ℝ}
  {f : ℝ → Jet (domain ε) 1} {H : ℝ → C(domain ε,ℂ)}
  {F G : ℕ → ℝ → Jet (domain ε) 1} {B : ℝ → ℝ≥0∞}

/-- Positive profile for all homogeneous degrees at least two. -/
def major (μ : Measure ℝ) (K : ℝ≥0∞) (B : ℝ → ℝ≥0∞) (k : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, K * 8^(j+2) * Push.star μ (fun _ : Fin (j+2) => B) k

theorem measurable_major (μ : Measure ℝ) (K : ℝ≥0∞) (B : ℝ → ℝ≥0∞) :
    Measurable (major μ K B) :=
  Measurable.tsum (f := fun j k => K * 8^(j+2) * Push.star μ (fun _ : Fin (j+2) => B) k)
    fun _ => measurable_const.mul (Measure.measurable_rnDeriv _ _)

theorem linear_bound {C : ℝ} (hC : 0 < C) (hd : 8 ≤ d) (hL : 0 ≤ L)
    (ht : ∀ d κ : ℝ, 8 ≤ d → ∀ (m : ℕ) (u : Jet (domain ε) m), ∀ y ∈ domain ε,
      ‖dx ρ α d κ p u y‖ ≤ C * (min (|κ| ^ α) (d ^ (-α)) + |κ| * d ^ (-1-α)) *
        ‖coord (domain ε) m 0 u‖)
    (hH : ∀ k (y : domain ε), H k y = dx ρ α d (L*k) p (f k) y) (k : ℝ) :
    ‖H k‖ₑ ≤ ENNReal.ofReal (C * d ^ (-α)) * density L f k := by
  have hd' : 0 < d := by linarith
  have h : ‖H k‖ ≤ C * d ^ (-α) * (‖f k‖ * (1 + L * |k|)) := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y => ?_
    rw [hH]
    refine (ht d (L*k) hd 1 (f k) y y.2).trans ?_
    rw [abs_mul,abs_of_nonneg hL]
    calc
      _ ≤ C * (d ^ (-α) + L * |k| * d ^ (-α)) * ‖f k‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (min_le_right _ _)
          (mul_le_mul_of_nonneg_left (rate_le hd α) (by positivity))) hC.le)
          (norm_coord_le _ _ _ _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hh := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (norm_nonneg _),
    ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
    ofReal_norm,ofReal_norm] at hh
  exact hh

theorem series_bound (hL : 0 ≤ L)
    (hF : Wiener.Absolute μ (Wiener.joint 1 0 L) F)
    (hG : Wiener.Absolute μ (Wiener.joint 1 0 L) G) :
    ∀ᵐ k ∂μ, ‖dX L (nonlinear F G) k‖ₑ ≤ ∑' j, density L (term F G j) k := by
  let T := component (domain ε) 1 0
  filter_upwards [hF.ae_summable (one_le_joint _ le_rfl _),
    hG.ae_summable (one_le_joint _ le_rfl _)] with k hf hg
  have he : nonlinear F G k = ∑' j, term F G j k := by
    change T _ = _
    rw [← hf.of_norm.tsum_sub hg.of_norm,T.map_tsum (hf.of_norm.sub hg.of_norm)]
    exact tsum_congr fun j => T.map_sub _ _
  simp only [density, ENNReal.tsum_mul_right]
  rw [← ofReal_norm, norm_dX hL,ENNReal.ofReal_mul (by positivity),ofReal_norm,he,mul_comm]
  exact mul_le_mul' eNorm_tsum_le_tsum_eNorm (le_add_left le_rfl)

variable [SigmaFinite μ]

theorem major_mass (hm : StripMeasure μ) (hB : Measurable B)
    (hs : (∫⁻ k, B k ∂μ) ≤ ENNReal.ofReal (1/32)) (K : ℝ≥0∞) :
    (∫⁻ k, major μ K B k ∂μ) ≤ K * 128 * (∫⁻ k, B k ∂μ)^2 := by
  unfold major
  rw [lintegral_tsum (f := fun j k => K * 8^(j+2) * Push.star μ (fun _ : Fin (j+2) => B) k)
    (fun _ => (measurable_const.mul
    (Measure.measurable_rnDeriv _ _)).aemeasurable)]
  refine (tsum_le_tsum fun j => ?_).trans (KernelCutoff.geometric hs K)
  have hstar : Measurable (Push.star μ (fun _ : Fin (j+2) => B)) := Measure.measurable_rnDeriv _ _
  rw [lintegral_const_mul _ hstar,
    VariableBounds.star_mass hm.frequency (fun _ => hB)]
  simp

theorem star_mono (hm : StripMeasure μ) {A : ℝ → ℝ≥0∞} (hA : Measurable A)
    (h : A ≤ᵐ[μ] B) (n : ℕ) :
    Push.star μ (fun _ : Fin n => A) ≤ᵐ[μ] Push.star μ (fun _ : Fin n => B) := by
  have hs := hm.frequency.weighted_star (f := fun _ : Fin n => A)
    (g := fun _ => B) (w := fun _ => 1) (fun _ => hA) measurable_const
  suffices ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), (∏ i, A (x i)) * 1 ≤ ∏ i, B (x i) by
    simpa only [Pi.mul_def,mul_one] using hs this
  filter_upwards [Measure.ae_le_pi (μ := fun _ : Fin n => μ)
    (f := fun _ => A) (f' := fun _ => B) (fun _ => h)] with x hx
  rw [mul_one]
  exact Finset.prod_le_prod fun i _ => hx i

theorem nonlinear_bound (hm : StripMeasure μ) (hp : KernelProfile.Signed ε p)
    (hρ : Window ρ) (h₀ : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d) (hL : 0 ≤ L)
    (hf : IsGraph μ 1 0 L f) (hb : density L f ≤ᵐ[μ] B)
    (hF : Series μ 0 L α (coeff α) (fun r => ρ (r/d)) (weight p) f F)
    (hG : Series μ 0 L α (coeff α) (fun _ => 1) (weight p) f G) :
    ∀ᵐ k ∂μ, ‖dX L (nonlinear F G) k‖ₑ ≤
      major μ (ENNReal.ofReal (coeff α * profileBound p * tail α d)) B k := by
  let g := hf.measurable.mk f
  have he : f =ᵐ[μ] g := hf.measurable.ae_eq_mk
  have hg : StronglyMeasurable g := hf.measurable.stronglyMeasurable_mk
  have hbg : density L g ≤ᵐ[μ] B := by
    filter_upwards [he,hb] with k hk hk'
    simpa only [density,hk] using hk'
  have ha := KernelCutoff.diagonal_term hm hp h₀ h₁ (HeatKernel.coefficient_pos h₀ h₁).le
    hL hd hρ.measurable hρ.range hρ.plateau hg he (GraphInputs.graph_congr hf he) hF hG
  have hs := star_mono hm (measurable_density hg L) hbg
  filter_upwards [series_bound hL hF.summable hG.summable, ae_all_iff.mpr ha,
    ae_all_iff.mpr hs] with k hk h₁' h₂'
  exact hk.trans (tsum_le_tsum fun j => (h₁' j).trans (mul_le_mul_right (h₂' (j+2)) _))


def bound (μ : Measure ℝ) (C α d : ℝ) (p : ℝ → ℝ) (B : ℝ → ℝ≥0∞) (k : ℝ) :=
  ENNReal.ofReal (C*d^(-α)) * B k +
    major μ (ENNReal.ofReal (coeff α * profileBound p * tail α d)) B k

theorem bound_mass (hm : StripMeasure μ) (hp : KernelProfile.Signed ε p)
    (h₀ : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d) {C : ℝ} (hC : 0 < C)
    (hB : Measurable B) (hs : (∫⁻ k, B k ∂μ) ≤ ENNReal.ofReal (1/32)) :
    (∫⁻ k, bound μ C α d p B k ∂μ) ≤
      ENNReal.ofReal ((C + extra α p)*d^(-α)) * (∫⁻ k, B k ∂μ) := by
  unfold bound
  rw [lintegral_add_right _ (measurable_major ..),lintegral_const_mul _ hB]
  exact (add_le_add le_rfl (major_mass hm hB hs _)).trans (assemble_rate hp h₀ h₁ hd hC hs)

omit [SigmaFinite μ] in
theorem mass_le (hb : density L f ≤ᵐ[μ] B) :
    mass μ 1 0 L f ≤ ∫⁻ k, B k ∂μ := by
  rw [KernelSeries.mass_eq]
  simpa only [Wiener.analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,mul_one]
    using lintegral_mono_ae hb

/-- Coefficients of the physical derivative, with a prescribed input envelope. -/
theorem single (hp : KernelProfile.Signed ε p) (hρ : Window ρ) (hs : ContDiff ℝ ∞ ρ)
    (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) (hm : StripMeasure μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 8 ≤ d → ∀ L : ℝ, 0 < L →
      ∀ (f : ℝ → Jet (domain ε) 1), IsGraph μ 1 0 L f →
      RealGraph μ f → ∀ B : ℝ → ℝ≥0∞, (∫⁻ k, B k ∂μ) ≤ ENNReal.ofReal (1/32) →
      density L f ≤ᵐ[μ] B → ∃ H : ℝ → C(domain ε,ℂ), RepresentsError μ ρ α d L p f H ∧
        ∀ᵐ k ∂μ, ‖H k‖ₑ ≤ bound μ C α d p B k := by
  obtain ⟨C,hC,h⟩ := nl_N5all_sup hp hρ hs hen h₀ h₁
  obtain ⟨_,_,hlin⟩ := linear_graph (μ := μ) hp hρ hs hen h₀ h₁
  have hc : 0 ≤ coeff α := (HeatKernel.coefficient_pos h₀ h₁).le
  refine ⟨C,hC,fun d hd L hL f hf hr B hs' hb => ?_⟩
  have hsmall := (mass_le hb).trans hs'
  obtain ⟨F,hF,_,hfin⟩ := KernelAssembly.proposition_finite hp h₀ h₁ hc
    hρ.plateau hρ.measurable hρ.bound hρ.support hd hm hf hL hsmall hr
  obtain ⟨G',hG,_,_,hinf⟩ := KernelAssembly.proposition_infinite hp h₀ h₁ hm hf hL hsmall hr
  have hi (y : domain ε) : Integrable (finitePart ρ α d L p f y) μ := by
    unfold finitePart weight
    simpa [Multilinear.phase] using (hfin 0 y).2.2.1
  have hj (y : domain ε) := (hinf 0 y).2.2.2.1
  obtain ⟨H,hH,hg,_⟩ := hlin d hd L hL f hf hi hj
  have ha := (KernelCutoff.nl_N5_d_nonlinear hm hp h₀ h₁ hc hL.le hd hρ.measurable
    hρ.range hρ.plateau hf hsmall hF hG).2
  have hz : AEStronglyMeasurable (KernelCutoff.nonlinear F G') μ :=
    (component (domain ε) 1 0).continuous.comp_aestronglyMeasurable
      ((hF.graph le_rfl).measurable.sub (hG.graph le_rfl).measurable)
  have hn : IsGraph μ 0 0 L (dX L (KernelCutoff.nonlinear F G')) := by
    refine ⟨measurable_dX hz _,ha.trans_lt ?_⟩
    have htop := hf.finite
    finiteness
  refine ⟨fun k => H k + dX L (nonlinear F G') k, ⟨⟨hg.measurable.add hn.measurable,
    (mass_add_bound hg.measurable L).trans_lt (ENNReal.add_lt_top.mpr
      ⟨hg.finite,hn.finite⟩)⟩,fun x y => ?_⟩,?_⟩
  · exact ⟨(hfin x y).2.1, integral_assembly hH (hg.integrable le_rfl) x y hL.le
      hF.summable hG.summable (hn.integrable le_rfl) (hi y) (hj y)
      (fun t => (hfin t y).2.2.2) (hinf x y).2.2.2.2.1⟩
  filter_upwards [hb, nonlinear_bound hm hp hρ h₀ h₁ hd hL.le hf hb hF hG] with k hk hn'
  exact (eNorm_add_le ..).trans (add_le_add ((linear_bound hC hd hL.le h hH k).trans
    (mul_le_mul_right hk _)) hn')

omit [SigmaFinite μ] in
theorem congr {G : ℝ → C(domain ε,ℂ)} (hH : RepresentsError μ ρ α d L p f H)
    (he : H =ᵐ[μ] G) : RepresentsError μ ρ α d L p f G := by
  refine ⟨GraphInputs.graph_congr hH.1 he,fun x y => ?_⟩
  rw [← GraphInputs.synth_congr he]
  exact hH.2 x y

omit [SigmaFinite μ] in
theorem unique (hm : StripMeasure μ) {G : ℝ → C(domain ε,ℂ)}
    (hH : RepresentsError μ ρ α d L p f H) (hG : RepresentsError μ ρ α d L p f G) :
    H =ᵐ[μ] G := by
  apply hm.injective (hH.1.integrable le_rfl) (hG.1.integrable le_rfl)
  funext x
  ext y
  exact add_left_cancel ((hH.2 x y).2.unique (hG.2 x y).2)

section Envelope

variable {T : Type*} {a : T → ℝ} {u : T → ℝ → Jet (domain ε) 1}

def envelope (a : T → ℝ) (u : T → ℝ → Jet (domain ε) 1) (k : ℝ) :=
  ⨆ t, density (a t) (u t) k

def uniformMass (μ : Measure ℝ) (a : T → ℝ) (u : T → ℝ → Jet (domain ε) 1) :=
  ∫⁻ k, envelope a u k ∂μ

def errorMass (μ : Measure ℝ) (H : T → ℝ → C(domain ε,ℂ)) :=
  ∫⁻ k, ⨆ t, ‖H t k‖ₑ ∂μ

omit [SigmaFinite μ] in
theorem input_graph (hm : ∀ t, AEStronglyMeasurable (u t) μ)
    (hs : uniformMass μ a u ≤ ENNReal.ofReal (1/32)) (t : T) :
    IsGraph μ 1 0 (a t) (u t) := by
  refine ⟨hm t,(mass_le (B := envelope a u) ?_).trans_lt (hs.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ae_of_all _ fun k => le_iSup (fun s => density (a s) (u s) k) t

variable [TopologicalSpace T] [SecondCountableTopology T]

omit [SigmaFinite μ] in
theorem sample {q : T → ℝ → ℝ≥0∞} (hq : ∀ᵐ k ∂μ, Continuous fun t => q t k)
    (hm : ∀ t, AEMeasurable (q t) μ) :
    AEMeasurable (fun k => ⨆ t, q t k) μ ∧
    ∀ B : ℝ → ℝ≥0∞, (∀ t, q t ≤ᵐ[μ] B) → ∀ᵐ k ∂μ, (⨆ t, q t k) ≤ B k := by
  rcases isEmpty_or_nonempty T with he|he
  · simp only [iSup_of_empty]
    exact ⟨aemeasurable_const,fun B _ => ae_of_all _ fun _ => bot_le⟩
  let r := TopologicalSpace.denseSeq T
  have hs : ∀ᵐ k ∂μ, (⨆ j, q (r j) k) = ⨆ t, q t k := by
    filter_upwards [hq] with k hk
    apply le_antisymm (iSup_le fun _ => le_iSup (fun t => q t k) _)
    refine iSup_le fun t => ?_
    have hc : IsClosed {x | q x k ≤ ⨆ j, q (r j) k} := isClosed_le hk continuous_const
    exact closure_minimal (range_subset_iff.mpr fun j => le_iSup (fun i => q (r i) k) j)
      hc (TopologicalSpace.denseRange_denseSeq T t)
  refine ⟨(AEMeasurable.iSup (f := fun j => q (r j)) (fun j => hm (r j))).congr hs,?_⟩
  intro B hb
  filter_upwards [hs,ae_all_iff.mpr (fun j => hb (r j))] with k he' h
  exact he'.symm.le.trans (iSup_le h)

omit [SigmaFinite μ] in
theorem envelope_meas (ha : Continuous a) (hf : ∀ t, AEStronglyMeasurable (u t) μ)
    (hc : ∀ᵐ k ∂μ, Continuous fun t => u t k) :
    AEMeasurable (envelope a u) μ := by
  refine (sample (q := fun t => density (a t) (u t)) ?_ ?_).1
  · filter_upwards [hc] with k hk
    have hw : Continuous fun t => 1 + Wiener.horizontal (a t) k :=
      continuous_const.add (ENNReal.continuous_ofReal.comp (ha.mul continuous_const))
    exact hk.eNorm.ennreal_mul hw
      (fun _ => Or.inr (by unfold Wiener.horizontal; finiteness))
      (fun _ => Or.inr (by finiteness))
  exact fun t => (hf t).eNorm.mul (measurable_const.add
    (Wiener.measurable_horizontal _)).aemeasurable

/-- The common majorant is measurable even for a noncompact time
interval. It bounds every coefficient family representing this error
almost everywhere at each time. -/
theorem common (hp : KernelProfile.Signed ε p) (hρ : Window ρ) (hs : ContDiff ℝ ∞ ρ)
    (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) (hm : StripMeasure μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 8 ≤ d → ∀ a : T → ℝ, (∀ t, 0 < a t) → Continuous a →
      ∀ u : T → ℝ → Jet (domain ε) 1, (∀ t, AEStronglyMeasurable (u t) μ) →
      (∀ᵐ k ∂μ, Continuous fun t => u t k) → (∀ t, RealGraph μ (u t)) →
      uniformMass μ a u ≤ ENNReal.ofReal (1/32) →
      ∃ M : ℝ → ℝ≥0∞, Measurable M ∧
      (∫⁻ k, M k ∂μ) ≤ ENNReal.ofReal (C * d^(-α)) * uniformMass μ a u ∧
      ∀ t, (∃ H, RepresentsError μ ρ α d (a t) p (u t) H) ∧
        ∀ H, RepresentsError μ ρ α d (a t) p (u t) H → ∀ᵐ k ∂μ, ‖H k‖ₑ ≤ M k := by
  obtain ⟨C,hC,h⟩ := single hp hρ hs hen h₀ h₁ hm
  refine ⟨C+extra α p,add_pos_of_pos_of_nonneg hC (extra_nonneg hp h₀ h₁),?_⟩
  intro d hd a ha hc u hu huc hr hM
  have hm' := envelope_meas hc hu huc
  let B := hm'.mk (envelope a u)
  have hB : Measurable B := hm'.measurable_mk
  have he : envelope a u =ᵐ[μ] B := hm'.ae_eq_mk
  have hi : uniformMass μ a u = ∫⁻ k, B k ∂μ := lintegral_congr_ae he
  have hb := hi.ge.trans hM
  refine ⟨bound μ C α d p B,
    (measurable_const.mul hB).add (measurable_major ..),?_,?_⟩
  · rw [hi]
    exact bound_mass hm hp h₀ h₁ hd hC hB hb
  intro t
  have he' : density (a t) (u t) ≤ᵐ[μ] B := by
    filter_upwards [he] with k hk
    exact (le_iSup (fun s => density (a s) (u s) k) t).trans hk.le
  obtain ⟨H,hH,hb'⟩ := h d hd _ (ha t) _ (input_graph hu hM t) (hr t) _ hb he'
  refine ⟨⟨H,hH⟩,fun G hG => ?_⟩
  filter_upwards [unique hm hG hH,hb'] with k hk hk' using by rw [hk]; exact hk'

/-- Proposition 3.16(d) with the full time supremum inside the integral.
The estimates hold for one choice of Fourier representatives and for
every version continuous in time outside a single frequency null set. -/
theorem nl_N5_d_time (hp : KernelProfile.Signed ε p) (hρ : Window ρ) (hs : ContDiff ℝ ∞ ρ)
    (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) (hm : StripMeasure μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 8 ≤ d → ∀ a : T → ℝ, (∀ t, 0 < a t) → Continuous a →
      ∀ u : T → ℝ → Jet (domain ε) 1, (∀ t, AEStronglyMeasurable (u t) μ) →
      (∀ᵐ k ∂μ, Continuous fun t => u t k) → (∀ t, RealGraph μ (u t)) →
      uniformMass μ a u ≤ ENNReal.ofReal (1/32) →
      (∃ H : T → ℝ → C(domain ε,ℂ),
        (∀ t, RepresentsError μ ρ α d (a t) p (u t) (H t)) ∧
        errorMass μ H ≤ ENNReal.ofReal (C * d^(-α)) * uniformMass μ a u) ∧
      ∀ H : T → ℝ → C(domain ε,ℂ),
        (∀ t, RepresentsError μ ρ α d (a t) p (u t) (H t)) →
        (∀ᵐ k ∂μ, Continuous fun t => H t k) →
        AEMeasurable (fun k => ⨆ t, ‖H t k‖ₑ) μ ∧
        errorMass μ H ≤ ENNReal.ofReal (C * d^(-α)) * uniformMass μ a u := by
  obtain ⟨C,hC,h⟩ := common (T := T) hp hρ hs hen h₀ h₁ hm
  refine ⟨C,hC,?_⟩
  intro d hd a ha hc u hu huc hr hM
  obtain ⟨M,_,hI,hM'⟩ := h d hd a ha hc u hu huc hr hM
  constructor
  · choose H hH using fun t => (hM' t).1
    let G (t : T) (k : ℝ) := if ‖H t k‖ₑ ≤ M k then H t k else 0
    refine ⟨G,fun t => congr (hH t) ?_,(lintegral_mono ?_).trans hI⟩
    · filter_upwards [(hM' t).2 (H t) (hH t)] with k hk using (ite_eq_left hk).symm
    intro k
    refine iSup_le fun t => ?_
    unfold G
    split
    · assumption
    simp
  intro H hH hc'
  obtain ⟨hq,hh⟩ := sample (q := fun t k => ‖H t k‖ₑ)
    (hc'.mono fun _ hk => hk.eNorm) (fun t => (hH t).1.measurable.eNorm)
  exact ⟨hq,(lintegral_mono_ae (hh M (fun t => (hM' t).2 (H t) (hH t)))).trans hI⟩

/-- The convergence also takes place with the time supremum in the
frequency integral, for the same varying dilation throughout. -/
theorem nl_N5_d_time_limit (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (hs : ContDiff ℝ ∞ ρ) (hen : ∀ x, ρ (-x) = ρ x)
    (h₀ : 0 < α) (h₁ : α < 1) (hm : StripMeasure μ)
    (ha : ∀ t, 0 < a t) (hc : Continuous a) (hu : ∀ t, AEStronglyMeasurable (u t) μ)
    (huc : ∀ᵐ k ∂μ, Continuous fun t => u t k) (hr : ∀ t, RealGraph μ (u t))
    (hM : uniformMass μ a u ≤ ENNReal.ofReal (1/32)) :
    ∃ H : ℝ → T → ℝ → C(domain ε,ℂ),
      (∀ d : ℝ, 8 ≤ d → ∀ t, RepresentsError μ ρ α d (a t) p (u t) (H d t)) ∧
      Tendsto (fun d => errorMass μ (H d)) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := nl_N5_d_time (T := T) hp hρ hs hen h₀ h₁ hm
  choose! H hH using fun d hd => (h d hd a ha hc u hu huc hr hM).1
  refine ⟨H,fun d hd => (hH d hd).1,?_⟩
  have ht := ENNReal.Tendsto.mul_const
    (ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop h₀).const_mul C))
    (.inr (hM.trans_lt ENNReal.ofReal_lt_top).ne)
  rw [mul_zero, ENNReal.ofReal_zero, zero_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => zero_le) ((eventually_ge_atTop 8).mono fun d hd => (hH d hd).2)

end Envelope
end Gsqg.KernelCutoffTime
