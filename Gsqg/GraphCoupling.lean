module

public import Gsqg.GraphDerivative
public import Gsqg.WienerConvergence
public import Gsqg.ModeCount
public import Gsqg.KernelProfile

@[expose] public section

/-!
# Coupling with a background, §3, Proposition 3.10

The direction occupies the first free slot. Any background factor
may be chosen for the second free slot, for instance the one carrying
the vertical derivative or a difference of two backgrounds. The remaining
factors cost one horizontal and one vertical weight each.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Gsqg.GraphCoupling
open GraphFrequency GraphSlots StarProduct AnalyticGraph VerticalJet Wiener

variable {μ : Measure ℝ} {q : ℕ} {σ g z : ℝ → ℝ≥0∞}

theorem conv (hm : StripMeasure μ) : (μ ∗ μ) ≪ μ := by
  rcases hm with rfl|⟨N,hN,rfl⟩
  · exact mixed_conv_ac
  · exact first_conv_ac N hN

theorem zero (hm : StripMeasure μ) : μ {0} ≠ 0 := by
  rcases hm with rfl|⟨N,hN,rfl⟩ <;> simp

variable [SigmaFinite μ]

theorem star_constant (hm : StripMeasure μ) (hg : Measurable g) (q : ℕ) :
    μ.withDensity (Push.star μ (fun _ : Fin q => g)) =
      μ.withDensity (starPow μ g q) := by
  induction q with
  | zero =>
    rw [hm.frequency.star_empty,starPow]
    refine (Measure.withDensity_rnDeriv_eq _ _ ?_).symm
    intro s hs
    have h : (0 : ℝ) ∉ s := fun h => zero hm (measure_mono_null (singleton_subset_iff.mpr h) hs)
    simp [h]
  | succ q ih =>
    rw [hm.frequency.star_cons (fun _ => hg),starPow,star_spec (conv hm),ih,Measure.conv_comm]

omit [SigmaFinite μ] in
theorem measurable_push {n : ℕ} (f : Fin n → ℝ → ℝ≥0∞) : Measurable (Push.star μ f) :=
  Measure.measurable_rnDeriv _ _

/-- Symmetry of the nonnegative convolution holds without any
regularity of the factors and includes all integer atoms. -/
theorem star_permute {n : ℕ} (hm : StripMeasure μ) (f : Fin n → ℝ → ℝ≥0∞)
    (e : Equiv.Perm (Fin n)) :
    Push.star μ f =ᵐ[μ] Push.star μ (f ∘ e) := by
  apply (withDensity_eq_iff_of_sigmaFinite (measurable_push _).aemeasurable
    (measurable_push _).aemeasurable).mp
  ext s hs
  rw [withDensity_apply _ hs,withDensity_apply _ hs,hm.frequency.setLIntegral_star _ hs,
    hm.frequency.setLIntegral_star _ hs]
  let S := fun k : Fin n → ℝ => ∑ i, k i
  have h := measurePreserving_arrowCongr' (fun _ : Fin n => μ) (fun _ : Fin n => μ)
    e.symm (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id μ)
  have he := h.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _)
    (fun k => ∏ i, f (e i) (k i)) (S ⁻¹' s)
  change (∫⁻ k in (fun k => k ∘ e) ⁻¹' (S ⁻¹' s), ∏ i, f (e i) (k (e i))
    ∂Measure.pi (fun _ : Fin n => μ)) = _ at he
  have hS : (fun k => k ∘ e) ⁻¹' (S ⁻¹' s) = S ⁻¹' s := by
    ext k
    simp only [mem_preimage,S,Function.comp_apply,Equiv.sum_comp]
  rw [hS] at he
  simp_rw [show ∀ k : Fin n → ℝ, (∏ i, f (e i) (k (e i))) = ∏ i, f i (k i) from
    fun k => Equiv.prod_comp e (fun i => f i (k i))] at he
  exact he

/-- A distinguished direction and a distinguished background, followed
by q weighted copies of a common envelope. -/
def pair (q : ℕ) (z σ g : ℝ → ℝ≥0∞) (i : Fin (q+2)) :=
  if i = 0 then z else if i = 1 then σ else g

theorem star_pair (hm : StripMeasure μ) (hz : Measurable z)
    (hσ : Measurable σ) (hg : Measurable g) (q : ℕ) :
    Push.star μ (pair q z σ g) =ᵐ[μ] sandwich μ σ (starPow μ g q) z := by
  have hp (i : Fin (q+2)) : Measurable (pair q z σ g i) := by
    unfold pair
    split_ifs <;> assumption
  apply (withDensity_eq_iff_of_sigmaFinite (measurable_push _).aemeasurable
    (measurable_sandwich _ _ _ _).aemeasurable).mp
  rw [hm.frequency.star_cons hp,hm.frequency.star_cons (fun i => hp i.succ),
    sandwich_spec (conv hm)]
  have h₀ : pair q z σ g 0 = z := by simp [pair]
  have h₁ : pair q z σ g (0 : Fin (q+1)).succ = σ := by
    rw [show (0 : Fin (q+1)).succ = (1 : Fin (q+2)) from rfl]
    simp [pair]
  have ht : (fun i : Fin q => pair q z σ g i.succ.succ) = fun _ => g := by
    funext i
    have hne : i.succ.succ ≠ (1 : Fin (q+2)) := by
      change i.succ.succ ≠ (0 : Fin (q+1)).succ
      exact fun he => i.succ_ne_zero (Fin.succ_injective _ he)
    exact (ite_eq_right i.succ.succ_ne_zero).trans (ite_eq_right hne)
  rw [h₀,h₁,ht,star_constant hm hg, Measure.conv_comm (μ.withDensity z)]

theorem sandwich_bound (hm : StripMeasure μ) (hz : Measurable z)
    (hσ : Measurable σ) (hg : Measurable g) {i : Fin (q+2)} (hi : i ≠ 0)
    {f : Fin (q+2) → ℝ → ℝ≥0∞} (h₀ : ∀ t, f 0 t ≤ z t) (h₁ : ∀ t, f i t ≤ σ t)
    (h : ∀ j, j ≠ 0 → j ≠ i → ∀ t, f j t ≤ g t) :
    Push.star μ f ≤ᵐ[μ] sandwich μ σ (starPow μ g q) z := by
  let e := Equiv.swap (1 : Fin (q+2)) i
  have h0 : e 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp) (Ne.symm hi)
  have h1 : e 1 = i := Equiv.swap_apply_left _ _
  have hb : ∀ j t, (f ∘ e) j t ≤ pair q z σ g j t := by
    intro j t
    simp only [Function.comp_apply,pair]
    split_ifs with h' h''
    · simpa only [h',h0] using h₀ t
    · simpa only [h'',h1] using h₁ t
    · exact h (e j) (fun he => h' (e.injective (he.trans h0.symm)))
        (fun he => h'' (e.injective (he.trans h1.symm))) t
  filter_upwards [star_permute hm f e,ModeCount.star_mono hm.frequency hb,
    star_pair hm hz hσ hg q] with k hk hle hk'
  rwa [hk,← hk']


open KernelFrequency KernelFubini ModeContinuity
open Gsqg.Multilinear (weight majorant strip)

variable {E : Set ℝ} [CompactSpace E] {m : Fin (q+2) → ℕ}
  {A : ∀ i, ℝ → Jet E (m i)} {d : Fin (q+2) → ℕ}
  {s : Finset (Fin (q+2))} {i : Fin (q+2)} {L α c Q : ℝ} {χ : ℝ → ℝ}
  {w : ℝ → ℂ} {G : ℝ → C(E,ℂ)}

omit [SigmaFinite μ] in
theorem weight_free {j : Fin (q+2)} (h : j ∉ s) (t : ℝ) :
    weight s L (size A d s) j t = ‖amplitude A d j t‖ := by
  simp [weight,size,KernelFubini.slope,h]

/-- The slot carrying the direction is 0 and i is one background factor.
Untagged slots are allowed to have different profiles, as needed when
telescoping a change of background. -/
structure PairBounds (A : ∀ i, ℝ → Jet E (m i)) (d : Fin (q+2) → ℕ)
    (s : Finset (Fin (q+2))) (i : Fin (q+2)) (L : ℝ) (σ g : ℝ → ℝ≥0∞) : Prop where
  distinct : i ≠ 0
  zero_free : 0 ∉ s
  other_free : i ∉ s
  free : ∀ t, ENNReal.ofReal ‖amplitude A d i t‖ ≤ σ t
  paid : ∀ j, j ≠ 0 → j ≠ i → ∀ t, ENNReal.ofReal (weight s L (size A d s) j t) ≤ g t
  sigma : Measurable σ
  rest : Measurable g

/-- All n=q+2 terms use the fixed base 8, with a prefactor independent
of q and of the horizontal scale. -/
theorem pair_sup (hm : StripMeasure μ) (h : Estimates A d μ s L α c Q χ w G)
    (hb : PairBounds A d s i L σ g) (hz : Measurable z)
    (h₀ : ∀ t, ENNReal.ofReal ‖amplitude A d 0 t‖ ≤ z t) :
    ∀ᵐ k ∂μ, ‖G k‖ₑ ≤ ENNReal.ofReal (c * Q * ∫ r, majorant α r ∂strip) *
      8^(q+2) * sandwich μ σ (starPow μ g q) z k := by
  have hstar := sandwich_bound hm hz hb.sigma hb.rest hb.distinct
    (f := fun j t => ENNReal.ofReal (weight s L (size A d s) j t))
    (fun t => by rw [weight_free hb.zero_free]; exact h₀ t)
    (fun t => by rw [weight_free hb.other_free]; exact hb.free t) hb.paid
  filter_upwards [hstar,h.sup] with k hk hu
  rw [← ofReal_norm]
  refine hu.trans ?_
  apply mul_le_mul' _ hk
  rw [mul_right_comm _ ((8:ℝ)^(q+2)), ENNReal.ofReal_mul' (by positivity),
    ENNReal.ofReal_pow (by positivity)]
  simp

theorem pair_energy (hm : StripMeasure μ) (h : Estimates A d μ s L α c Q χ w G)
    (hb : PairBounds A d s i L σ g) {φ : ℝ → ℝ} {P B : ℝ} (hw : ProfileWeight φ w E P B)
    (hz : Measurable z) (h₀ : ∀ t, ENNReal.ofReal (weighted φ (amplitude A d 0 t)) ≤ z t) :
    ∀ᵐ k ∂μ, ENNReal.ofReal (weighted φ (G k)) ≤
      ENNReal.ofReal (c * B * P * ∫ r, majorant α r ∂strip) *
      8^(q+2) * sandwich μ σ (starPow μ g q) z k := by
  have hstar := sandwich_bound hm hz hb.sigma hb.rest hb.distinct
    (f := fun j t => ENNReal.ofReal (energyWeight A d s L φ 0 j t))
    (fun t => by simpa only [energyWeight, ↓reduceIte] using h₀ t)
    (fun t => by
      simp only [energyWeight, hb.distinct, ↓reduceIte, weight_free hb.other_free]
      exact hb.free t)
    (fun j hj hji t => by
      simp only [energyWeight,hj,↓reduceIte]
      exact hb.paid j hj hji t)
  filter_upwards [hstar,h.energy hw hb.zero_free] with k hk hu
  refine hu.trans ?_
  apply mul_le_mul' _ hk
  rw [show c * 8^(q+2) * B * P * (∫ r, majorant α r ∂strip) =
    c * B * P * (∫ r, majorant α r ∂strip) * 8^(q+2) by ring,
    ENNReal.ofReal_mul' (by positivity),ENNReal.ofReal_pow (by positivity)]
  simp

/-- All nonfree slots in the background estimate cost the ordinary
ℓ₁ density. -/
def remaining (i : Fin (q+2)) := (Finset.univ.erase (0 : Fin (q+2))).erase i

theorem remaining_iff {j : Fin (q+2)} : j ∈ remaining i ↔ j ≠ i ∧ j ≠ 0 := by
  simp [remaining]

theorem of_slots (hi : i ≠ 0) (hσ : Measurable σ) (hg : Measurable g)
    (h₁ : ∀ t, ‖component E (m i) (d i) (A i t)‖ₑ ≤ σ t)
    (h : ∀ j, j ≠ 0 → j ≠ i → ∀ t,
      ENNReal.ofReal ((1+L*|t|) * (‖component E (m j) (d j) (A j t)‖ +
        ‖component E (m j) (d j+1) (A j t)‖)) ≤ g t) :
    PairBounds A d (remaining i) i L σ g := by
  refine ⟨hi,fun h => (remaining_iff.mp h).2 rfl,fun h => (remaining_iff.mp h).1 rfl,
    fun t => ?_,fun j hj hji t => ?_, hσ,hg⟩
  · simpa only [amplitude,ofReal_norm] using! h₁ t
  · have hr := remaining_iff.mpr ⟨hji,hj⟩
    simpa only [weight,size,KernelFubini.slope,hr,↓reduceIte,amplitude] using! h j hj hji t

theorem ell_one (u : Jet E 1) :
    ‖component E 1 0 u‖ + ‖component E 1 1 u‖ = ‖u‖ := by
  rw [norm_eq_sum,Fin.sum_univ_two,component_eq E 1 (by omega : 0 ≤ 1),component_eq E 1 le_rfl]
  rfl

theorem pair_ell (hm : StripMeasure μ) (hi : i ≠ 0) (hσ : Measurable σ)
    (hz : Measurable z) (hg : Measurable g) {B : Fin (q+2) → ℝ → Jet E 1}
    (h₀ : ∀ t, ENNReal.ofReal ((1+L*|t|)*‖B 0 t‖) ≤ z t)
    (h₁ : ∀ t, ENNReal.ofReal ((1+L*|t|)*‖B i t‖) ≤ σ t)
    (h : ∀ j, j ≠ 0 → j ≠ i → ∀ t, ENNReal.ofReal ((1+L*|t|)*‖B j t‖) ≤ g t) :
    ModeCount.product μ B L (fun _ => 1) ≤ᵐ[μ] sandwich μ σ (starPow μ g q) z := by
  have he (j t) : ModeCount.ell B L j 1 t = (1+L*|t|)*‖B j t‖ := by
    simp only [ModeCount.ell,ModeCount.value,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      ell_one]
  unfold ModeCount.product
  simp_rw [he]
  exact sandwich_bound hm hz hσ hg hi h₀ h₁ h

end Gsqg.GraphCoupling
