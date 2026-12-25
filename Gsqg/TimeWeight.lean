module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The exterior-field estimate in the proof of Lemma 5.8 (st:src, T₆)

The frequency in this file is the *continuous* density variable k with measure dk.
There is no appeal here to the nullity of an atom of the mixed frequency measure.
Use I = [t₀,T] and Y = D₊ ∪ D₋. The two complex functions are the vertical
derivatives of the Fourier coefficients before the change of horizontal variable.
The factor b(t) is ν(t)⁻¹ and a(t) is λ(t). The inputs to the estimate are the
separate majorants ψ₀, ψ₁ of Lemma 5.4 and the bounds in Lemma 5.2.

The suprema are over an arbitrary family, possibly uncountable. Continuity of each
frequency section off zero suffices for measurability. A value assigned at zero
does not enter this estimate.
-/

noncomputable section

open MeasureTheory Set Real

namespace Gsqg.TimeWeight

variable {I Y : Type*}

/-- The analytic and polynomial weights, evaluated at one time. -/
def weight (ρ a k : ℝ) : ℝ := exp (ρ * |k|) * (1 + a * |k|)^2

/-- The horizontal weight used after composition. -/
def horizontal (ρ k : ℝ) : ℝ := exp (ρ * |k|) * (1 + |k|)

/-- Norm of the rescaled Fourier coefficient in (st:resc), including ν⁻¹. -/
def coeff (a b : I → ℝ) (F G : I → Y → ℝ → ℂ) (t : I) (y : Y) (k : ℝ) : ℝ :=
  b t * a t * ‖F t y (a t * k) + G t y (a t * k)‖

/-- The polynomial weight occurs inside the time supremum. -/
def density (w : I → ℝ → ℝ) (a b : I → ℝ) (F G : I → Y → ℝ → ℂ) (k : ℝ) : ℝ :=
  ⨆ p : I × Y, w p.1 k * coeff a b F G p.1 p.2 k

/-- Applying the bound coming from frequency support to the time-dependent weight. -/
theorem weight_le_on_support {ρ c a k : ℝ} (ha : c ≤ a) (hρ : ρ ≤ c / 16)
    (ha0 : 0 ≤ a) (hk : a * |k| ≤ 1) :
    weight ρ a k ≤ 4 * exp (1/16) := by
  have h₁ := mul_le_mul_of_nonneg_right (hρ.trans (div_le_div_of_nonneg_right ha
    (by norm_num : (0:ℝ) ≤ 16))) (abs_nonneg k)
  have h₂ : ρ * |k| ≤ 1/16 := by linarith
  have h₃ : (1 + a * |k|)^2 ≤ (2:ℝ)^2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  unfold weight
  calc
    _ ≤ exp (1/16) * 2^2 :=
      mul_le_mul (exp_le_exp.mpr h₂) h₃ (sq_nonneg _) (exp_pos _).le
    _ = _ := by ring

/-- Lemma 2.11's strictly positive lower bound is enough to retain one horizontal weight.
No upper bound on a and no uniformity in α are needed. -/
theorem horizontal_le_weight {ρ c a k : ℝ} (hc : 0 < c) (ha : c ≤ a) :
    horizontal ρ k ≤ (1 + c⁻¹) * weight ρ a k := by
  have ha0 := hc.trans_le ha
  have h₁ : 1 ≤ c⁻¹ * a := by
    rw [inv_mul_eq_div]
    exact (one_le_div hc).mpr ha
  have h₂ : |k| ≤ c⁻¹ * a * |k| := le_mul_of_one_le_left (abs_nonneg k) h₁
  have h₃ : 1 + a * |k| ≤ (1 + a * |k|)^2 := by
    have h : 0 ≤ a * |k| := by positivity
    nlinarith [sq_nonneg (a * |k|)]
  have h₄ : 1 + |k| ≤ (1 + c⁻¹) * (1 + a * |k|) := by
    linarith [inv_pos.mpr hc, show 0 ≤ a * |k| by positivity]
  unfold horizontal weight
  rw [← mul_assoc (1 + c⁻¹), mul_comm (1 + c⁻¹), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h₄.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))) (exp_pos _).le

/-- The assumptions are stated on the two inputs separately. In particular the first
majorant does not carry an analytic weight and the second needs no support cutoff. -/
structure Bounds (a b : I → ℝ) (F G : I → Y → ℝ → ℂ) (ρ c Ξ B : ℝ)
    (ψ₀ ψ₁ : ℝ → ℝ) : Prop where
  c_pos : 0 < c
  lower : ∀ t, c ≤ a t
  radius : ρ ≤ c / 16
  cutoff : 2 * Ξ ≤ 1
  inv_nonneg : ∀ t, 0 ≤ b t
  inv_bound : ∀ t, b t ≤ B
  support : ∀ t y ξ, 2 * Ξ ≤ |ξ| → F t y ξ = 0
  first : ∀ t y k, k ≠ 0 → a t * ‖F t y (a t * k)‖ ≤ ψ₀ k
  second : ∀ t y k, k ≠ 0 →
    weight ρ (a t) k * (b t * a t * ‖G t y (a t * k)‖) ≤ ψ₁ k
  regular₀ : ∀ t y, ContinuousOn (F t y) {ξ | ξ ≠ 0}
  regular₁ : ∀ t y, ContinuousOn (G t y) {ξ | ξ ≠ 0}
  integrable₀ : Integrable ψ₀
  integrable₁ : Integrable ψ₁

variable {a b : I → ℝ} {F G : I → Y → ℝ → ℂ} {ρ c Ξ B : ℝ} {ψ₀ ψ₁ : ℝ → ℝ}

/-- The support estimate applies to the *same time* as the rescaled coefficient. -/
theorem Bounds.first_weighted (h : Bounds a b F G ρ c Ξ B ψ₀ ψ₁)
    (t : I) (y : Y) {k : ℝ} (hk : k ≠ 0) :
    weight ρ (a t) k * (b t * a t * ‖F t y (a t * k)‖) ≤
      (4 * exp (1/16) * B) * ψ₀ k := by
  have ha := (h.c_pos.trans_le (h.lower t)).le
  have hb := h.inv_nonneg t
  have hB := hb.trans (h.inv_bound t)
  have hψ := h.first t y k hk
  by_cases hs : 2 * Ξ ≤ |a t * k|
  · rw [h.support t y _ hs, norm_zero, mul_zero, mul_zero]
    have hψ₀ := (mul_nonneg ha (norm_nonneg _)).trans hψ
    positivity
  · rw [abs_mul, abs_of_nonneg ha] at hs
    have hw := weight_le_on_support (h.lower t) h.radius ha ((not_le.mp hs).le.trans h.cutoff)
    rw [mul_assoc (b t), ← mul_assoc]
    exact mul_le_mul
      (mul_le_mul hw (h.inv_bound t) hb (by positivity)) hψ
      (by positivity) (by positivity)

/-- Common frequency majorant for the two parts combined. -/
theorem Bounds.pointwise (h : Bounds a b F G ρ c Ξ B ψ₀ ψ₁)
    (t : I) (y : Y) {k : ℝ} (hk : k ≠ 0) :
    weight ρ (a t) k * coeff a b F G t y k ≤ (4 * exp (1/16) * B) * ψ₀ k + ψ₁ k := by
  have ha := (h.c_pos.trans_le (h.lower t)).le
  have hb := h.inv_nonneg t
  have hw : 0 ≤ weight ρ (a t) k := by unfold weight; positivity
  unfold coeff
  calc
    _ ≤ weight ρ (a t) k * (b t * a t * (‖F t y (a t * k)‖ + ‖G t y (a t * k)‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)) hw
    _ ≤ _ := by
      rw [mul_add, mul_add]
      exact add_le_add (h.first_weighted t y hk) (h.second t y k hk)

/-- Integrating a supremum of frequency sections. Continuity is only needed off k = 0.
The bound is uniform in the index at each frequency, prior to integration. -/
theorem integrable_sup_of_majorant {P : Type*} [Nonempty P] (f : P → ℝ → ℝ)
    {M : ℝ → ℝ} (hM : Integrable M)
    (hcont : ∀ p, ContinuousOn (f p) {k | k ≠ 0})
    (hlo : ∀ p k, k ≠ 0 → 0 ≤ f p k)
    (hhi : ∀ p k, k ≠ 0 → f p k ≤ M k) :
    Integrable (fun k => ⨆ p, f p k) ∧
    (∫ k, ⨆ p, f p k) ≤ ∫ k, M k := by
  have hb (k : ℝ) (hk : k ≠ 0) : BddAbove (Set.range fun p => f p k) := by
    refine ⟨M k, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hhi p k hk
  have hm : Measurable (fun k => ⨆ p, f p k) := by
    apply measurable_of_measurable_on_compl_singleton 0
    let g : P → {k : ℝ | k ≠ 0} → ℝ := fun p k => f p k
    exact (lowerSemicontinuous_ciSup (f := g) (fun k => hb k k.property)
      (fun p => (continuousOn_iff_continuous_domRestrict.mp (hcont p)).lowerSemicontinuous)).measurable
  have hn : ∀ᵐ k : ℝ, k ≠ 0 := by
    rw [ae_iff]
    simp
  have h₁ : ∀ᵐ k : ℝ, 0 ≤ ⨆ p, f p k := by
    filter_upwards [hn] with k hk
    obtain ⟨p⟩ := ‹Nonempty P›
    exact le_ciSup_of_le (hb k hk) p (hlo p k hk)
  have h₂ : ∀ᵐ k : ℝ, (⨆ p, f p k) ≤ M k := by
    filter_upwards [hn] with k hk
    exact ciSup_le (fun p => hhi p k hk)
  have hi := hM.mono_nonneg hm.aestronglyMeasurable h₁ h₂
  exact ⟨hi, integral_mono_ae hi hM h₂⟩

/-- Rescaling the frequency preserves regularity on the punctured frequency line. -/
theorem Bounds.coeff_continuous (h : Bounds a b F G ρ c Ξ B ψ₀ ψ₁) (t : I) (y : Y) :
    ContinuousOn (coeff a b F G t y) {k | k ≠ 0} := by
  have hm : Set.MapsTo (fun k => a t * k) {k | k ≠ 0} {ξ | ξ ≠ 0} :=
    fun _ hk => mul_ne_zero (h.c_pos.trans_le (h.lower t)).ne' hk
  exact continuousOn_const.mul
    (((h.regular₀ t y).add (h.regular₁ t y)).comp
      (continuousOn_const.mul continuousOn_id) hm).norm

/-- Pointwise identity with the nested suprema in the T₆ estimate. In
particular the analytic weight may be factored out but a(t) may not. -/
theorem Bounds.density_eq (h : Bounds a b F G ρ c Ξ B ψ₀ ψ₁) {k : ℝ} (hk : k ≠ 0) :
    density (fun t => weight ρ (a t)) a b F G k =
      exp (ρ * |k|) * ⨆ t, (1 + a t * |k|)^2 * ⨆ y, coeff a b F G t y k := by
  have hb : BddAbove (Set.range fun p : I × Y =>
      weight ρ (a p.1) k * coeff a b F G p.1 p.2 k) := by
    refine ⟨4 * exp (1/16) * B * ψ₀ k + ψ₁ k, ?_⟩
    rintro _ ⟨⟨t, y⟩, rfl⟩
    exact h.pointwise t y hk
  unfold density
  rw [ciSup_prod hb, Real.mul_iSup_of_nonneg (exp_pos _).le]
  apply iSup_congr
  intro t
  rw [Real.mul_iSup_of_nonneg (sq_nonneg _), Real.mul_iSup_of_nonneg (exp_pos _).le]
  apply iSup_congr
  intro y
  exact mul_assoc _ _ _

section Integral

variable [Nonempty I] [Nonempty Y]

/-- A common integrable upper bound works for any smaller sectionwise weight, at
a loss of at most the fixed factor C. -/
theorem Bounds.integral_of_le (h : Bounds a b F G ρ c Ξ B ψ₀ ψ₁)
    {C : ℝ} (hC : 0 ≤ C) (w : I → ℝ → ℝ)
    (hw : ∀ t, Continuous (w t)) (hw₀ : ∀ t k, 0 ≤ w t k)
    (hw₁ : ∀ t k, w t k ≤ C * weight ρ (a t) k) :
    Integrable (density w a b F G) ∧
    (∫ k, density w a b F G k) ≤ C * (4 * exp (1/16) * B * (∫ k, ψ₀ k) + ∫ k, ψ₁ k) := by
  let M : ℝ → ℝ := fun k => C * (4 * exp (1/16) * B * ψ₀ k + ψ₁ k)
  have hM : Integrable M :=
    ((h.integrable₀.const_mul (4 * exp (1/16) * B)).add h.integrable₁).const_mul C
  have hc (t : I) (y : Y) (k : ℝ) : 0 ≤ coeff a b F G t y k :=
    mul_nonneg (mul_nonneg (h.inv_nonneg t) (h.c_pos.trans_le (h.lower t)).le) (norm_nonneg _)
  have hi := integrable_sup_of_majorant
    (fun (p : I × Y) k => w p.1 k * coeff a b F G p.1 p.2 k) hM
    (fun p => (hw p.1).continuousOn.mul (h.coeff_continuous p.1 p.2))
    (fun p k _ => mul_nonneg (hw₀ p.1 k) (hc p.1 p.2 k))
    (fun p k hk => by
      refine (mul_le_mul_of_nonneg_right (hw₁ p.1 k) (hc p.1 p.2 k)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.pointwise p.1 p.2 hk) hC)
  refine ⟨hi.1, hi.2.trans_eq ?_⟩
  unfold M
  rw [integral_const_mul, integral_add (h.integrable₀.const_mul _) h.integrable₁,
    integral_const_mul]

/-- Lemma 5.8, T₆. The matched-time density is in L¹(dk) with the two masses
of Lemma 5.4 and an explicit constant. -/
theorem Bounds.integral_weight (h : Bounds a b F G ρ c Ξ B ψ₀ ψ₁) :
    Integrable (density (fun t => weight ρ (a t)) a b F G) ∧
    (∫ k, density (fun t => weight ρ (a t)) a b F G k) ≤
      4 * exp (1/16) * B * (∫ k, ψ₀ k) + ∫ k, ψ₁ k := by
  simpa only [one_mul] using h.integral_of_le (C := 1) (by norm_num)
    (fun t => weight ρ (a t)) (by intro t; unfold weight; fun_prop)
    (by intro t k; unfold weight; positivity) (by intros; simp)

/-- The T₆ estimate takes both suprema before integration in frequency. -/
theorem Bounds.integral_nested (h : Bounds a b F G ρ c Ξ B ψ₀ ψ₁) :
    Integrable (fun k => exp (ρ * |k|) *
      ⨆ t, (1 + a t * |k|)^2 * ⨆ y, coeff a b F G t y k) ∧
    (∫ k, exp (ρ * |k|) * ⨆ t, (1 + a t * |k|)^2 * ⨆ y, coeff a b F G t y k) ≤
      4 * exp (1/16) * B * (∫ k, ψ₀ k) + ∫ k, ψ₁ k := by
  have hn : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  have he : density (fun t => weight ρ (a t)) a b F G =ᵐ[volume]
      (fun k => exp (ρ * |k|) * ⨆ t, (1 + a t * |k|)^2 * ⨆ y, coeff a b F G t y k) :=
    hn.mono fun _ hk => h.density_eq hk
  obtain ⟨hi, hm⟩ := h.integral_weight
  exact ⟨hi.congr he, (integral_congr_ae he).symm.trans_le hm⟩

/-- At the shrinking analytic radius in §5.6, the same fixed majorant
controls the horizontal weight. No regularity of r as a function of time is needed. -/
theorem Bounds.integral_at_radius (h : Bounds a b F G ρ c Ξ B ψ₀ ψ₁)
    (r : I → ℝ) (hr : ∀ t, r t ≤ ρ) :
    Integrable (density (fun t => horizontal (r t)) a b F G) ∧
    (∫ k, density (fun t => horizontal (r t)) a b F G k) ≤
      (1 + c⁻¹) * (4 * exp (1/16) * B * (∫ k, ψ₀ k) + ∫ k, ψ₁ k) := by
  refine h.integral_of_le (add_nonneg zero_le_one (_root_.inv_nonneg.mpr h.c_pos.le))
    (fun t => horizontal (r t)) (by intro t; unfold horizontal; fun_prop)
    (by intro t k; unfold horizontal; positivity) ?_
  intro t k
  refine le_trans ?_ (horizontal_le_weight h.c_pos (h.lower t))
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hr t) (abs_nonneg k))) (by positivity)

/-- Lemma 5.8, T₆. The horizontal weight can now be used in the convolution
bounds without any new time-dependent factor. -/
theorem Bounds.integral_horizontal (h : Bounds a b F G ρ c Ξ B ψ₀ ψ₁) :
    Integrable (density (fun _ => horizontal ρ) a b F G) ∧
    (∫ k, density (fun _ => horizontal ρ) a b F G k) ≤
      (1 + c⁻¹) * (4 * exp (1/16) * B * (∫ k, ψ₀ k) + ∫ k, ψ₁ k) := by
  exact h.integral_at_radius (fun _ => ρ) (fun _ => le_rfl)

end Integral

/-! ## Explicit majorants using just the coefficient estimates of Lemma 5.4

For T₆ only the late interval is needed. The upper bound A on λ is then a
fixed power of Q. This allows a compactly supported constant bound for the
first density on this interval, at the cost of another power of Q. -/

/-- In (st:lam), once λ(t) ≤ λ(t₀), one has ν(t)⁻¹ ≤ ν(t₀)⁻¹. -/
theorem inv_nu_le {H α a A c : ℝ} (hH : 0 < H) (hα : 0 < α) (hc : 0 < c)
    (ha : 0 < a) (hA : a ≤ A) :
    (H * (c / a) ^ (α / 2))⁻¹ ≤ (H * (c / A) ^ (α / 2))⁻¹ := by
  have hA' := ha.trans_le hA
  rw [← one_div, ← one_div (H * (c / A) ^ (α / 2))]
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hc.le ha hA) (by positivity)) hH.le

/-- A power of the rescaled frequency is absorbed without taking another
supremum over time. -/
theorem polynomial_exp_le {x y z : ℝ} (hx : 0 ≤ x) (hy : y ≤ x / 16) (hz : z ≤ x) :
    exp y * (1 + x)^2 * exp (-x / 8) ≤ 4096 * exp (-(z / 32)) := by
  have hp : 1 + x ≤ 64 * exp (x / 64) := by linarith [Real.add_one_le_exp (x / 64)]
  calc
    _ ≤ exp y * (64 * exp (x / 64))^2 * exp (-x / 8) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2) (by positivity))
        (by positivity)
    _ = 4096 * exp (y + (x / 64 + x / 64) + -x / 8) := by
      simp only [Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

/-- The late-interval majorant of the compact frequency component. -/
def firstModel (c Ξ A U : ℝ) : ℝ → ℝ :=
  (Set.Icc (-(2 * Ξ / c)) (2 * Ξ / c)).indicator fun _ => A * U

/-- Nonzero-frequency majorant for the exterior component. -/
def tail (α c k : ℝ) : ℝ :=
  |k| ^ (α - 1) * exp (-(c / 32 * |k|))

/-- Constants in front of the tail are uniform in time. -/
def secondModel (α c A B V k : ℝ) : ℝ :=
  (4096 * (B * A) * V * c ^ (α - 1)) * tail α c k

theorem firstModel_integrable (c Ξ A U : ℝ) : Integrable (firstModel c Ξ A U) := by
  exact (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc

theorem firstModel_mass {c Ξ : ℝ} (hc : 0 < c) (hΞ : 0 ≤ Ξ) (A U : ℝ) :
    (∫ k, firstModel c Ξ A U k) = (4 * Ξ / c) * (A * U) := by
  unfold firstModel
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le
    (neg_le_self (by positivity)), smul_eq_mul]
  ring

/-- The exact two-sided frequency mass. Positivity of α controls the origin. -/
theorem tail_mass {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    (∫ k, tail α c k) = 2 * ((1 / (c / 32)) ^ α * Real.Gamma α) := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hα
    (by positivity : 0 < c / 32)]
  exact integral_comp_abs (f := fun x => x ^ (α - 1) * exp (-(c / 32 * x)))

theorem tail_integrable {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Integrable (tail α c) := by
  have hpos : 0 < ∫ k, tail α c k := by
    rw [tail_mass hα hc]
    positivity
  by_contra hn
  exact hpos.ne' (integral_undef hn)

/-- Raw coefficient estimates of 5.4, with no integrability or weighted
supremum assumptions. The index I now ranges only over the late interval. -/
structure FourierBounds (a b : I → ℝ) (F G : I → Y → ℝ → ℂ)
    (α ρ c Ξ A B U V : ℝ) : Prop where
  alpha_pos : 0 < α
  alpha_lt : α < 1
  c_pos : 0 < c
  lower : ∀ t, c ≤ a t
  upper : ∀ t, a t ≤ A
  radius : ρ ≤ c / 16
  cutoff_nonneg : 0 ≤ Ξ
  cutoff : 2 * Ξ ≤ 1
  inv_nonneg : ∀ t, 0 ≤ b t
  inv_bound : ∀ t, b t ≤ B
  support : ∀ t y ξ, 2 * Ξ ≤ |ξ| → F t y ξ = 0
  first : ∀ t y ξ, ‖F t y ξ‖ ≤ U
  second : ∀ t y ξ, ξ ≠ 0 → ‖G t y ξ‖ ≤ V * |ξ| ^ (α - 1) * exp (-|ξ| / 8)
  nonneg : 0 ≤ V
  regular₀ : ∀ t y, ContinuousOn (F t y) {ξ | ξ ≠ 0}
  regular₁ : ∀ t y, ContinuousOn (G t y) {ξ | ξ ≠ 0}

variable {α A U V : ℝ}

theorem FourierBounds.first_le (h : FourierBounds a b F G α ρ c Ξ A B U V)
    (t : I) (y : Y) (k : ℝ) :
    a t * ‖F t y (a t * k)‖ ≤ firstModel c Ξ A U k := by
  have hc := h.c_pos
  have ha := hc.trans_le (h.lower t)
  have hA := ha.trans_le (h.upper t)
  unfold firstModel
  by_cases hx : |k| ≤ 2 * Ξ / c
  · rw [Set.indicator_of_mem (show k ∈ Set.Icc _ _ from abs_le.mp hx)]
    exact mul_le_mul (h.upper t) (h.first t y _) (norm_nonneg _) hA.le
  · have hn : k ∉ Set.Icc (-(2 * Ξ / c)) (2 * Ξ / c) := fun hk => hx (abs_le.mpr hk)
    have hs : 2 * Ξ ≤ |a t * k| := by
      rw [abs_mul, abs_of_pos ha, mul_comm (a t)]
      exact ((div_lt_iff₀ hc).mp (not_le.mp hx)).le.trans
        (mul_le_mul_of_nonneg_left (h.lower t) (abs_nonneg k))
    rw [Set.indicator_of_notMem hn, h.support t y _ hs, norm_zero, mul_zero]

theorem FourierBounds.second_le (h : FourierBounds a b F G α ρ c Ξ A B U V)
    (t : I) (y : Y) {k : ℝ} (hk : k ≠ 0) :
    weight ρ (a t) k * (b t * a t * ‖G t y (a t * k)‖) ≤ secondModel α c A B V k := by
  have hc := h.c_pos
  have ha := hc.trans_le (h.lower t)
  have hb := h.inv_nonneg t
  have hB := hb.trans (h.inv_bound t)
  have hA := (ha.trans_le (h.upper t)).le
  have hV := h.nonneg
  have hk' : 0 < |k| := abs_pos.mpr hk
  have hG := h.second t y _ (mul_ne_zero ha.ne' hk)
  rw [abs_mul, abs_of_pos ha] at hG
  have hz := mul_le_mul_of_nonneg_right (h.lower t) hk'.le
  have hp := Real.rpow_le_rpow_of_nonpos (mul_pos hc hk') hz (sub_nonpos.mpr h.alpha_lt.le)
  rw [Real.mul_rpow hc.le hk'.le] at hp
  have hy : ρ * |k| ≤ a t * |k| / 16 := by
    have hy₀ := mul_le_mul_of_nonneg_right h.radius hk'.le
    linarith
  have he := polynomial_exp_le (mul_pos ha hk').le hy hz
  have hw : 0 ≤ weight ρ (a t) k := by unfold weight; positivity
  calc
    _ ≤ weight ρ (a t) k * (b t * a t *
        (V * (a t * |k|) ^ (α - 1) * exp (-(a t * |k|) / 8))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG (by positivity)) hw
    _ = b t * a t * V * (a t * |k|) ^ (α - 1) *
        (exp (ρ * |k|) * (1 + a t * |k|)^2 * exp (-(a t * |k|) / 8)) := by
      unfold weight
      ring
    _ ≤ B * A * V * (c ^ (α - 1) * |k| ^ (α - 1)) *
        (4096 * exp (-(c * |k| / 32))) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul (h.inv_bound t) (h.upper t) ha.le hB) hV) hp (by positivity)
        (by positivity)) he (by positivity) (by positivity)
    _ = _ := by
      unfold secondModel tail
      rw [show c / 32 * |k| = c * |k| / 32 by ring]
      ring

/-- Supply every majorant hypothesis of the time-supremum argument from the
unweighted coefficient estimates and the frequency cutoff. -/
theorem FourierBounds.bounds (h : FourierBounds a b F G α ρ c Ξ A B U V) :
    Bounds a b F G ρ c Ξ B (firstModel c Ξ A U) (secondModel α c A B V) where
  c_pos := h.c_pos
  lower := h.lower
  radius := h.radius
  cutoff := h.cutoff
  inv_nonneg := h.inv_nonneg
  inv_bound := h.inv_bound
  support := h.support
  first := fun t y k _ => h.first_le t y k
  second := fun t y _ hk => h.second_le t y hk
  regular₀ := h.regular₀
  regular₁ := h.regular₁
  integrable₀ := firstModel_integrable _ _ _ _
  integrable₁ := (tail_integrable h.alpha_pos h.c_pos).const_mul _

/-- The complete weighted mass bound with the two explicit integrable models. -/
theorem FourierBounds.integral_weight [Nonempty I] [Nonempty Y]
    (h : FourierBounds a b F G α ρ c Ξ A B U V) :
    Integrable (density (fun t => weight ρ (a t)) a b F G) ∧
    (∫ k, density (fun t => weight ρ (a t)) a b F G k) ≤
      4 * exp (1/16) * B * (4 * Ξ / c * (A * U)) +
      (4096 * (B * A) * V * c ^ (α - 1)) * (2 * ((1 / (c / 32)) ^ α * Real.Gamma α)) := by
  obtain ⟨hi, hle⟩ := h.bounds.integral_weight
  unfold secondModel at hle
  rw [firstModel_mass h.c_pos h.cutoff_nonneg, integral_const_mul, tail_mass h.alpha_pos h.c_pos]
    at hle
  exact ⟨hi, hle⟩

end Gsqg.TimeWeight
