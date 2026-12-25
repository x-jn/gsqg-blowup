module

public import Gsqg.GraphScaleSum

@[expose] public section

/-! Uniform estimates following Lemma 3.20.  The radius is evaluated at
the same time as the coefficient, inside the frequency supremum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace Gsqg.GraphTimeScale
open Wiener (analytic joint horizontal)
open VerticalJet (Jet)
open AnalyticGraph (mass IsGraph)
open GraphTameHigh (weight cut)

variable {T X : Type*} [NormedAddCommGroup X] {m n : ℕ} {E : Set ℝ} [CompactSpace E]
  {μ : Measure ℝ} {L : ℝ} {r η : T → ℝ} {v : T → ℝ → X} {B : ℝ≥0∞}

/-- Full pointwise time supremum in the mixed Fourier norm. -/
def high (i : ℕ) (r : T → ℝ) (L : ℝ) (v : T → ℝ → X) (k : ℝ) : ℝ≥0∞ :=
  ⨆ t, ‖v t k‖ₑ * joint i (r t) L k

def timeMass (μ : Measure ℝ) (i : ℕ) (r : T → ℝ) (L : ℝ) (v : T → ℝ → X) :=
  ∫⁻ k, high i r L v k ∂μ

def low (r : T → ℝ) (L : ℝ) (f : T → ℝ → Jet E (m+1)) (k : ℝ) :=
  ⨆ t, weight L 1 (f t) k * analytic (r t) k

def small (μ : Measure ℝ) (r : T → ℝ) (L : ℝ) (f : T → ℝ → Jet E (m+1)) :=
  ∫⁻ k, low r L f k ∂μ

theorem at_time (μ : Measure ℝ) (i : ℕ) (r : T → ℝ) (L : ℝ) (v : T → ℝ → X) (t : T) :
    mass μ i (r t) L (v t) ≤ timeMass μ i r L v :=
  lintegral_mono fun k => le_iSup (fun s => ‖v s k‖ₑ * joint i (r s) L k) t

variable {f : T → ℝ → Jet E (m+1)}

theorem cut_at_time (hf : ∀ t, StronglyMeasurable (f t)) (t : T) :
    cut μ (r t) L 1 (f t) ≤ small μ r L f := by
  rw [cut,Wiener.bracket,Wiener.mass,lintegral_withDensity_eq_lintegral_mul _
    (GraphTameHigh.weight_measurable (hf t) ..) (Wiener.measurable_analytic _)]
  exact lintegral_mono fun k => le_iSup (fun s => weight L 1 (f s) k * analytic (r s) k) t

theorem small_le (hL : 0 ≤ L) (μ : Measure ℝ) (r : T → ℝ) (f : T → ℝ → Jet E (m+1)) :
    small μ r L f ≤ timeMass μ 2 r L f := by
  apply lintegral_mono
  intro k
  apply iSup_mono
  intro t
  have h := GraphTameHigh.weight_mono hL (by omega : 1 ≤ m+1) (f t) k
  rw [GraphTameHigh.weight_top hL] at h
  refine (mul_le_mul_left h _).trans ?_
  unfold KernelSeries.density joint
  rw [mul_right_comm, mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right (le_self_pow₀ (le_add_right le_rfl) (by decide)) _) _

/-- Division is performed on the real scalar weight. In particular the
normalized coefficient is defined to be zero when η vanishes. -/
def normalized (μ : Measure ℝ) (r η : T → ℝ) (v : T → ℝ → X) :=
  ∫⁻ k, ⨆ t, ENNReal.ofReal ((η t)⁻¹) * (‖v t k‖ₑ * analytic (r t) k) ∂μ

theorem divide {a : ℝ} {x y : ℝ≥0∞} (ha : 0 ≤ a) (h : x ≤ ENNReal.ofReal a * y) :
    ENNReal.ofReal a⁻¹ * x ≤ y := by
  rcases ha.eq_or_lt with e|e
  · simp [← e]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ e.ne',
    ENNReal.ofReal_one,one_mul]

/-- Both formulations in the paragraph following Lemma 3.20. -/
structure Bounds (μ : Measure ℝ) (r η : T → ℝ) (v : T → ℝ → X) (B : ℝ≥0∞) : Prop where
  quotient : normalized μ r η v ≤ B
  raw : ∀ L, timeMass μ 0 r L v ≤ (⨆ t, ENNReal.ofReal (η t)) * B

theorem bounds (hη : ∀ t, 0 ≤ η t) {M : ℝ → ℝ≥0∞} (hm : Measurable M)
    (hM : (∫⁻ k, M k ∂μ) ≤ B)
    (h : ∀ᵐ k ∂μ, ∀ t, ‖v t k‖ₑ * analytic (r t) k ≤ ENNReal.ofReal (η t) * M k) :
    Bounds μ r η v B := by
  constructor
  · refine le_trans (lintegral_mono_ae ?_) hM
    filter_upwards [h] with k hk
    exact iSup_le fun t => divide (hη t) (hk t)
  · intro L
    refine le_trans ?_ (mul_le_mul_right hM _)
    rw [← lintegral_const_mul _ hm]
    apply lintegral_mono_ae
    filter_upwards [h] with k hk
    simp only [high,joint,pow_zero,mul_one]
    exact iSup_le fun t => (hk t).trans (mul_le_mul_left (le_iSup (fun s =>
      ENNReal.ofReal (η s)) t) _)

section Parameter
variable [TopologicalSpace T] [SecondCountableTopology T]

/-- A continuous coefficient path allows arbitrary temporal weights. -/
theorem measurable_high (hv : ∀ t, StronglyMeasurable (v t))
    (hc : ∀ k, Continuous (fun t => v t k)) (i : ℕ) (r : T → ℝ) (L : ℝ) :
    Measurable (high i r L v) := by
  let F : ℝ → C(T,ℝ) := fun k => ⟨fun t => ‖v t k‖,(hc k).norm⟩
  have h := Push.measurable_weighted_sup (fun _ : T => 1) r (F := F)
    (fun t => (hv t).norm.measurable)
  have g : Measurable (fun k => (⨆ t, ENNReal.ofReal (F k t) * Push.radiusWeight 1 (r t) k) * (1+horizontal L k)^i) := h.mul ((measurable_const.add (Wiener.measurable_horizontal L)).pow_const i)
  convert g using 1
  symm
  funext k
  change (⨆ t, ENNReal.ofReal ‖v t k‖ * ENNReal.ofReal (1 * Real.exp (r t * |k|))) *
    (1+horizontal L k)^i = _
  simp only [high,joint,analytic,one_mul,ofReal_norm,ENNReal.iSup_mul,mul_assoc]

theorem measurable_low (hf : ∀ t, StronglyMeasurable (f t))
    (hc : ∀ k, Continuous (fun t => f t k)) (r : T → ℝ) (L : ℝ) :
    Measurable (low r L f) := by
  let F (k : ℝ) : C(T,ℝ) := ⟨fun t => (1+L*|k|) *
      ∑ j ∈ Finset.range (1+1), ‖VerticalJet.component E (m+1) j (f t k)‖, by
    have := hc k
    fun_prop⟩
  have hF (t : T) : Measurable (fun k => F k t) := by
    simp only [F,ContinuousMap.coe_mk]
    have := (hf t).measurable
    fun_prop
  have h := Push.measurable_weighted_sup (fun _ : T => 1) r hF
  unfold low weight
  simpa only [weight,F,ContinuousMap.coe_mk,Push.radiusWeight,one_mul,analytic] using h

end Parameter
end Gsqg.GraphTimeScale
