module

public import Gsqg.GraphTimeScale

@[expose] public section

/-! A common product majorant for all times in §3, Lemma 3.20(c).
This is used twice, for the sums themselves and for their difference. -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped ENNReal
namespace Gsqg.GraphTimeScale

open Wiener (analytic joint horizontal)
open VerticalJet (Jet)
open GraphScaleSeries (slot invoice charge budget coefficient sensitivity)
open GraphFrequency (StripMeasure)
open Multilinear (frequencies)
open ModeCount (Index slots through multiplicity)

variable {T : Type*} {m n : ℕ} {E : Set ℝ} [CompactSpace E]
  {μ : Measure ℝ} {L : ℝ} {r : T → ℝ} {f : T → ℝ → Jet E (m+1)}

/-- Submultiplicativity is applied before taking any time supremum. -/
theorem radius_prod {a : ℝ} (ha : 0 ≤ a) (k : Fin n → ℝ) (s : Finset (Fin n)) :
    analytic a (∑ i ∈ s, k i) ≤ ∏ i ∈ s, analytic a (k i) := by
  induction s using Finset.induction_on with
  | empty => simp [analytic]
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (Wiener.analytic_add ha _ _).trans (mul_le_mul_right ih _)

def factor (r : T → ℝ) (L : ℝ) (f : T → ℝ → Jet E (m+1)) (S : Finset (Fin n)) (i : Fin n) :=
  if i ∈ S then high 2 r L f else low r L f

def terms (r : T → ℝ) (L : ℝ) (f : T → ℝ → Jet E (m+1)) (a : Index (Fin n)) (k : Fin n → ℝ) :=
  ∑ i, ∑ j, ∏ t, factor r L f (insert j (insert i (slots a))) t (k t)

def common (r : T → ℝ) (L : ℝ) (f : T → ℝ → Jet E (m+1)) (n : ℕ) (k : Fin n → ℝ) :=
  ∑ a ∈ through (Fin n) m, (multiplicity a : ℝ≥0∞) * terms r L f a k

theorem factor_le (S : Finset (Fin n)) (i : Fin n) (t : T) (k : ℝ) :
    slot (f t) L S i k * analytic (r t) k ≤ factor r L f S i k := by
  unfold slot factor
  split
  · refine le_trans (le_of_eq ?_) (le_iSup (fun s => ‖f s k‖ₑ * joint 2 (r s) L k) t)
    unfold joint
    ac_rfl
  · exact le_iSup (fun s => GraphTameHigh.weight L 1 (f s) k * analytic (r s) k) t

theorem charge_le (hr : ∀ t, 0 ≤ r t) (L : ℝ) (f : T → ℝ → Jet E (m+1))
    (n : ℕ) (t : T) (k : Fin n → ℝ) :
    charge (f t) (r t) L n k ≤ common r L f n k := by
  unfold charge common invoice terms
  apply sum_le_sum
  intro a _
  apply mul_le_mul_right
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  refine (mul_le_mul_right (radius_prod (hr t) k univ) _).trans ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun u _ => factor_le _ u t _

section
variable [TopologicalSpace T] [SecondCountableTopology T]

structure Input (μ : Measure ℝ) (r : T → ℝ) (L : ℝ) (f : T → ℝ → Jet E (m+1)) : Prop where
  radius : ∀ t, 0 ≤ r t
  meas : ∀ t, StronglyMeasurable (f t)
  path : ∀ k, Continuous (fun t => f t k)
  tiny : small μ r L f ≤ 1/64
  finite : timeMass μ 2 r L f < ⊤

theorem factor_meas (hf : ∀ t, StronglyMeasurable (f t)) (hc : ∀ k, Continuous (fun t => f t k))
    (r : T → ℝ) (L : ℝ) (S : Finset (Fin n)) (i : Fin n) :
    Measurable (factor r L f S i) := by
  unfold factor
  split
  · exact measurable_high hf hc ..
  · exact measurable_low hf hc ..

theorem terms_meas (hf : ∀ t, StronglyMeasurable (f t)) (hc : ∀ k, Continuous (fun t => f t k))
    (r : T → ℝ) (L : ℝ) (a : Index (Fin n)) : Measurable (terms r L f a) := by
  have hu := factor_meas (n := n) hf hc r L
  unfold terms
  fun_prop

theorem common_meas (hf : ∀ t, StronglyMeasurable (f t)) (hc : ∀ k, Continuous (fun t => f t k))
    (r : T → ℝ) (L : ℝ) (n : ℕ) : Measurable (common r L f n) := by
  have hu := terms_meas (n := n) hf hc r L
  unfold common
  fun_prop

variable [SigmaFinite μ]

theorem factor_integral (hm : StripMeasure μ) (hL : 0 ≤ L) (h : Input μ r L f)
    (hn : 2 ≤ n) {S : Finset (Fin n)} (hc : S.card ≤ m+2) :
    (∫⁻ k, ∏ i, factor r L f S i (k i) ∂frequencies (Fin n) μ) ≤
      budget m n (timeMass μ 2 r L f) := by
  have hp := GraphScaleSeries.product_estimate hm.frequency (le_refl 0)
    (factor_meas h.meas h.path r L S)
  simp only [Wiener.bracket,Wiener.mass,analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,
    mul_one,lintegral_one,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hp
  refine hp.trans (le_trans (le_of_eq ?_)
    (GraphScaleSeries.count (small_le hL μ r f) h.tiny hn hc))
  refine prod_congr rfl fun i _ => ?_
  unfold factor
  split <;> rfl

theorem terms_integral (hm : StripMeasure μ) (hL : 0 ≤ L) (h : Input μ r L f)
    (hn : 2 ≤ n) {a : Index (Fin n)} (ha : (∑ j, a j) ≤ m) :
    (∫⁻ k, terms r L f a k ∂frequencies (Fin n) μ) ≤
      (n:ℝ≥0∞)^2 * budget m n (timeMass μ 2 r L f) := by
  have hu := factor_meas (n := n) h.meas h.path r L
  unfold terms
  rw [lintegral_finsetSum _ (by intros; fun_prop)]
  refine le_trans (b := ∑ _i : Fin n, ∑ _j : Fin n, budget m n (timeMass μ 2 r L f)) ?_
    (le_of_eq (by simp [pow_two,mul_assoc]))
  apply sum_le_sum
  intro i _
  rw [lintegral_finsetSum _ (by intros; fun_prop)]
  refine sum_le_sum fun j _ => factor_integral hm hL h hn ?_
  have := (ModeCount.slots_card a).trans ha
  have := Finset.card_insert_le i (slots a)
  have := Finset.card_insert_le j (insert i (slots a))
  omega

theorem common_integral (hm : StripMeasure μ) (hL : 0 ≤ L) (h : Input μ r L f) (hn : 2 ≤ n) :
    (∫⁻ k, common r L f n k ∂frequencies (Fin n) μ) ≤
      (((m:ℝ≥0∞)+1) * ((n:ℝ≥0∞)+1)^m) * ((n:ℝ≥0∞)^2 *
        budget m n (timeMass μ 2 r L f)) := by
  refine le_trans ?_ (mul_le_mul_left (GraphScaleSeries.multiplicity_sum m n) _)
  unfold common
  rw [lintegral_finsetSum _ (fun a _ => measurable_const.fun_mul
      (terms_meas h.meas h.path r L a)),sum_mul]
  apply sum_le_sum
  intro a ha
  rw [lintegral_const_mul _ (terms_meas h.meas h.path ..)]
  exact mul_le_mul_right (terms_integral hm hL h hn (ModeCount.mem_through.mp ha)) _

end

/-- A density on the single output frequency, computed once for all
time slices. No quotient by a small error enters this construction. -/
def pushed (μ : Measure ℝ) (g : (Fin n → ℝ) → ℝ≥0∞) : ℝ → ℝ≥0∞ :=
  (((frequencies (Fin n) μ).withDensity g).map (fun k => ∑ i, k i)).rnDeriv μ

theorem pushed_meas (μ : Measure ℝ) (g : (Fin n → ℝ) → ℝ≥0∞) :
    Measurable (pushed μ g) := Measure.measurable_rnDeriv _ _

variable [SigmaFinite μ]

theorem pushed_set (hm : Push.FrequencyMeasure μ) (g : (Fin n → ℝ) → ℝ≥0∞)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ k in s, pushed μ g k ∂μ) =
      ∫⁻ k in (fun k => ∑ i, k i) ⁻¹' s, g k ∂frequencies (Fin n) μ := by
  let S := fun k : Fin n → ℝ => ∑ i, k i
  have hS : Measurable S := by unfold S; fun_prop
  have hac : ((frequencies (Fin n) μ).withDensity g).map S ≪ μ :=
    ((withDensity_absolutelyContinuous _ g).map hS).trans (hm.map_sum_ac n)
  exact (Measure.setLIntegral_rnDeriv hac s).trans
    ((Measure.map_apply hS hs).trans (withDensity_apply g (hS hs)))

theorem pushed_mass (hm : Push.FrequencyMeasure μ) (g : (Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ k, pushed μ g k ∂μ) = ∫⁻ k, g k ∂frequencies (Fin n) μ := by
  simpa using pushed_set hm g MeasurableSet.univ

theorem pointwise {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M : (Fin n → ℝ) → X} {G : ℝ → X}
    (hm : Push.FrequencyMeasure μ) (h : KernelFrequency.Output μ M G)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {C : ℝ≥0∞} {g : (Fin n → ℝ) → ℝ≥0∞}
    (hg : Measurable g)
    (hc : ∀ k, ‖M k‖ₑ * w (∑ i, k i) ≤ C * g k) :
    ∀ᵐ k ∂μ, ‖G k‖ₑ * w k ≤ C * pushed μ g k := by
  let S (k : Fin n → ℝ) := ∑ i, k i
  have hs : Measurable S := by unfold S; fun_prop
  have hμ : μ.withDensity (fun k => ‖G k‖ₑ) ≤
      ((frequencies (Fin n) μ).withDensity (fun k => ‖M k‖ₑ)).map S := by
    refine Measure.le_iff.mpr fun s hms => ?_
    rw [withDensity_apply _ hms,Measure.map_apply hs hms,withDensity_apply _ (hs hms),
      ← ofReal_integral_norm_eq_lintegral_eNorm h.result.integrableOn,
      ← ofReal_integral_norm_eq_lintegral_eNorm h.source.integrableOn]
    exact ENNReal.ofReal_le_ofReal (h.bound (normSeminorm ℝ X) continuous_norm s hms)
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
    (h.result.1.eNorm.mul hw.aemeasurable) ?_
  intro s hms _
  change (∫⁻ k in s, ((fun k => ‖G k‖ₑ) * w) k ∂μ) ≤ _
  rw [lintegral_const_mul _ (pushed_meas ..),pushed_set hm g hms,
    ← lintegral_withDensity_eq_lintegral_mul₀ h.result.1.eNorm.restrict hw.aemeasurable,
    ← restrict_withDensity hms]
  refine (lintegral_mono' (Measure.restrict_mono (subset_refl _) hμ) (le_refl _)).trans ?_
  rw [setLIntegral_map hms hw hs,restrict_withDensity (hs hms),
    lintegral_withDensity_eq_lintegral_mul₀ h.source.1.eNorm.restrict
      (show Measurable (fun k => w (S k)) from hw.comp hs).aemeasurable]
  exact (lintegral_mono hc).trans_eq (lintegral_const_mul _ hg)

open GraphTameHigh (Profile)

/-- A scalar per degree, with no scale-error factor in it. -/
def price (Q : Profile E (m+1)) (L : ℝ) (j : ℕ) :=
  ENNReal.ofReal (sensitivity Q.α Q.c Q.w m L * 8^(j+2) * 1) * (2 * 2^(j+2))

/-- Integrable majorant at each degree, summed over all derivative
distributions, then pushed to the actual output frequency. -/
def modeBound (Q : Profile E (m+1)) (L : ℝ) (μ : Measure ℝ) (r : T → ℝ)
    (f : T → ℝ → Jet E (m+1)) (j : ℕ) (k : ℝ) :=
  price Q L j * pushed μ (common r Q.L f (j+2)) k

theorem modeBound_meas (Q : Profile E (m+1)) (L : ℝ) (μ : Measure ℝ) (r : T → ℝ)
    (f : T → ℝ → Jet E (m+1)) (j : ℕ) : Measurable (modeBound Q L μ r f j) :=
  measurable_const.fun_mul (pushed_meas ..)

variable [TopologicalSpace T] [SecondCountableTopology T] (Q : Profile E (m+1))

theorem modeBound_integral (hm : StripMeasure μ) (h : Input μ r Q.L f) (hL : 0 < L)
    (j : ℕ) :
    (∫⁻ k, modeBound Q L μ r f j k ∂μ) ≤ coefficient Q.α Q.c Q.w m L *
      timeMass μ 2 r Q.L f ^ 2 * (1+timeMass μ 2 r Q.L f)^m * (2⁻¹)^j := by
  unfold modeBound
  rw [lintegral_const_mul _ (pushed_meas ..),pushed_mass hm.frequency]
  refine (mul_le_mul_right (common_integral hm Q.scale h (by omega : 2 ≤ j+2)) _).trans ?_
  have hp := GraphScaleSeries.sensitivity_pos (GraphScaleSeries.diagonal Q
    (f := fun _ => 0) stronglyMeasurable_const j) hL
  change 0 ≤ sensitivity Q.α Q.c Q.w m L at hp
  simpa only [price,ENNReal.ofReal_one,mul_one] using
    GraphScaleSeries.geometric (η := 1) (H := timeMass μ 2 r Q.L f) hp j

theorem total_bound (hm : StripMeasure μ) (h : Input μ r Q.L f) (hL : 0 < L) :
    (∫⁻ k, ∑' j, modeBound Q L μ r f j k ∂μ) ≤ GraphScaleSeries.constant Q.α Q.c Q.w m L *
      timeMass μ 2 r Q.L f ^ 2 * (1+timeMass μ 2 r Q.L f)^m := by
  rw [lintegral_tsum (fun j => (modeBound_meas Q L μ r f j).aemeasurable)]
  refine (tsum_le_tsum (modeBound_integral Q hm h hL)).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  unfold GraphScaleSeries.constant
  ring

end Gsqg.GraphTimeScale
