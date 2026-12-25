module

public import Gsqg.CommonBounds

@[expose] public section

/-!
# Uniform bounds on intervals with different right endpoints

In the openness proof for ou:local(ii), nearby trajectories can initially
be compared only up to their own stopping times. The maximum principle
is applied on each individual closed cylinder. The upper bound for the
horizons enters only when removing the exponential weight.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Gsqg.VaryingBounds
open MixedDeriv CommonBounds PicardJets

variable {ι : Type*} {α S C L : ℝ} {B : ℝ≥0∞} {T : ι → ℝ}
  {f : ι → Field} {θ : ι → Path} {u : ι → Velocity}

/-- A stopping rule for the ordinary gradient supremum supplies a finite
integrated budget on each of the stopped intervals. -/
theorem integral_budget (h : ∀ i, Solves α (f i) (T i) (θ i) (u i))
    (hT : ∀ i, T i ≤ S)
    (hL : ∀ i t, t ∈ Icc 0 (T i) → (gradSup (θ i t)).toReal ≤ L) (i : ι) :
    (∫⁻ t in Ico 0 (T i), gradSup (θ i t)) ≤ ENNReal.ofReal L * ENNReal.ofReal S := by
  calc
    _ ≤ ∫⁻ _ : ℝ in Ico 0 (T i), ENNReal.ofReal L := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
      exact (ENNReal.ofReal_toReal (Gradient.closed_finite (h i) (Ico_subset_Icc_self ht))).symm.le.trans
        (ENNReal.ofReal_le_ofReal (hL i t (Ico_subset_Icc_self ht)))
    _ ≤ _ := by
      rw [setLIntegral_const, Real.volume_Ico, sub_zero]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hT i)) _

/-- No common positive lower bound for `T i` is required. In particular,
none of the functions is extended past its own right endpoint. -/
theorem uniform_jets (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound α C)
    (h : ∀ i, Solves α (f i) (T i) (θ i) (u i)) (hT : ∀ i, T i ≤ S)
    (hB : B ≠ ⊤) (hg : ∀ i, (∫⁻ t in Ico 0 (T i), gradSup (θ i t)) ≤ B)
    (h0 : InitialBounds f) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i t, t ∈ Icc 0 (T i) → ∀ p : Word, p.length ≤ m →
      ∀ x, |jet p (θ i t) x| ≤ A := by
  have first (n : ℕ) (hn : n ≤ 1) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ i t, t ∈ Icc 0 (T i) → ∀ p : Word, p.length ≤ n →
        ∀ x, |jet p (θ i t) x| ≤ A := by
    obtain ⟨D,hD,hd⟩ := h0 1
    exact ⟨max D (2 * D * (1 + Real.sqrt (2 * Real.exp (4 * (2 * C * B.toReal))))),
      hD.trans (le_max_left ..), fun i _ ht p hp =>
        first_order hC hb (h i) (active_step (h i)) hB (hg i) hD (hd i) ht p (hp.trans hn)⟩
  induction m with
  | zero => exact first 0 zero_le_one
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl | hm
    · exact first 1 le_rfl
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨D,hD,hd⟩ := h0 (m+1)
    let b := 2 ^ (m+2) * A * C + 1
    have hbn : 0 ≤ b := by unfold b; positivity
    refine ⟨D * Real.exp (b * S), by positivity, fun i t ht p hp x => ?_⟩
    have hw : weighted b (θ i) p t x ≤ D := weighted_active hm hC hb (h i) hA (ha i) hD
      (lift_initial (active_step (h i)) (hd i)) t ht p hp x
    rw [weighted, neg_mul, Real.exp_neg, ← div_eq_mul_inv] at hw
    exact ((div_le_iff₀ (Real.exp_pos _)).mp hw).trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_monotone (mul_le_mul_of_nonneg_left (ht.2.trans (hT i)) hbn)) hD)

/-- All Sobolev energies stay bounded uniformly up to and including each
member's stopping time. -/
theorem uniform_energy (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound α C)
    (h : ∀ i, Solves α (f i) (T i) (θ i) (u i)) (hT : ∀ i, T i ≤ S)
    (hB : B ≠ ⊤) (hg : ∀ i, (∫⁻ t in Ico 0 (T i), gradSup (θ i t)) ≤ B)
    (h0 : InitialBounds f) (m : ℕ) :
    ∃ A : ℝ, ∀ i t, t ∈ Icc 0 (T i) → SobolevEmbedding.energy m (θ i t) ≤ A := by
  obtain ⟨A,_,ha⟩ := uniform_jets hC hb h hT hB hg h0 m
  exact ⟨3 ^ m * A ^ 2, fun i t ht => JetEnergy.energy_le (Lifetime.slice (h i) ht) m
    (fun p hp x _ => ha i t ht p hp x)⟩

theorem uniform_energy_of_gradSup (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound α C)
    (h : ∀ i, Solves α (f i) (T i) (θ i) (u i)) (hT : ∀ i, T i ≤ S)
    (hL : ∀ i t, t ∈ Icc 0 (T i) → (gradSup (θ i t)).toReal ≤ L)
    (h0 : InitialBounds f) (m : ℕ) :
    ∃ A : ℝ, ∀ i t, t ∈ Icc 0 (T i) → SobolevEmbedding.energy m (θ i t) ≤ A :=
  uniform_energy hC hb h hT (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (integral_budget h hT hL) h0 m

end Gsqg.VaryingBounds
