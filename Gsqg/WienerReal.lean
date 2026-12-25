module

public import Gsqg.Wiener
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

/-!
# Summing the Wiener majorants

Section 3.1, nl:sum, and the series estimates used in nl:N0 and nl:N1.
We keep the two free factors separate. The middle convolution power can
have degree zero, in which case its frequency measure is the atom at zero.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Gsqg.Wiener

/-- The base q+2 is at least one, so rounding the exponent up only increases
the majorant. This works for every real exponent, including all a ≥ 0. -/
theorem coefficient_bound_real (a : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ q : ℕ, ((q : ℝ≥0∞)+2)^a * 8^(q+2) ≤ C * 16^q := by
  obtain ⟨C, hC, h⟩ := coefficient_bound ⌈a⌉₊
  refine ⟨C, hC, fun q => le_trans ?_ (h q)⟩
  apply mul_le_mul_left
  rw [← ENNReal.rpow_natCast]
  exact ENNReal.rpow_le_rpow_of_exponent_le
    ((by norm_num : (1 : ℝ≥0∞) ≤ 2).trans le_add_self) (Nat.le_ceil a)

/-- The estimate `nl:sum` with a real exponent and q=n-2. -/
theorem series_le_envelope_real (a : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (m : Measure ℝ) (g : ℝ → ℝ≥0∞) (k : ℝ),
      (∑' q : ℕ, ((q : ℝ≥0∞)+2)^a * 8^(q+2) * starPow m g q k) ≤ C * envelope m g k := by
  obtain ⟨C, hC, h⟩ := coefficient_bound_real a
  refine ⟨C, hC, fun m g k => ?_⟩
  rw [envelope, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun q => ?_
  rw [← mul_assoc C]
  exact mul_le_mul_left (h q) _

variable {m : Measure ℝ}

/-- Density of a pointwise sum, even when the total mass is infinite. -/
theorem density_series {F : ℕ → ℝ → ℝ≥0∞} (hF : ∀ n, Measurable (F n))
    (c : ℕ → ℝ≥0∞) :
    m.withDensity (fun k => ∑' n, c n * F n k) =
      Measure.sum (fun n => c n • m.withDensity (F n)) := by
  have he : (fun k => ∑' n, c n * F n k) = ∑' n, c n • F n := by
    funext k
    rw [ENNReal.tsum_apply]
    rfl
  rw [he, withDensity_tsum (f := fun n => c n • F n) (fun n => measurable_const.smul (hF n))]
  exact congrArg Measure.sum (funext fun n => withDensity_smul _ (hF n))

/-- Tonelli in the analytic norm. -/
theorem bracket_series {F : ℕ → ℝ → ℝ≥0∞} (hF : ∀ n, Measurable (F n))
    (c : ℕ → ℝ≥0∞) (ρ : ℝ) :
    bracket m ρ (fun k => ∑' n, c n * F n k) = ∑' n, c n * bracket m ρ (F n) := by
  unfold bracket mass
  rw [density_series hF c, lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul]

/-- Pointwise domination a.e. controls the analytic norm without assuming
beforehand that either side is integrable. -/
theorem bracket_mono {f g : ℝ → ℝ≥0∞} (h : f ≤ᵐ[m] g) (ρ : ℝ) :
    bracket m ρ f ≤ bracket m ρ g :=
  lintegral_mono' (withDensity_mono h) le_rfl

theorem bracket_smul {g : ℝ → ℝ≥0∞} (hg : Measurable g) (ρ : ℝ) (c : ℝ≥0∞) :
    bracket m ρ (fun k => c * g k) = c * bracket m ρ g := by
  change mass ρ (m.withDensity (c • g)) = c * mass ρ (m.withDensity g)
  rw [withDensity_smul c hg, mass, lintegral_smul_measure]
  rfl

private theorem sum_conv (μ : ℕ → Measure ℝ) (ν : Measure ℝ) [SFinite ν] :
    (Measure.sum μ) ∗ ν = Measure.sum (fun i => μ i ∗ ν) := by
  rw [Measure.conv, Measure.prod_sum_left, Measure.map_sum measurable_add.aemeasurable]
  rfl

private theorem conv_sum (μ : Measure ℝ) (ν : ℕ → Measure ℝ) [∀ n, SFinite (ν n)] :
    μ ∗ (Measure.sum ν) = Measure.sum (fun i => μ ∗ ν i) := by
  rw [Measure.conv, Measure.prod_sum_right, Measure.map_sum measurable_add.aemeasurable]
  rfl

/-- The expression σ ⋆ g ⋆ z in `nl:N1`. -/
def sandwich (m : Measure ℝ) (σ g z : ℝ → ℝ≥0∞) := star m (star m σ g) z

theorem measurable_sandwich (m : Measure ℝ) (σ g z : ℝ → ℝ≥0∞) :
    Measurable (sandwich m σ g z) := measurable_star _ _ _

variable [SigmaFinite m]

theorem sandwich_spec (hm : (m ∗ m) ≪ m) (σ g z : ℝ → ℝ≥0∞) :
    m.withDensity (sandwich m σ g z) =
    (m.withDensity σ ∗ m.withDensity g) ∗ m.withDensity z := by
  rw [sandwich, star_spec hm, star_spec hm]

/-- Both free factors can be left on the outside when summing the remaining
terms. This is an identity of densities for the full frequency measure. -/
theorem sandwich_series (hm : (m ∗ m) ≪ m) (σ z : ℝ → ℝ≥0∞)
    {F : ℕ → ℝ → ℝ≥0∞} (hF : ∀ n, Measurable (F n)) (c : ℕ → ℝ≥0∞) :
    (fun k => ∑' n, c n * sandwich m σ (F n) z k) =ᵐ[m]
      sandwich m σ (fun k => ∑' n, c n * F n k) z := by
  apply (withDensity_eq_iff_of_sigmaFinite
    (Measurable.tsum (f := fun n k => c n * sandwich m σ (F n) z k)
      fun n => measurable_const.fun_mul (measurable_sandwich m σ (F n) z)).aemeasurable
    (measurable_sandwich _ _ _ _).aemeasurable).mp
  rw [density_series (fun n => measurable_sandwich m σ (F n) z) c,
    sandwich_spec hm, density_series hF c, conv_sum, sum_conv]
  refine congrArg Measure.sum (funext fun n => ?_)
  rw [sandwich_spec hm, Measure.conv_smul_right, Measure.conv_smul_left]

/-- Pointwise summation for the coupling and its first derivatives,
`nl:N1`(a)–(d). The two exterior factors are free of derivative losses. -/
theorem coupling_series_le (a : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {m : Measure ℝ} [SigmaFinite m], (m ∗ m) ≪ m →
      ∀ σ g z : ℝ → ℝ≥0∞,
        (fun k => ∑' q : ℕ, ((q : ℝ≥0∞)+2)^a * 8^(q+2) * sandwich m σ (starPow m g q) z k)
          ≤ᵐ[m] (fun k => C * sandwich m σ (envelope m g) z k) := by
  obtain ⟨C, hC, h⟩ := coefficient_bound_real a
  refine ⟨C, hC, ?_⟩
  intro m _ hm σ g z
  filter_upwards [sandwich_series hm σ z (measurable_starPow m g) (fun q => 16^q)] with k hk
  change _ ≤ C * sandwich m σ (fun y => ∑' q : ℕ, 16 ^ q * starPow m g q y) z k
  rw [← hk, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun q => ?_
  rw [← mul_assoc C]
  exact mul_le_mul_left (h q) _

/-- Removing the free-factor distinction gives the full power in nl:N0. -/
theorem diagonal_sandwich (hm : (m ∗ m) ≪ m) (g : ℝ → ℝ≥0∞) (q : ℕ) :
    sandwich m g (starPow m g q) g =ᵐ[m] starPow m g (q + 2) := by
  apply (withDensity_eq_iff_of_sigmaFinite
    (measurable_sandwich _ _ _ _).aemeasurable (measurable_starPow _ _ _).aemeasurable).mp
  rw [sandwich_spec hm, starPow, starPow, star_spec hm, star_spec hm,
    Measure.conv_comm (m.withDensity g)]

/-- The two outside factors may represent the two different free slots of
nl:mult. No smallness of σ or z is needed for the coupling bound. -/
theorem bracket_sandwich (hm : (m ∗ m) ≪ m) (hm0 : m {0} ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g : ℝ → ℝ≥0∞} (hg : bracket m ρ g ≤ 1/32) (σ z : ℝ → ℝ≥0∞) :
    bracket m ρ (sandwich m σ (envelope m g) z) ≤
      2 * bracket m ρ σ * bracket m ρ z := by
  exact (bracket_star hm hρ _ _).trans
    (mul_le_mul_left (bracket_background hm hm0 hρ hg σ) _)

/-- The ℓ₁ majorant of the nonlinear series in nl:N0 and the σ₀ or τ
majorants of the linearized series in nl:N1 are summable in analytic norm. -/
theorem coupling_mass_le (a : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {m : Measure ℝ} [SigmaFinite m], (m ∗ m) ≪ m → m {0} ≠ 0 →
      ∀ {ρ : ℝ}, 0 ≤ ρ → ∀ σ g z : ℝ → ℝ≥0∞, bracket m ρ g ≤ 1/32 →
      (∑' q : ℕ, ((q : ℝ≥0∞)+2)^a * 8^(q+2) *
        bracket m ρ (sandwich m σ (starPow m g q) z)) ≤ C * (2 * bracket m ρ σ * bracket m ρ z) := by
  obtain ⟨C, hC, h⟩ := coupling_series_le a
  refine ⟨C, hC, ?_⟩
  intro m _ hm hm0 ρ hρ σ g z hg
  have h' := bracket_mono (h hm σ g z) ρ
  rw [bracket_smul (measurable_sandwich _ _ _ _) ρ C,
      bracket_series (fun q => measurable_sandwich m σ (starPow m g q) z)
        (fun q => ((q : ℝ≥0∞)+2)^a * 8^(q+2)) ρ] at h'
  exact h'.trans (mul_le_mul_right (bracket_sandwich hm hm0 hρ hg σ z) C)

/-- Specialization to powers with all inputs equal, including the quadratic
order. Taking a=2 gives the precise summability step from nl:tame(a) to nl:N0. -/
theorem diagonal_mass_le (a : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {m : Measure ℝ} [SigmaFinite m], (m ∗ m) ≪ m → m {0} ≠ 0 →
      ∀ {ρ : ℝ}, 0 ≤ ρ → ∀ g : ℝ → ℝ≥0∞, bracket m ρ g ≤ 1/32 →
      (∑' q : ℕ, ((q : ℝ≥0∞)+2)^a * 8^(q+2) *
        bracket m ρ (starPow m g (q+2))) ≤ C * (2 * bracket m ρ g * bracket m ρ g) := by
  obtain ⟨C, hC, h⟩ := coupling_mass_le a
  refine ⟨C, hC, ?_⟩
  intro m _ hm hm0 ρ hρ g hg
  refine le_trans (tsum_le_tsum fun q => ?_) (h hm hm0 hρ g g g hg)
  exact mul_le_mul_right (bracket_mono (diagonal_sandwich hm g q).symm.le ρ) _

end Gsqg.Wiener
