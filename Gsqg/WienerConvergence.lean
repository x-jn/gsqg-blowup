module

public import Gsqg.WienerReal
public import Gsqg.StarProduct
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

/-!
# Convergence of the nonlinear and linearized series

For the summation steps of nl:N0 and nl:N1, a bound on each Fourier
coefficient is propagated through the complete series. This includes both
analytically weighted absolute convergence and the interchange of summation
with Fourier synthesis. The quantitative estimates are stated independently
of the specific continuous vertical profile space.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace Gsqg.Wiener

variable {E : Type*} [NormedAddCommGroup E] {m : Measure ℝ}
  {F : ℕ → ℝ → E} {w : ℝ → ℝ≥0∞}

/-- Absolute convergence in the weighted horizontal profile norm. -/
def Absolute (m : Measure ℝ) (w : ℝ → ℝ≥0∞) (F : ℕ → ℝ → E) : Prop :=
  (∀ q, AEStronglyMeasurable (F q) m) ∧ (∑' q, ∫⁻ k, ‖F q k‖ₑ * w k ∂m) < ⊤

theorem Absolute.unweighted (h : Absolute m w F) (hw : ∀ k, 1 ≤ w k) :
    (∑' q, ∫⁻ k, ‖F q k‖ₑ ∂m) < ⊤ := by
  refine lt_of_le_of_lt (tsum_le_tsum fun q => lintegral_mono fun k => ?_) h.2
  exact le_mul_of_one_le_right' (hw k)

theorem Absolute.term (h : Absolute m w F) (hw : ∀ k, 1 ≤ w k) (q : ℕ) :
    Integrable (F q) m := by
  refine ⟨h.1 q, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  exact (le_tsum _ q).trans_lt (h.unweighted hw)

theorem Absolute.ae_summable (h : Absolute m w F) (hw : ∀ k, 1 ≤ w k) :
    ∀ᵐ k ∂m, Summable (fun q => ‖F q k‖) := by
  have he : ∀ q, AEMeasurable (fun k => ‖F q k‖ₑ) m := fun q => (h.1 q).eNorm
  have hi := (h.unweighted hw).ne
  rw [← lintegral_tsum he] at hi
  filter_upwards [ae_lt_top' (AEMeasurable.tsum he) hi] with k hk
  exact tsum_eNorm_ne_top_iff_summable_norm.mp hk.ne

theorem Absolute.bound (h : Absolute m w F) (hw : Measurable w) :
    (∫⁻ k, ‖∑' q, F q k‖ₑ * w k ∂m) ≤ ∑' q, ∫⁻ k, ‖F q k‖ₑ * w k ∂m := by
  rw [← lintegral_tsum (f := fun q k => ‖F q k‖ₑ * w k)
    (fun q => (h.1 q).eNorm.fun_mul hw.aemeasurable)]
  refine lintegral_mono fun k => ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left eNorm_tsum_le_tsum_eNorm _

theorem Absolute.integrable [CompleteSpace E] (h : Absolute m w F) (hw : ∀ k, 1 ≤ w k) :
    Integrable (fun k => ∑' q, F q k) m := by
  refine ⟨?_, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  · apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n k => ∑ q ∈ Finset.range n, F q k)
    · intro n
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => h.1 i
    · filter_upwards [h.ae_summable hw] with k hk
      exact hk.of_norm.tendsto_sum_tsum_nat
  · refine lt_of_le_of_lt (lintegral_mono fun k => eNorm_tsum_le_tsum_eNorm) ?_
    rw [lintegral_tsum (fun q => (h.1 q).eNorm)]
    exact h.unweighted hw

theorem Absolute.synthesis [NormedSpace ℂ E] (h : Absolute m w F)
    (hw : ∀ k, 1 ≤ w k) (x : ℝ) :
    StarProduct.synth m (fun k => ∑' q, F q k) x =
      ∑' q, StarProduct.synth m (F q) x := by
  let P := fun k : ℝ => Complex.exp (↑(k*x) * Complex.I)
  have hP : ∀ q, Integrable (fun k => P k • F q k) m :=
    fun q => Push.integrable_phase (S := fun k => k) (h.term hw q) measurable_id x
  have he (q : ℕ) (k : ℝ) : ‖P k • F q k‖ₑ = ‖F q k‖ₑ := by
    rw [eNorm_eq_iff_norm_eq, norm_smul, show ‖P k‖ = 1 from
      Complex.norm_exp_ofReal_mul_I (k*x), one_mul]
  have hi : (∑' q, ∫⁻ k, ‖P k • F q k‖ₑ ∂m) ≠ ⊤ := by
    simp_rw [he]
    exact (h.unweighted hw).ne
  unfold StarProduct.synth
  rw [← integral_tsum (fun q => (hP q).1) hi]
  exact integral_congr_ae (ae_of_all _ fun k => (tsum_const_smul'' (P k)).symm)

/-- A pointwise majorant of finite weighted integral proves full convergence.
The smallness assumptions are used below to construct this majorant. -/
theorem absolute_of_bound (hF : ∀ q, AEStronglyMeasurable (F q) m) (hw : Measurable w)
    {B : ℝ → ℝ≥0∞} (hB : (∫⁻ k, B k * w k ∂m) < ⊤)
    (h : (fun k => ∑' q, ‖F q k‖ₑ) ≤ᵐ[m] B) : Absolute m w F := by
  refine ⟨hF, ?_⟩
  rw [← lintegral_tsum (f := fun q k => ‖F q k‖ₑ * w k)
    (fun q => (hF q).eNorm.fun_mul hw.aemeasurable)]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hB
  filter_upwards [h] with k hk
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left hk _

theorem analytic_ge_one {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℝ) : 1 ≤ analytic ρ k := by
  rw [analytic, ENNReal.one_le_ofReal]
  exact Real.one_le_exp_iff.mpr (by positivity)

variable [SigmaFinite m]

/-- nl:N1(a,c,d), summation from the individual multilinear estimates.
Use a=1 for a single free variable z, a=3 after the tame estimate, and
a=2 or 4 for the corresponding differences. The factor K is uniform in q. -/
theorem coupling_absolute (hm : (m ∗ m) ≪ m) (hm0 : m {0} ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g σ z : ℝ → ℝ≥0∞} (hg : bracket m ρ g ≤ 1/32) (hσ : bracket m ρ σ < ⊤)
    (hz : bracket m ρ z < ⊤) (a : ℝ) {K : ℝ≥0∞} (hK : K < ⊤)
    (hF : ∀ q, AEStronglyMeasurable (F q) m)
    (hf : ∀ q : ℕ, ∀ᵐ k ∂m, ‖F q k‖ₑ ≤
      K * (((q : ℝ≥0∞)+2)^a * 8^(q+2) * sandwich m σ (starPow m g q) z k)) :
    Absolute m (analytic ρ) F ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᵐ k ∂m,
        (∑' q, ‖F q k‖ₑ) ≤ C * sandwich m σ (envelope m g) z k := by
  obtain ⟨C, hC, h⟩ := coupling_series_le a
  have hKC := ENNReal.mul_lt_top hK hC
  have hb : ∀ᵐ k ∂m, (∑' q, ‖F q k‖ₑ) ≤ K * C * sandwich m σ (envelope m g) z k := by
    filter_upwards [h hm σ g z, ae_all_iff.mpr hf] with k hk hfk
    refine (tsum_le_tsum hfk).trans ?_
    rw [ENNReal.tsum_mul_left, mul_assoc K C]
    exact mul_le_mul_right hk K
  refine ⟨absolute_of_bound hF (measurable_analytic ρ)
    (B := fun k => K * C * sandwich m σ (envelope m g) z k) ?_ hb, K*C, hKC, hb⟩
  rw [← bracket_eq (measurable_const.fun_mul (measurable_sandwich _ _ _ _)),
    bracket_smul (measurable_sandwich _ _ _ _) ρ (K*C)]
  exact ENNReal.mul_lt_top hKC ((bracket_sandwich hm hm0 hρ hg σ z).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hσ) hz))

/-- nl:N0, convergence from the bound of nl:tame(a) with q=n-2. -/
theorem diagonal_absolute (hm : (m ∗ m) ≪ m) (hm0 : m {0} ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g : ℝ → ℝ≥0∞} (hg : bracket m ρ g ≤ 1/32) {K : ℝ≥0∞} (hK : K < ⊤)
    (hF : ∀ q, AEStronglyMeasurable (F q) m)
    (hf : ∀ q : ℕ, ∀ᵐ k ∂m, ‖F q k‖ₑ ≤
      K * (((q : ℝ≥0∞)+2)^2 * 8^(q+2) * starPow m g (q+2) k)) :
    Absolute m (analytic ρ) F := by
  have hfin := hg.trans_lt (show (1 : ℝ≥0∞)/32 < ⊤ by finiteness)
  refine (coupling_absolute hm hm0 hρ hg hfin hfin 2 hK hF ?_).1
  intro q
  filter_upwards [hf q, diagonal_sandwich hm g q] with k hk he
  simpa only [he, ENNReal.rpow_two] using hk

section Differentiation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℝ X] [NormedSpace ℝ Y]

/-- A sequence starting at order two, indexed by q=n-2. -/
abbrev Forms (X Y : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] :=
  ∀ q : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin (q+2) => X) Y

/-- The diagonal derivative before using symmetry. -/
def linearized (D : Forms X Y) (q : ℕ) (x : X) : X →L[ℝ] Y :=
  ((D q).linearDeriv (fun _ => x)).comp
    (ContinuousLinearMap.pi fun _ : Fin (q+2) => ContinuousLinearMap.id ℝ X)

theorem linearized_apply (D : Forms X Y) (q : ℕ) (x z : X) :
    linearized D q x z = ∑ i : Fin (q+2), D q (Function.update (fun _ => x) i z) := by
  rw [linearized, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
  rfl

theorem diagonal_derivative (D : Forms X Y) (q : ℕ) (x : X) :
    HasFDerivAt (fun y => D q (fun _ => y)) (linearized D q x) x := by
  let L : X →L[ℝ] (Fin (q+2) → X) :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ X
  exact ((D q).hasFDerivAt (L x)).comp x L.hasFDerivAt

theorem linearized_norm_le (D : Forms X Y) (q : ℕ) (x : X) :
    ‖linearized D q x‖ ≤ (q+2 : ℕ) * ‖D q‖ * ‖x‖^(q+1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [linearized_apply]
  have h (i : Fin (q+2)) :
      ‖D q (Function.update (fun _ => x) i z)‖ ≤ ‖D q‖ * (‖z‖ * ‖x‖^(q+1)) := by
    apply (ContinuousMultilinearMap.le_opNorm _ _).trans
    have he : (fun j => ‖Function.update (fun _ => x) i z j‖) =
        Function.update (fun _ => ‖x‖) i ‖z‖ := by
      funext j
      by_cases hji : j = i <;> simp [hji]
    rw [he, Finset.prod_update_of_mem (Finset.mem_univ i),
      Finset.prod_const, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
        (Finset.mem_univ i)), Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
      show q + 2 - 1 = q + 1 by omega]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- The uniform derivative majorant on the closed radius-1/32 ball. -/
def derivativeBound (C : ℝ) (q : ℕ) : ℝ :=
  (32 * C) * (((q+2 : ℕ) : ℝ)^3 * (1/4 : ℝ)^(q+2))

theorem derivativeBound_summable (C : ℝ) : Summable (derivativeBound C) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one 3
    (by norm_num : ‖(1/4 : ℝ)‖ < 1)
  exact ((summable_nat_add_iff 2).mpr hs).mul_left (32*C)

theorem linearized_bound (D : Forms X Y) {C : ℝ}
    (hD : ∀ q : ℕ, ‖D q‖ ≤ C * ((q+2 : ℕ) : ℝ)^2 * 8^(q+2))
    (q : ℕ) {x : X} (hx : ‖x‖ ≤ 1/32) :
    ‖linearized D q x‖ ≤ derivativeBound C q := by
  refine (linearized_norm_le D q x).trans ?_
  calc
    _ ≤ ((q+2 : ℕ) : ℝ) * (C * ((q+2 : ℕ) : ℝ)^2 * 8^(q+2)) * (1/32 : ℝ)^(q+1) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hD q) (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) hx _) (by positivity)
        (mul_nonneg (by positivity) ((norm_nonneg _).trans (hD q)))
    _ = derivativeBound C q := by
      unfold derivativeBound
      rw [show (1/4 : ℝ) = 8 * (1/32) by norm_num, mul_pow,
        show ((1/32 : ℝ)^(q+2)) = (1/32 : ℝ)^(q+1) * (1/32) from pow_succ _ (q+1)]
      ring

/-- The symmetry hypothesis is precisely invariance under permutations of
the slots. A kernel depending on the product of differences has this property. -/
def SymmetricForms (D : Forms X Y) : Prop :=
  ∀ q (v : Fin (q+2) → X) (e : Equiv.Perm (Fin (q+2))), D q (v ∘ e) = D q v

/-- Symmetry reduces the derivative to n copies of a single insertion. -/
theorem linearized_apply_of_symmetric {D : Forms X Y} (hs : SymmetricForms D)
    (q : ℕ) (x z : X) :
    linearized D q x z =
      (q+2 : ℕ) • D q (Function.update (fun _ => x) 0 z) := by
  have h (i : Fin (q+2)) : D q (Function.update (fun _ => x) i z) =
      D q (Function.update (fun _ => x) 0 z) := by
    have he : Function.update (fun _ : Fin (q+2) => x) 0 z ∘ Equiv.swap i 0 =
        Function.update (fun _ => x) i z := by
      funext j
      by_cases hji : j = i
      · simp [hji]
      · have hne : Equiv.swap i 0 j ≠ 0 := fun hj => hji
          ((Equiv.swap i 0).injective (hj.trans (Equiv.swap_apply_left i 0).symm))
        simp [hne, hji]
    rw [← he, hs q]
  simp only [linearized_apply, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- Full summability, including the boundary of the small ball. -/
theorem diagonal_summable_norm (D : Forms X Y) {C : ℝ}
    (hD : ∀ q : ℕ, ‖D q‖ ≤ C * ((q+2 : ℕ) : ℝ)^2 * 8^(q+2))
    {x : X} (hx : ‖x‖ ≤ 1/32) :
    Summable (fun q => ‖D q (fun _ => x)‖) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one 2
    (by norm_num : ‖(1/4 : ℝ)‖ < 1)
  refine Summable.of_nonneg_of_le (fun q => norm_nonneg _)
    (fun q => ?_) (((summable_nat_add_iff 2).mpr hs).mul_left C)
  calc
    _ ≤ C * ((q+2 : ℕ) : ℝ)^2 * 8^(q+2) * ∏ _ : Fin (q+2), (1/32 : ℝ) :=
      ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le (hD q) (fun _ => hx)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc,
        ← mul_pow]
      norm_num [mul_assoc]

variable [CompleteSpace Y]

/-- The exact derivative at a background strictly inside the radius,
using only the multilinear bound of nl:tame(a). -/
theorem nonlinear_derivative (D : Forms X Y) {C : ℝ}
    (hD : ∀ q : ℕ, ‖D q‖ ≤ C * ((q+2 : ℕ) : ℝ)^2 * 8^(q+2))
    {x : X} (hx : ‖x‖ < 1/32) :
    HasFDerivAt (fun y => ∑' q, D q (fun _ => y)) (∑' q, linearized D q x) x := by
  exact hasFDerivAt_tsum_of_isPreconnected (f := fun q y => D q (fun _ => y))
    (f' := linearized D) (derivativeBound_summable C) (Metric.isOpen_ball)
    (convex_ball (0 : X) (1/32)).isPreconnected
    (fun q y _ => diagonal_derivative D q y)
    (fun q y hy => linearized_bound D hD q (le_of_lt (by simpa [Metric.mem_ball] using hy)))
    (show x ∈ Metric.ball (0 : X) (1/32) by simpa [Metric.mem_ball] using hx)
    (diagonal_summable_norm D hD hx.le).of_norm
    (by simpa [Metric.mem_ball] using hx)

/-- The series for 𝒯z converges throughout the closed ball. -/
theorem coupling_summable {D : Forms X Y} (hs : SymmetricForms D) {C : ℝ}
    (hD : ∀ q : ℕ, ‖D q‖ ≤ C * ((q+2 : ℕ) : ℝ)^2 * 8^(q+2))
    {x : X} (hx : ‖x‖ ≤ 1/32) (z : X) :
    Summable (fun q => (q+2 : ℕ) • D q (Function.update (fun _ => x) 0 z)) := by
  have h : Summable (fun q => linearized D q x) :=
    .of_norm_bounded (derivativeBound_summable C) (fun q => linearized_bound D hD q hx)
  simpa only [ContinuousLinearMap.apply_apply, linearized_apply_of_symmetric hs]
    using h.mapL (ContinuousLinearMap.apply ℝ Y z)

/-- nl:N1, equality between the derivative difference and the series of
linear insertions for a symmetric family, with an arbitrary linear part A. -/
theorem coupling_eq_derivative {D : Forms X Y} (hs : SymmetricForms D) {C : ℝ}
    (hD : ∀ q : ℕ, ‖D q‖ ≤ C * ((q+2 : ℕ) : ℝ)^2 * 8^(q+2))
    (b : Y) (A : X →L[ℝ] Y) {x : X} (hx : ‖x‖ < 1/32) (z : X) :
    fderiv ℝ (fun y => b + A y + ∑' q, D q (fun _ => y)) x z - A z =
      ∑' q, (q+2 : ℕ) • D q (Function.update (fun _ => x) 0 z) := by
  have h : Summable (fun q => linearized D q x) :=
    .of_norm_bounded (derivativeBound_summable C) (fun q => linearized_bound D hD q hx.le)
  have hd := ((A.hasFDerivAt.const_add b).fun_add (nonlinear_derivative D hD hx)).fderiv
  rw [hd]
  change A z + (∑' q, linearized D q x) z - A z = _
  rw [add_sub_cancel_left]
  change (ContinuousLinearMap.apply ℝ Y z) (∑' q, linearized D q x) = _
  rw [ContinuousLinearMap.map_tsum _ h]
  simp only [ContinuousLinearMap.apply_apply, linearized_apply_of_symmetric hs]

/-- In the same notation, the linear part A is exactly the derivative at
zero. This gives the subtraction appearing in the statement of nl:N1. -/
theorem coupling_derivative_difference {D : Forms X Y} (hs : SymmetricForms D) {C : ℝ}
    (hD : ∀ q : ℕ, ‖D q‖ ≤ C * ((q+2 : ℕ) : ℝ)^2 * 8^(q+2))
    (b : Y) (A : X →L[ℝ] Y) {x : X} (hx : ‖x‖ < 1/32) (z : X) :
    let f := fun y => b + A y + ∑' q, D q (fun _ => y)
    fderiv ℝ f x z - fderiv ℝ f 0 z =
      ∑' q, (q+2 : ℕ) • D q (Function.update (fun _ => x) 0 z) := by
  have hz (q : ℕ) : D q (Function.update (fun _ => 0) 0 z) = 0 := by
    apply (D q).map_coord_zero 1
    simp
  have he := coupling_eq_derivative hs hD b A (x := 0) (by norm_num) z
  simp only [hz, smul_zero, tsum_zero, sub_eq_zero] at he
  dsimp only
  rw [he]
  exact coupling_eq_derivative hs hD b A hx z

end Differentiation

/-- The q=0 term is a pure binary convolution. -/
theorem coupling_head (hm : (m ∗ m) ≪ m) (hm0 : m {0} ≠ 0)
    (σ g z : ℝ → ℝ≥0∞) :
    sandwich m σ (starPow m g 0) z =ᵐ[m] star m σ z := by
  have hac : Measure.dirac (0 : ℝ) ≪ m := by
    intro s hs
    have h : (0 : ℝ) ∉ s := fun h => hm0 (measure_mono_null (Set.singleton_subset_iff.mpr h) hs)
    simp [h]
  apply (withDensity_eq_iff_of_sigmaFinite
    (measurable_sandwich _ _ _ _).aemeasurable (measurable_star _ _ _).aemeasurable).mp
  rw [sandwich_spec hm, starPow, Measure.withDensity_rnDeriv_eq _ _ hac, star_spec hm,
    Measure.conv_dirac_zero]

/-- Extract a full background factor from every higher coupling. -/
theorem coupling_extract (hm : (m ∗ m) ≪ m) (σ g z : ℝ → ℝ≥0∞) (q : ℕ) :
    sandwich m σ (starPow m g (q+1)) z =ᵐ[m]
      sandwich m (star m σ g) (starPow m g q) z := by
  apply (withDensity_eq_iff_of_sigmaFinite
    (measurable_sandwich _ _ _ _).aemeasurable (measurable_sandwich _ _ _ _).aemeasurable).mp
  rw [sandwich_spec hm, sandwich_spec hm, starPow, star_spec hm, star_spec hm,
    Measure.conv_comm (m.withDensity (starPow m g q)), ← Measure.conv_assoc]

/-- nl:N1(a), higher-order coupling. Removing the quadratic term supplies
the additional factor ℓ₁(Z₀) inside the convolution. -/
theorem coupling_tail [CompleteSpace E] (hm : (m ∗ m) ≪ m) {g σ z : ℝ → ℝ≥0∞}
    {K : ℝ≥0∞} (hK : K < ⊤) (h : Absolute m w F) (hw : ∀ k, 1 ≤ w k)
    (hf : ∀ q : ℕ, ∀ᵐ k ∂m, ‖F q k‖ₑ ≤
      K * (((q : ℝ≥0∞)+2) * 8^(q+2) * sandwich m σ (starPow m g q) z k)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᵐ k ∂m, ‖(∑' q, F q k) - F 0 k‖ₑ ≤
      C * sandwich m (star m σ g) (envelope m g) z k := by
  obtain ⟨C, hC, hc⟩ := coefficient_bound 1
  refine ⟨K * C * 16, ENNReal.mul_lt_top (ENNReal.mul_lt_top hK hC) (by simp), ?_⟩
  filter_upwards [h.ae_summable hw, ae_all_iff.mpr hf,
    ae_all_iff.mpr (coupling_extract hm σ g z),
    sandwich_series hm (star m σ g) z (measurable_starPow m g) (fun q => 16^q)]
    with k hk hfk heq hs
  rw [hk.of_norm.tsum_eq_zero_add, add_sub_cancel_left]
  refine le_trans eNorm_tsum_le_tsum_eNorm ?_
  change _ ≤ K * C * 16 * sandwich m (star m σ g)
    (fun y => ∑' q : ℕ, 16 ^ q * starPow m g q y) z k
  rw [← hs, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun q => (hfk (q+1)).trans ?_
  rw [heq q, ← pow_one ((↑(q+1 : ℕ) : ℝ≥0∞) + 2)]
  refine (mul_le_mul_right (mul_le_mul_left (hc (q+1)) _) K).trans ?_
  rw [pow_succ]
  exact le_of_eq (by ac_rfl)

end Gsqg.Wiener
