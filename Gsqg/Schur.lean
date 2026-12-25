module

public import Gsqg.CauchyKernel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# Weighted estimates and cutoff tails for the multilinear terms

Section 3, Lemma 3.6 (`nl:ML2`, `nl:Mdsup`, `nl:MdL2`). A single
integrable convolution majorant gives the energy estimate. The same
argument can be used for the difference of two kernels.
-/

noncomputable section

open MeasureTheory Set Filter
open Gsqg.Multilinear Gsqg.CauchyKernel

namespace Gsqg.Schur
section Energy

variable {w : ℝ × ℝ → ℝ} {f : ℝ → ℝ}

/-- Integrating the shifted term in Schur's estimate gives the same
mass as integrating the unshifted term, even on the unbounded strip. -/
theorem translated_mass (hw : Integrable w strip) (hwm : Measurable w)
    (hf : Integrable f volume) (hfm : Measurable f) :
    let H := fun p : ℝ × ℝ × ℝ => w p.2 * f (p.1-p.2.2)
    Integrable H ((volume : Measure ℝ).prod strip) ∧
      (∫ p, H p ∂(volume : Measure ℝ).prod strip) =
        (∫ z, w z ∂strip) * ∫ y, f y := by
  let H := fun p : ℝ × ℝ × ℝ => w p.2 * f (p.1-p.2.2)
  have hm : Measurable H := by unfold H; fun_prop
  have hi : Integrable H ((volume : Measure ℝ).prod strip) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun z => (hf.comp_sub_right z.2).const_mul (w z)
    · have he (z : ℝ × ℝ) : (∫ y, ‖H (y,z)‖) = ‖w z‖ * ∫ t, ‖f t‖ := by
        simp only [H, norm_mul]
        rw [integral_const_mul, integral_sub_right_eq_self (fun t => ‖f t‖)]
      simp_rw [he]
      exact hw.norm.mul_const _
  refine ⟨hi, ?_⟩
  change (∫ p, H p ∂(volume : Measure ℝ).prod strip) = _
  rw [integral_prod_symm H hi]
  simp only [H]
  simp_rw [integral_const_mul, integral_sub_right_eq_self]
  rw [integral_mul_const]

/-- The nonnegative comparator for the weighted norm squared in
`nl:ML2`. -/
def squareEnvelope (w : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  w p.2 * f p.1 ^ 2 + w p.2 * f (p.1-p.2.2) ^ 2

theorem square_mass (hw : Integrable w strip) (hwm : Measurable w)
    (hf : Integrable (fun t => f t ^ 2) volume) (hfm : Measurable f) :
    Integrable (squareEnvelope w f) ((volume : Measure ℝ).prod strip) ∧
      (∫ p, squareEnvelope w f p ∂(volume : Measure ℝ).prod strip) =
        2 * (∫ z, w z ∂strip) * ∫ y, f y ^ 2 := by
  obtain ⟨ht,he⟩ := translated_mass hw hwm hf (hfm.pow_const 2)
  have hu : Integrable (fun p : ℝ × ℝ × ℝ => w p.2 * f p.1 ^ 2)
      ((volume : Measure ℝ).prod strip) := (hw.mul_prod hf).swap
  refine ⟨hu.add ht, ?_⟩
  unfold squareEnvelope
  rw [integral_add hu ht, he, integral_prod_symm _ hu]
  simp_rw [integral_const_mul, integral_mul_const]
  ring

/-- The pointwise step of Schur's test. The proof uses only the
arithmetic-geometric mean inequality and the mass of the convolution
kernel. -/
theorem square_bound (hw : Integrable w strip) (hwn : ∀ z, 0 ≤ w z)
    {F : ℝ × ℝ → ℂ} {y : ℝ}
    (hi : Integrable (fun z => squareEnvelope w f (y,z)) strip)
    (hF : ∀ᵐ z ∂strip, ‖F z‖ ≤ w z * (f y + f (y-z.2))) :
    ‖∫ z, F z ∂strip‖ ^ 2 ≤
      2 * (∫ z, w z ∂strip) * ∫ z, squareEnvelope w f (y,z) ∂strip := by
  let A := ∫ z, w z ∂strip
  let a := ‖∫ z, F z ∂strip‖
  let D := ∫ z, squareEnvelope w f (y,z) ∂strip
  have hA : 0 ≤ A := integral_nonneg hwn
  have ha : 0 ≤ a := norm_nonneg _
  rcases hA.eq_or_lt with hz|hp
  · have he := (integral_eq_zero_iff_of_nonneg hwn hw).mp hz.symm
    have hf : F =ᵐ[strip] 0 := by
      filter_upwards [hF, he] with z hf he
      simp only [he, Pi.zero_apply, zero_mul, norm_le_zero_iff] at hf
      exact hf
    dsimp only [A] at hz
    rw [integral_congr_ae hf, integral_zero', ← hz]
    simp
  have haux : 2*A*a*a ≤ a^2 * A + 2*A^2 * D := by
    calc
      _ = ‖∫ z, (2*A*a) • F z ∂strip‖ := by
        rw [integral_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*A*a)]
      _ ≤ ∫ z, (a^2 * w z + 2*A^2 * squareEnvelope w f (y,z)) ∂strip := by
        refine norm_integral_le_of_norm_le ((hw.const_mul _).add (hi.const_mul _)) ?_
        filter_upwards [hF] with z hz
        rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*A*a)]
        refine (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*A*a)).trans ?_
        have hsq : 2*A*a*(f y + f (y-z.2)) ≤ a^2 + 2*A^2 * (f y ^ 2 + f (y-z.2) ^ 2) := by
          nlinarith [sq_nonneg (a - A*(f y + f (y-z.2))), sq_nonneg (A*(f y - f (y-z.2)))]
        unfold squareEnvelope
        linarith [mul_le_mul_of_nonneg_left hsq (hwn z)]
      _ = _ := by
        rw [integral_add (hw.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul]
  change a^2 ≤ 2 * A * D
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith

/-- Schur's test for the two terms appearing in the energy estimate of
Lemma 3.6. The integration in `y` may be restricted to a measurable
profile by extending the output by zero. -/
theorem schur (hw : Integrable w strip) (hwm : Measurable w) (hwn : ∀ z, 0 ≤ w z)
    (hf : Integrable (fun t => f t ^ 2) volume) (hfm : Measurable f)
    {g : ℝ → ℂ} (hg : Measurable g) {F : ℝ → ℝ × ℝ → ℂ}
    (he : ∀ y, g y = ∫ z, F y z ∂strip)
    (hF : ∀ y, ∀ᵐ z ∂strip, ‖F y z‖ ≤ w z * (f y + f (y-z.2))) :
    Integrable (fun y => ‖g y‖^2) volume ∧
      (∫ y, ‖g y‖^2) ≤ 4 * (∫ z, w z ∂strip)^2 * ∫ y, f y ^ 2 := by
  obtain ⟨hi,hm⟩ := square_mass hw hwm hf hfm
  let B (y : ℝ) := 2 * (∫ z, w z ∂strip) * ∫ z, squareEnvelope w f (y,z) ∂strip
  have hb : Integrable B volume := hi.integral_prod_left.const_mul _
  have hle : ∀ᵐ y ∂volume, ‖g y‖^2 ≤ B y := by
    filter_upwards [hi.prod_right_ae] with y hy
    rw [he y]
    exact square_bound hw hwn hy (hF y)
  have hgi : Integrable (fun y => ‖g y‖^2) volume := by
    refine hb.mono' ((hg.norm.pow_const 2).aestronglyMeasurable) ?_
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hle
  refine ⟨hgi, (integral_mono_ae hgi hb hle).trans_eq ?_⟩
  unfold B
  rw [integral_const_mul, ← integral_prod _ hi, hm]
  ring

end Energy

section Tails

variable {d α c : ℝ}

/-- The two tails in the horizontal variable. -/
def oneSide (α d r : ℝ) : ℝ :=
  (Ioi (d/2)).indicator (fun t => t ^ (-α-2)) r

def tail (α d : ℝ) (z : ℝ × ℝ) : ℝ := oneSide α d z.1 + oneSide α d (-z.1)

theorem tail_nonneg (α : ℝ) (hd : 8 ≤ d) (z : ℝ × ℝ) : 0 ≤ tail α d z := by
  have h (r : ℝ) : 0 ≤ oneSide α d r := by
    unfold oneSide
    by_cases hr : r ∈ Ioi (d/2)
    · rw [indicator_of_mem hr]
      exact Real.rpow_nonneg (by linarith [mem_Ioi.mp hr]) _
    · rw [indicator_of_notMem hr]
  exact add_nonneg (h _) (h _)

theorem tail_measurable (α d : ℝ) : Measurable (tail α d) := by
  have h : Measurable (oneSide α d) :=
    Measurable.indicator (by fun_prop) measurableSet_Ioi
  exact (h.comp measurable_fst).add (h.comp measurable_fst.neg)

theorem tail_on {z : ℝ × ℝ} (hd : 8 ≤ d) (hz : d / 2 < |z.1|) :
    tail α d z = |z.1| ^ (-α-2) := by
  unfold tail oneSide
  rcases le_total 0 z.1 with h|h
  · rw [abs_of_nonneg h] at hz ⊢
    rw [indicator_of_mem (mem_Ioi.mpr hz),
      indicator_of_notMem (show -z.1 ∉ Ioi (d/2) by simp only [mem_Ioi, not_lt]; linarith), add_zero]
  · rw [abs_of_nonpos h] at hz ⊢
    rw [indicator_of_notMem (show z.1 ∉ Ioi (d/2) by simp only [mem_Ioi, not_lt]; linarith),
      indicator_of_mem (mem_Ioi.mpr hz), zero_add]

/-- The full `d^(-1-α)` decay, including the fixed vertical width. -/
theorem tail_mass (h₀ : 0 < α) (hd : 8 ≤ d) :
    Integrable (tail α d) strip ∧
      (∫ z, tail α d z ∂strip) = 12 * 2 ^ (α+1) / (α+1) * d ^ (-1-α) := by
  have h : Integrable (oneSide α d) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -α-2 < -1)
      (by linarith : 0 < d/2)).integrable_indicator measurableSet_Ioi
  let g (r : ℝ) := oneSide α d r + oneSide α d (-r)
  have hg : Integrable g volume := h.add h.comp_neg
  have hone : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Icc (-3 : ℝ) 3)) :=
    integrable_const _
  have he : tail α d = fun z => g z.1 * 1 := by funext z; rw [mul_one]; rfl
  rw [he]
  refine ⟨hg.mul_prod hone, ?_⟩
  rw [integral_prod_mul g (fun _ => 1), setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc_of_le (by norm_num : (-3:ℝ) ≤ 3)]
  unfold g
  rw [integral_add h h.comp_neg, integral_neg_eq_self]
  unfold oneSide
  rw [integral_indicator measurableSet_Ioi,
    integral_Ioi_rpow_of_lt (by linarith : -α-2 < -1) (by linarith : 0 < d/2),
    show -α - 2 + 1 = -1 - α by ring,
    Real.div_rpow (by linarith : 0 ≤ d) (by norm_num : (0:ℝ) ≤ 2),
    show -1 - α = -(α+1) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) (α+1)]
  field_simp
  ring

/-- A version of the factorial cancellation valid for either majorant. -/
theorem normalize {m : ℕ} {U : ℝ} {q G : ℂ} (hc : 0 ≤ c) (hu : 0 ≤ U)
    (hg : ‖G‖ ≤ 2 * c * (m.factorial : ℝ) * 4^m * U) :
    ‖-(q * G) / ((m+1).factorial : ℂ)‖ ≤ c * 4^(m+1) * ‖q‖ * U := by
  have hfac : 0 < ((m+1).factorial : ℝ) := by positivity
  rw [norm_div, norm_neg, norm_mul, Complex.norm_natCast, div_le_iff₀ hfac]
  refine (mul_le_mul_of_nonneg_left hg (norm_nonneg q)).trans ?_
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hm : 0 ≤ (m:ℝ) := by positivity
  have hpos : 0 ≤ c * ‖q‖ * (m.factorial : ℝ) * 4^m * U := by positivity
  linarith [mul_nonneg hm hpos]

/-- Normalized estimate for the omitted part of the cutoff kernel.
For this estimate all input differences may be bounded by their suprema. -/
theorem tail_kernel {m : ℕ} (hm : 1 ≤ m) (h₀ : 0 < α) (h₁ : α < 1)
    (hc : 0 ≤ c) (hd : 8 ≤ d) {χ : ℝ → ℝ} (hχ : ∀ r, |χ r| ≤ 1)
    (hzero : ∀ r, |r| ≤ d/2 → χ r = 0) (q : ℝ → ℂ) (y : ℝ) (z : ℝ × ℝ)
    (hz : |z.2| ≤ 3) :
    ‖coefficient m α c χ q y z‖ ≤ c * 4^(m+1) * ‖q (y-z.2)‖ * tail α d z := by
  have ht := tail_nonneg α hd z
  by_cases hr : |z.1| ≤ d/2
  · have he : coefficient m α c χ q y z = 0 := by simp [coefficient, hzero _ hr]
    rw [he, norm_zero]
    positivity
  · have h : z ≠ 0 := by intro h; subst z; simp at hr; linarith
    rw [coefficient, ite_eq_right h]
    apply normalize hc ht
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, tail_on hd (lt_of_not_ge hr)]
    refine (mul_le_mul_of_nonneg_right (hχ z.1) (abs_nonneg _)).trans ?_
    rw [one_mul]
    exact vertical_far hm h₀ h₁ hc (by linarith) hz

end Tails

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset ι} {i : ι} {lambda α c d : ℝ} {E : Set ℝ}
    {χ : ℝ → ℝ} {q : ℝ → ℂ} {g : ι → ℝ → ℂ} {b : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- The ordinary near-field kernel after paying the `n−2` Lipschitz factors. -/
theorem near_kernel {m : ℕ} (hm : s.card + 2 = m+1) (h₀ : 0 < α) (h₁ : α < 1)
    (hc : 0 ≤ c) (hχ : ∀ r, |χ r| ≤ 1) (q : ℝ → ℂ) (y : ℝ) (z : ℝ × ℝ) :
    ‖coefficient m α c χ q y z‖ * ‖z‖ ^ s.card ≤
      c * 4^(m+1) * ‖q (y-z.2)‖ * majorant α z := by
  have ht := majorant_nonneg α z
  by_cases h : z = 0
  · simp only [coefficient, ite_eq_left h, norm_zero, zero_mul]
    positivity
  have hb : ‖coefficient m α c χ q y z‖ ≤
      c * 4^(m+1) * ‖q (y-z.2)‖ * ‖z‖ ^ (-α - (m : ℝ)) := by
    rw [coefficient, ite_eq_right h]
    apply normalize hc (by positivity)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_right (hχ z.1) (abs_nonneg _)).trans ?_
    rw [one_mul]
    refine (vertical_bound m h₀ h₁ hc h).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr h) (norm_le_radius z)
      (by linarith [Nat.cast_nonneg (α := ℝ) m])
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ ‖z‖ ^ s.card)).trans_eq ?_
  rw [mul_assoc, ← cancel_powers hm h₀]
  push_cast
  rw [show -α - ((m:ℝ)+1) + 1 = -α - m by ring]

/-- The product of all norms apart from the energy factor. -/
def cost (s : Finset ι) (i : ι) (lambda : ℝ) (k b : ι → ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (if j ∈ s then (1 + lambda * |k j|) * b j else b j)

theorem cost_nonneg (s : Finset ι) (i : ι) {lambda : ℝ} (hl : 0 ≤ lambda)
    (k : ι → ℝ) (hb : ∀ i, 0 ≤ b i) : 0 ≤ cost s i lambda k b := by
  refine Finset.prod_nonneg (fun j _ => ?_)
  have hb' := hb j
  split <;> positivity

/-- Product estimate with the first free factor kept pointwise. This
also covers the far-field case `s=∅`. -/
theorem product_except (hi : i ∉ s) (hl : 0 ≤ lambda) (k : ι → ℝ)
    {z : ℝ × ℝ} {y : ℝ}
    (ha : ∀ j, ‖g j y‖ ≤ b j) (hb : ∀ j, ‖g j (y-z.2)‖ ≤ b j)
    (hd : ∀ j ∈ s, ‖g j y - g j (y-z.2)‖ ≤ 2 * |z.2| * b j) :
    ‖∏ j, delta lambda 0 y (fun _ => g j) (k j) z‖ ≤
      (‖g i y‖ + ‖g i (y-z.2)‖) *
        (2^(Fintype.card ι-1) * cost s i lambda k b * ‖z‖^s.card) := by
  let t := Finset.univ.erase i
  let D := fun j => delta lambda 0 y (fun _ => g j) (k j) z
  have hD : ‖D i‖ ≤ ‖g i y‖ + ‖g i (y-z.2)‖ := by
    unfold D delta
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul, norm_mul, norm_phase, norm_phase, one_mul, one_mul]
  change ‖∏ j, D j‖ ≤ _
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine mul_le_mul hD ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  calc
    _ ≤ ∏ j ∈ t, (2 * (if j ∈ s then (1 + lambda * |k j|) * b j else b j) *
        (if j ∈ s then ‖z‖ else 1)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j _
      unfold D
      by_cases hj : j ∈ s
      · simp only [ite_eq_left hj]
        exact delta_lipschitz hl (hb j) (hd j hj)
      · simp only [ite_eq_right hj, mul_one]
        exact delta_free (ha j) (hb j)
    _ = _ := by
      have ht : {j ∈ t | j ∈ s} = s := by
        ext j
        simp only [t, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact and_iff_right_of_imp (fun hj => ne_of_mem_of_not_mem hj hi)
      have hcard : t.card = Fintype.card ι - 1 := by
        simp [t, Finset.card_erase_of_mem]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Finset.prod_filter, ht,
        Finset.prod_const, Finset.prod_const, hcard]
      rfl

variable {φ : ℝ → ℝ} {P Q C : ℝ} {k : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- Move the profile weight onto the one energy input. -/
theorem move_weight (hp : ∀ t, 0 ≤ φ t) (hp' : ∀ t, φ t ≤ P)
    (hQ : 0 ≤ Q) (hq : ∀ t, ‖q t‖ ≤ Q * φ t)
    {x x' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') (u v : ℝ) :
    φ u * ‖q v‖ * (x+x') ≤ Q * P * (φ u * x + φ v * x') := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hq v) (hp u))
    (add_nonneg hx hx')).trans ?_
  have hu := hp u
  have hv := hp v
  have h₁ := mul_le_mul_of_nonneg_left (hp' v) (by positivity : 0 ≤ Q * φ u * x)
  have h₂ := mul_le_mul_of_nonneg_left (hp' u) (by positivity : 0 ≤ Q * φ v * x')
  linarith only [h₁, h₂]

/-- The common, frequency-dependent constant before integration. -/
def amplitude (C Q P : ℝ) (s : Finset ι) (i : ι) (lambda : ℝ) (k b : ι → ℝ) : ℝ :=
  C * Q * P * (2^(Fintype.card ι-1) * cost s i lambda k b)

theorem amplitude_nonneg (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    (s : Finset ι) (i : ι) (hl : 0 ≤ lambda) (k : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ amplitude C Q P s i lambda k b := by
  unfold amplitude
  have h := cost_nonneg s i hl k hb
  positivity

/-- Both the full and cutoff difference estimates can be proved with
this weighted pointwise bound. -/
theorem energy_bound (hi : i ∉ s) (hl : 0 ≤ lambda) (k : ι → ℝ)
    (hp : ∀ t, 0 ≤ φ t) (hp' : ∀ t, φ t ≤ P) (hs : ∀ t ∉ E, φ t = 0)
    (hQ : 0 ≤ Q) (hq : ∀ t, ‖q t‖ ≤ Q * φ t)
    (hb : ∀ j, 0 ≤ b j) (hg : ∀ j, ∀ t ∈ E, ‖g j t‖ ≤ b j)
    (hd : ∀ j ∈ s, ∀ t ∈ E, ∀ u ∈ E, ‖g j t - g j u‖ ≤ 2 * |t-u| * b j)
    {w : ℝ × ℝ → ℝ} (hwn : ∀ z, 0 ≤ w z) (hC : 0 ≤ C)
    {y : ℝ} {z : ℝ × ℝ} {K : ℝ × ℝ → ℂ}
    (hsK : K z ≠ 0 → y-z.2 ∈ E)
    (hK : ‖K z‖ * ‖z‖ ^ s.card ≤ C * ‖q (y-z.2)‖ * w z) :
    ‖(φ y : ℂ) * integrand K lambda 0 y (fun j _ => g j) k z‖ ≤
      amplitude C Q P s i lambda k b * w z *
        (φ y * ‖g i y‖ + φ (y-z.2) * ‖g i (y-z.2)‖) := by
  have ht := hp y
  have hu := hp (y-z.2)
  have hw := hwn z
  have ha := amplitude_nonneg hC hQ (ht.trans (hp' y)) s i hl k hb
  by_cases hy : y ∈ E
  · by_cases hz : K z = 0
    · rw [integrand, hz, zero_mul, mul_zero, norm_zero]
      positivity
    have hv := hsK hz
    have hprod := product_except hi hl k (z := z)
      (fun j => hg j y hy) (fun j => hg j _ hv)
      (fun j hj => by simpa using hd j hj _ hy _ hv)
    have hm := move_weight hp hp' hQ hq (norm_nonneg (g i y))
      (norm_nonneg (g i (y-z.2))) y (y-z.2)
    have hc := cost_nonneg s i hl k hb
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, integrand, norm_mul]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)) ht).trans ?_
    calc
      _ = (‖K z‖ * ‖z‖ ^ s.card) * (φ y * (‖g i y‖ + ‖g i (y-z.2)‖)) *
            (2^(Fintype.card ι-1) * cost s i lambda k b) := by ring
      _ ≤ (C * ‖q (y-z.2)‖ * w z) * (φ y * (‖g i y‖ + ‖g i (y-z.2)‖)) *
            (2^(Fintype.card ι-1) * cost s i lambda k b) := by gcongr
      _ = (φ y * ‖q (y-z.2)‖ * (‖g i y‖ + ‖g i (y-z.2)‖)) *
            (C * w z * (2^(Fintype.card ι-1) * cost s i lambda k b)) := by ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right hm (by positivity :
          0 ≤ C * w z * (2^(Fintype.card ι-1) * cost s i lambda k b))).trans_eq ?_
        unfold amplitude
        ring
  · rw [hs y hy, Complex.ofReal_zero, zero_mul, norm_zero]
    positivity

omit [Fintype ι] [DecidableEq ι] in
theorem weighted_integrable (hE : IsCompact E)
    (hp : ∀ t, 0 ≤ φ t) (hp' : ∀ t, φ t ≤ P) (hs : ∀ t ∉ E, φ t = 0)
    (hpm : Measurable φ) {u : ℝ → ℂ} (hm : Measurable u)
    {B : ℝ} (hg : ∀ t ∈ E, ‖u t‖ ≤ B) :
    Integrable (fun t => (φ t * ‖u t‖)^2) volume := by
  have he : IntegrableOn (fun t => (φ t * ‖u t‖)^2) E volume := by
    refine IntegrableOn.of_bound hE.measure_lt_top (by fun_prop) ((P*B)^2) ?_
    filter_upwards [ae_restrict_mem hE.measurableSet] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have ht' := hp t
    have hB := (norm_nonneg _).trans (hg t ht)
    have hP := ht'.trans (hp' t)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hp' t) (hg t ht)
      (norm_nonneg _) hP) 2
  refine (he.integrable_indicator hE.measurableSet).congr (Eventually.of_forall fun t => ?_)
  by_cases h : t ∈ E
  · rw [indicator_of_mem h]
  · simp [indicator_of_notMem h, hs t h]

omit [Fintype ι] [DecidableEq ι] in
theorem coefficient_joint {q : ℝ → ℂ} (m : ℕ) (α c : ℝ) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hq : Continuous q) :
    Measurable (Function.uncurry (coefficient m α c χ q)) := by
  have hm : Measurable (fun z : ℝ × ℝ =>
      χ z.1 * iteratedDeriv m (potential α c z.1) z.2) :=
    (hχ.comp measurable_fst).mul (derivative_measurable α c m)
  have hs : MeasurableSet {p : ℝ × ℝ × ℝ | p.2 = 0} :=
    measurable_snd (measurableSet_singleton (0 : ℝ × ℝ))
  unfold Function.uncurry coefficient
  apply Measurable.ite hs measurable_const
  exact ((hq.measurable.comp (f := fun p : ℝ × ℝ × ℝ => p.1-p.2.2) (by fun_prop)).mul
    (Complex.measurable_ofReal.comp (hm.comp measurable_snd))).neg.div_const _

omit [DecidableEq ι] in
theorem mode_measurable {L : ℝ → ℝ × ℝ → ℂ} (hL : Measurable (Function.uncurry L))
    (hm : ∀ j, Measurable (g j)) (lambda : ℝ) (k : ι → ℝ) :
    Measurable (fun y => mode (L y) lambda y (fun j _ => g j) k) := by
  unfold mode
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  apply hL.mul
  apply Finset.measurable_prod
  intro j _
  have h₁ : Measurable (fun p : ℝ × ℝ × ℝ => g j (p.1-p.2.2)) :=
    (hm j).comp (f := fun p : ℝ × ℝ × ℝ => p.1-p.2.2) (by fun_prop)
  have h₂ : Measurable (fun p : ℝ × ℝ × ℝ => phase (-(lambda * k j * p.2.1))) := by
    unfold phase
    fun_prop
  exact ((hm j).comp measurable_fst).sub (h₂.mul h₁)

/-- The output energy and the input energy on the full real line.
Since the weight vanishes off the two profile intervals the two
energies are exactly those on E. -/
def energy (φ : ℝ → ℝ) (u : ℝ → ℂ) : ℝ := ∫ t, (φ t * ‖u t‖)^2

omit [Fintype ι] [DecidableEq ι] in
theorem energy_eq (hs : ∀ t ∉ E, φ t = 0) (u : ℝ → ℂ) :
    energy φ u = ∫ t in E, (φ t * ‖u t‖)^2 := by
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => by simp [hs t ht])).symm

/-- The common squared L² estimate with exponential factor
8^n, for the kernel and its truncation error. -/
theorem coefficient_energy (hE : IsCompact E) (hi : i ∉ s) (hl : 0 ≤ lambda)
    (k : ι → ℝ) (hc : 0 ≤ c) (hχ : Measurable χ)
    (hp : ∀ t, 0 ≤ φ t) (hp' : ∀ t, φ t ≤ P) (hs : ∀ t ∉ E, φ t = 0)
    (hpm : Measurable φ) (hQ : 0 ≤ Q) (hqc : Continuous q) (hq : ∀ t, ‖q t‖ ≤ Q * φ t)
    (hm : ∀ j, Measurable (g j)) (hb : ∀ j, 0 ≤ b j) (hg : ∀ j, ∀ t ∈ E, ‖g j t‖ ≤ b j)
    (hd : ∀ j ∈ s, ∀ t ∈ E, ∀ u ∈ E, ‖g j t - g j u‖ ≤ 2 * |t-u| * b j)
    {w : ℝ × ℝ → ℝ} (hw : Integrable w strip) (hwm : Measurable w) (hwn : ∀ z, 0 ≤ w z)
    {m : ℕ} (hn : Fintype.card ι = m+1)
    (hK : ∀ y, ∀ᵐ z ∂strip, ‖coefficient m α c χ q y z‖ * ‖z‖ ^ s.card ≤
      c * 4^(m+1) * ‖q (y-z.2)‖ * w z) :
    let M := fun y => mode (coefficient m α c χ q y) lambda y (fun j _ => g j) k
    Integrable (fun y => (φ y * ‖M y‖)^2) volume ∧
      energy φ M ≤ (c * 8^(m+1) * Q * P * cost s i lambda k b * ∫ z, w z ∂strip)^2 *
        energy φ (g i) := by
  let L := coefficient m α c χ q
  let M := fun y => mode (L y) lambda y (fun j _ => g j) k
  let A := amplitude (c * 4^(m+1)) Q P s i lambda k b
  let F := fun y z => (φ y : ℂ) * integrand (L y) lambda 0 y (fun j _ => g j) k z
  let G := fun y => (φ y : ℂ) * M y
  have hC : 0 ≤ c * 4^(m+1) := by positivity
  have hA : 0 ≤ A := amplitude_nonneg hC hQ ((hp 0).trans (hp' 0)) s i hl k hb
  have hG : Measurable G := (Complex.measurable_ofReal.comp hpm).mul
    (mode_measurable (coefficient_joint m α c hχ hqc) hm lambda k)
  have he (y : ℝ) : G y = ∫ z, F y z ∂strip := by
    unfold F
    rw [integral_const_mul, integral_mode]
    simp [phase, G, M]
  have hF (y : ℝ) : ∀ᵐ z ∂strip, ‖F y z‖ ≤ A * w z *
      (φ y * ‖g i y‖ + φ (y-z.2) * ‖g i (y-z.2)‖) := by
    filter_upwards [hK y] with z hz
    refine energy_bound hi hl k hp hp' hs hQ hq hb hg hd hwn hC ?_ hz
    intro h
    by_contra hs'
    have he : q (y-z.2) = 0 := by
      simpa [hs _ hs'] using hq (y-z.2)
    exact h (by simp [L, coefficient, he])
  obtain ⟨hint,hle⟩ := schur (hw.const_mul A) (measurable_const.mul hwm)
    (fun z => mul_nonneg hA (hwn z)) (weighted_integrable hE hp hp' hs hpm (hm i) (hg i))
    (hpm.mul (hm i).norm) hG he hF
  have hgn (y : ℝ) : ‖G y‖ = φ y * ‖M y‖ := by
    rw [show G y = (φ y : ℂ) * M y from rfl, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hp y)]
  simp_rw [hgn] at hint hle
  rw [integral_const_mul] at hle
  have hfac : 2*A = c * 8^(m+1) * Q * P * cost s i lambda k b := by
    unfold A amplitude
    rw [hn, Nat.add_sub_cancel, show (8:ℝ) = 4*2 by norm_num, mul_pow, pow_succ (2:ℝ)]
    ring
  refine ⟨hint, hle.trans_eq ?_⟩
  rw [← hfac]
  unfold energy
  ring

variable {m : ℕ}

/-- Lemma 3.6, (nl:ML2), in squared form. -/
theorem mode_energy (hE : IsCompact E) (hi : i ∉ s) (hl : 0 ≤ lambda)
    (k : ι → ℝ) (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hp : ∀ t, 0 ≤ φ t) (hp' : ∀ t, φ t ≤ P) (hs : ∀ t ∉ E, φ t = 0)
    (hpm : Measurable φ) (hQ : 0 ≤ Q) (hqc : Continuous q) (hq : ∀ t, ‖q t‖ ≤ Q * φ t)
    (hm : ∀ j, Measurable (g j)) (hb : ∀ j, 0 ≤ b j) (hg : ∀ j, ∀ t ∈ E, ‖g j t‖ ≤ b j)
    (hd : ∀ j ∈ s, ∀ t ∈ E, ∀ u ∈ E, ‖g j t - g j u‖ ≤ 2 * |t-u| * b j)
    (hn : Fintype.card ι = m+1) (hn' : s.card + 2 = m+1) :
    let M := fun y => mode (coefficient m α c χ q y) lambda y (fun j _ => g j) k
    Integrable (fun y => (φ y * ‖M y‖)^2) volume ∧
      energy φ M ≤ (c * 8^(m+1) * Q * P * cost s i lambda k b *
        ∫ z, majorant α z ∂strip)^2 * energy φ (g i) := by
  exact coefficient_energy hE hi hl k hc hχ hp hp' hs hpm hQ hqc hq hm hb hg hd
    (majorant_integrable h₀ h₁) (by unfold majorant; fun_prop)
    (majorant_nonneg α) hn (fun y => Eventually.of_forall (near_kernel hn' h₀ h₁ hc hχb q y))

omit [Fintype ι] [DecidableEq ι] in
lemma strip_height : ∀ᵐ z ∂strip, |z.2| ≤ 3 := by
  have h : ∀ᵐ t ∂(volume.restrict (Icc (-3:ℝ) 3)), t ∈ Icc (-3:ℝ) 3 :=
    ae_restrict_mem measurableSet_Icc
  exact Measure.quasiMeasurePreserving_snd.ae (h.mono fun _ ht => abs_le.mpr ht)

/-- The error kernel needs no Lipschitz input for its energy estimate. -/
theorem tail_energy (hE : IsCompact E) (i : ι) (hl : 0 ≤ lambda)
    (k : ι → ℝ) (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hd : 8 ≤ d) (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hzero : ∀ r, |r| ≤ d/2 → χ r = 0)
    (hp : ∀ t, 0 ≤ φ t) (hp' : ∀ t, φ t ≤ P) (hs : ∀ t ∉ E, φ t = 0)
    (hpm : Measurable φ) (hQ : 0 ≤ Q) (hqc : Continuous q) (hq : ∀ t, ‖q t‖ ≤ Q * φ t)
    (hm : ∀ j, Measurable (g j)) (hb : ∀ j, 0 ≤ b j) (hg : ∀ j, ∀ t ∈ E, ‖g j t‖ ≤ b j)
    (hn : Fintype.card ι = m+1) (hm' : 1 ≤ m) :
    let M := fun y => mode (coefficient m α c χ q y) lambda y (fun j _ => g j) k
    Integrable (fun y => (φ y * ‖M y‖)^2) volume ∧
      energy φ M ≤ (c * 8^(m+1) * Q * P * (∏ j ∈ Finset.univ.erase i, b j) *
        (12 * 2^(α+1) / (α+1) * d ^ (-1-α)))^2 * energy φ (g i) := by
  obtain ⟨ht,he⟩ := tail_mass h₀ hd
  have h := coefficient_energy (α := α) hE (Finset.notMem_empty i) hl k hc hχ hp hp' hs hpm
    hQ hqc hq hm hb hg (by simp) ht (tail_measurable α d) (tail_nonneg α hd) hn
    (fun y => strip_height.mono fun z hz => by
      simpa only [Finset.card_empty, pow_zero, mul_one] using
        tail_kernel hm' h₀ h₁ hc hd hχb hzero q y z hz)
  simpa only [cost, Finset.notMem_empty, ite_false, he] using h

omit [DecidableEq ι] in
/-- Sup estimate for any horizontal multiplier supported in the tails. -/
theorem tail_sup (lambda : ℝ) (k : ι → ℝ)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hd : 8 ≤ d) (hχb : ∀ r, |χ r| ≤ 1) (hzero : ∀ r, |r| ≤ d/2 → χ r = 0)
    (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0)
    (hg : ∀ j, ∀ t ∈ E, ‖g j t‖ ≤ b j) (hn : Fintype.card ι = m+1) (hm' : 1 ≤ m)
    {y : ℝ} (hy : y ∈ E) :
    ‖mode (coefficient m α c χ q y) lambda y (fun j _ => g j) k‖ ≤
      c * 8^(m+1) * Q * (∏ j, b j) * (12 * 2^(α+1) / (α+1) * d ^ (-1-α)) := by
  let K := coefficient m α c χ q y
  let C := c * 8^(m+1) * Q * (∏ j, b j)
  obtain ⟨ht,he⟩ := tail_mass h₀ hd
  have hC : 0 ≤ C := by
    have hQ := (norm_nonneg _).trans (hqb y)
    have hb : 0 ≤ ∏ j, b j := Finset.prod_nonneg fun j _ => (norm_nonneg _).trans (hg j y hy)
    unfold C
    positivity
  have h : ∀ᵐ z ∂strip, ‖integrand K lambda 0 y (fun j _ => g j) k z‖ ≤ C * tail α d z := by
    filter_upwards [strip_height] with z hz
    have ht' := tail_nonneg α hd z
    rw [integrand, norm_mul, norm_prod]
    by_cases h : y-z.2 ∈ E
    · have hprod : (∏ j, ‖delta lambda 0 y (fun _ => g j) (k j) z‖) ≤ ∏ j, 2 * b j :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun j _ => delta_free (hg j _ hy) (hg j _ h))
      have hK := (tail_kernel hm' h₀ h₁ hc hd hχb hzero q y z hz).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hqb _) (by positivity)) ht')
      refine (mul_le_mul hK hprod (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
        ((norm_nonneg _).trans hK)).trans_eq ?_
      unfold C
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hn,
        show (8:ℝ) = 4*2 by norm_num, mul_pow]
      ring
    · have hz' : K z = 0 := by simp [K, coefficient, hs _ h]
      rw [hz', norm_zero, zero_mul]
      positivity
  have hres := norm_integral_le_of_norm_le (ht.const_mul C) h
  rw [integral_mode, norm_mul, norm_phase, one_mul, integral_const_mul, he] at hres
  exact hres

variable {ρ : ℝ → ℝ} {l : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem cutoff_bounds (hd : 8 ≤ d) (hr : Measurable ρ)
    (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1) (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1) :
    Measurable (fun r => ρ (r/d)) ∧ (∀ r, |ρ (r/d)| ≤ 1) ∧
    Measurable (fun r => ρ (r/d)-1) ∧ (∀ r, |ρ (r/d)-1| ≤ 1) ∧
      (∀ r, |r| ≤ d/2 → ρ (r/d)-1 = 0) := by
  refine ⟨by fun_prop, fun r => ?_, by fun_prop, fun r => ?_, fun r h => ?_⟩
  · rw [abs_of_nonneg (hrb _).1]
    exact (hrb _).2
  · have h := hrb (r/d)
    apply abs_le.mpr
    constructor <;> linarith [h.1, h.2]
  · have hdp : 0 < d := by linarith
    apply sub_eq_zero.mpr
    apply hrc
    rw [abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
    linarith

/-- Linearity of the absolutely convergent integrals. The regularity
constants l are used only to ensure that both terms separately exist.
They do not enter the bound on the cutoff error. -/
theorem mode_sub (k : ι → ℝ) (hl : 0 ≤ lambda)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hqc : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0)
    (hm : ∀ j, Measurable (g j)) (hg : ∀ j, ∀ t ∈ E, ‖g j t‖ ≤ b j)
    (hd : ∀ j ∈ s, ∀ t ∈ E, ∀ u ∈ E, ‖g j t - g j u‖ ≤ 2 * |t-u| * l j)
    (hn : Fintype.card ι = m+1) (hn' : s.card + 2 = m+1)
    {y : ℝ} (hy : y ∈ E) :
    let M := fun ψ => mode (coefficient m α c ψ q y) lambda y (fun j _ => g j) k
    M χ - M (fun _ => 1) = M (fun r => χ r - 1) := by
  let a := fun (j : ι) (_ : ℝ) => g j
  let B := fun (j : ι) (_ : ℝ) => max (b j) (l j)
  let F := fun ψ => integrand (coefficient m α c ψ q y) lambda 0 y a k
  have ha : Inputs (Measure.dirac 0) s lambda y E a B := by
    refine ⟨hn'.trans hn.symm, hl, hy, fun j => (hm j).comp measurable_snd,
      fun j _ t ht => (hg j t ht).trans (le_max_left ..), ?_,
      fun _ _ => integrable_dirac (by simp), fun _ _ => integrable_dirac (by simp)⟩
    intro j hj _ t ht
    exact (hd j hj _ hy _ ht).trans
      (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity))
  have hi (ψ : ℝ → ℝ) (hψ : Measurable ψ) (hbψ : ∀ r, |ψ r| ≤ 1) :
      Integrable (F ψ) strip := by
    have hK := coefficient_bound m y h₀ h₁ hc hψ hbψ hqc hqb hs
    rw [← hn] at hK
    exact (mode_estimate 0 h₀ h₁ ha hK k).1
  have he (ψ : ℝ → ℝ) : mode (coefficient m α c ψ q y) lambda y a k =
      ∫ z, F ψ z ∂strip := by
    unfold F
    rw [integral_mode]
    simp [phase]
  dsimp only
  rw [he, he, he, ← integral_sub (hi χ hχ hχb) (hi _ measurable_const (fun _ => by simp))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z = 0
  · simp [F, integrand, coefficient, hz]
  · simp only [F, integrand, coefficient, ite_eq_right hz, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring

/-- Lemma 3.6, (nl:Mdsup). Only the suprema enter this estimate. -/
theorem cutoff_sup (k : ι → ℝ) (hl : 0 ≤ lambda)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hqc : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0)
    (hm : ∀ j, Measurable (g j)) (hg : ∀ j, ∀ t ∈ E, ‖g j t‖ ≤ b j)
    (hreg : ∀ j ∈ s, ∀ t ∈ E, ∀ u ∈ E, ‖g j t - g j u‖ ≤ 2 * |t-u| * l j)
    (hn : Fintype.card ι = m+1) (hn' : s.card + 2 = m+1)
    {y : ℝ} (hy : y ∈ E) :
    let M := fun ψ => mode (coefficient m α c ψ q y) lambda y (fun j _ => g j) k
    ‖M (fun r => ρ (r/d)) - M (fun _ => 1)‖ ≤
      c * 8^(m+1) * Q * (∏ j, b j) * (12 * 2^(α+1) / (α+1) * d ^ (-1-α)) := by
  obtain ⟨hχ,hχb,_,he,hz⟩ := cutoff_bounds hd hr hrb hrc
  dsimp only
  rw [mode_sub k hl h₀ h₁ hc hχ hχb hqc hqb hs hm hg hreg hn hn' hy]
  exact tail_sup lambda k h₀ h₁ hc hd he hz hqb hs hg hn (by omega) hy

/-- Lemma 3.6, (nl:MdL2), in squared form with the true difference
of two individually convergent modes on the left. -/
theorem cutoff_energy (hE : IsCompact E) (i : ι) (hl : 0 ≤ lambda)
    (k : ι → ℝ) (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hp : ∀ t, 0 ≤ φ t) (hp' : ∀ t, φ t ≤ P) (hs : ∀ t ∉ E, φ t = 0)
    (hpm : Measurable φ) (hQ : 0 ≤ Q) (hqc : Continuous q) (hq : ∀ t, ‖q t‖ ≤ Q * φ t)
    (hm : ∀ j, Measurable (g j)) (hb : ∀ j, 0 ≤ b j) (hg : ∀ j, ∀ t ∈ E, ‖g j t‖ ≤ b j)
    (hreg : ∀ j ∈ s, ∀ t ∈ E, ∀ u ∈ E, ‖g j t - g j u‖ ≤ 2 * |t-u| * l j)
    (hn : Fintype.card ι = m+1) (hn' : s.card + 2 = m+1) :
    let M := fun ψ y => mode (coefficient m α c ψ q y) lambda y (fun j _ => g j) k
    let D := fun y => M (fun r => ρ (r/d)) y - M (fun _ => 1) y
    Integrable (fun y => (φ y * ‖D y‖)^2) volume ∧
      energy φ D ≤ (c * 8^(m+1) * Q * P * (∏ j ∈ Finset.univ.erase i, b j) *
        (12 * 2^(α+1) / (α+1) * d ^ (-1-α)))^2 * energy φ (g i) := by
  obtain ⟨hχ,hχb,he',he,hz⟩ := cutoff_bounds hd hr hrb hrc
  have hqb : ∀ t, ‖q t‖ ≤ Q*P :=
    fun t => (hq t).trans (mul_le_mul_of_nonneg_left (hp' t) hQ)
  have hqs : ∀ t ∉ E, q t = 0 := fun t ht => by simpa [hs t ht] using hq t
  let M := fun ψ y => mode (coefficient m α c ψ q y) lambda y (fun j _ => g j) k
  let D := fun y => M (fun r => ρ (r/d)) y - M (fun _ => 1) y
  have heq : (fun y => (φ y * ‖D y‖)^2) =
      (fun y => (φ y * ‖M (fun r => ρ (r/d)-1) y‖)^2) := by
    funext y
    by_cases hy : y ∈ E
    · have heq := mode_sub k hl h₀ h₁ hc hχ hχb hqc hqb hqs hm hg hreg hn hn' hy
      rw [show D y = M (fun r => ρ (r/d)-1) y from heq]
    · simp [hs _ hy]
  dsimp only
  unfold energy
  rw [heq]
  exact tail_energy hE i hl k h₀ h₁ hc hd he' he hz hp hp' hs hpm hQ hqc hq
    hm hb hg hn (by omega)

end Product

end Gsqg.Schur
