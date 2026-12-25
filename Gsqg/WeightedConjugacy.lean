module

public import Gsqg.WeightedBlock
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-!
# Scalar and block equations for the frozen strip

The scalar field in §2.1 belongs to W = L²(E,φ²dy). Conjugating the
two-component operator gives an operator on this exact weighted space.
The integral formula below identifies its action, including the sign of
the imaginary unit. All convolutions use Lebesgue measure, with the
source extended by zero off the two branches. No endpoint values are used.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate
namespace Gsqg.WeightedConjugacy

open Weighted WeightedBlock

variable (F : Front) (P : Data)

/-- Forget only the choice of the product norm. -/
def coords : Pair F ≃L[ℂ] H F × H F :=
  WithLp.prodContinuousLinearEquiv 2 ℂ (H F) (H F)

/-- The unnormalized change of variables: P+jQ = jφf. -/
def change : Pair F ≃L[ℂ] W F := by
  have hinj : Function.Injective (energy F) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h := energy_norm_sq F x
    rw [hx,norm_zero] at h
    exact norm_eq_zero.mp (by nlinarith)
  let e := LinearEquiv.ofBijective (energy F) ⟨hinj,energy_onto F⟩
  have he (x : Pair F) : ‖e x‖ = Real.sqrt 2 * ‖x‖ := energy_norm F x
  refine e.toContinuousLinearEquivOfBounds (Real.sqrt 2) (Real.sqrt 2)⁻¹
    (fun x => (he x).le) ?_
  intro f
  rw [← inv_mul_cancel_left₀ (show Real.sqrt 2 ≠ 0 by positivity) ‖e.symm f‖, ← he,
    e.apply_symm_apply]

lemma change_apply (x : Pair F) : change F x = energy F x := rfl

/-- The block operator on the Hilbert pair, with the norm from §2.1. -/
def block : Pair F →L[ℂ] Pair F :=
  (coords F).symm.conjContinuousAlgEquiv (Ablock F P)

/-- The scalar weighted operator. -/
def scalar : W F →L[ℂ] W F :=
  (change F).conjContinuousAlgEquiv (block F P)

lemma block_apply (x : Pair F) :
    block F P x = WithLp.toLp 2 ((-Complex.I * P.κ) • K F P x.snd,
      (-Complex.I * P.κ) • D F P x.fst) := rfl

lemma intertwine (x : Pair F) :
    scalar F P (energy F x) = energy F (block F P x) := by
  simp only [← change_apply, scalar, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]

theorem spectrum_block : spectrum ℂ (block F P) = spectrum ℂ (Ablock F P) :=
  AlgEquiv.spectrum_eq _ _

theorem spectrum_scalar : spectrum ℂ (scalar F P) = spectrum ℂ (Ablock F P) :=
  (AlgEquiv.spectrum_eq (change F).conjContinuousAlgEquiv (block F P)).trans
    (spectrum_block F P)

/-- The factor √2 cancels for every conjugated operator. -/
theorem norm_conjugate (L : Pair F →L[ℂ] Pair F) :
    ‖(change F).conjContinuousAlgEquiv L‖ = ‖L‖ := by
  let T := (change F).conjContinuousAlgEquiv L
  have he (x : Pair F) : ‖T (energy F x)‖ = Real.sqrt 2 * ‖L x‖ := by
    change ‖change F (L ((change F).symm (change F x)))‖ = _
    rw [ContinuousLinearEquiv.symm_apply_apply, change_apply, energy_norm]
  apply le_antisymm
  · apply T.opNorm_le_bound (norm_nonneg _)
    intro f
    obtain ⟨x,rfl⟩ := energy_onto F f
    rw [he, energy_norm, mul_left_comm ‖L‖]
    exact mul_le_mul_of_nonneg_left (L.le_opNorm x) (Real.sqrt_nonneg _)
  · apply L.opNorm_le_bound (norm_nonneg _)
    intro x
    apply (mul_le_mul_iff_right₀ (show 0 < Real.sqrt 2 by positivity)).mp
    rw [← he, mul_left_comm (Real.sqrt 2), ← energy_norm]
    exact T.le_opNorm _

theorem norm_scalar : ‖scalar F P‖ = ‖block F P‖ := norm_conjugate F _

section Transfer

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup J] [NormedSpace ℂ J]

/-- Even the generalized eigenspace equation is unchanged by the choice
of coordinates. -/
theorem transfer_simple (e : E ≃L[ℂ] J) (A : E →L[ℂ] E) (z : ℂ)
    (h : ∃ w : E, w ≠ 0 ∧ A w = z • w ∧
      ∀ (n : ℕ) (y : E), ((A - z • 1) ^ n) y = 0 → ∃ q : ℂ, y = q • w) :
    let T := e.conjContinuousAlgEquiv A
    ∃ w : J, w ≠ 0 ∧ T w = z • w ∧
      ∀ (n : ℕ) (y : J), ((T - z • 1) ^ n) y = 0 → ∃ q : ℂ, y = q • w := by
  intro T
  obtain ⟨w,hw,hw',hg⟩ := h
  refine ⟨e w, fun h₀ => hw (e.injective (h₀.trans (map_zero e).symm)), ?_, ?_⟩
  · simp only [T, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply, hw', map_smul]
  intro n y hy
  obtain ⟨v,rfl⟩ := e.surjective y
  have he : ((A - z • 1)^n) v = 0 := by
    apply e.injective
    have hp : e.conjContinuousAlgEquiv ((A - z • 1)^n) = (T - z • 1)^n := by
      simp [T]
    rw [← hp, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply] at hy
    simpa using hy
  obtain ⟨q,rfl⟩ := hg n v he
  exact ⟨q,map_smul e q w⟩

end Transfer

theorem scalar_algebraic {d c C τ : ℝ} (hs : Unstable F P d c C τ)
    {z : ℝ} (hz : (z : ℂ) ∈ spectrum ℂ (scalar F P)) :
    ∃ w : W F, w ≠ 0 ∧ scalar F P w = (z : ℂ) • w ∧ ∀ (n : ℕ) (y : W F),
      ((scalar F P - (z : ℂ) • 1) ^ n) y = 0 → ∃ q : ℂ, y = q • w := by
  rw [spectrum_scalar] at hz
  exact transfer_simple (change F) (block F P) _
    (transfer_simple (coords F).symm _ _ (hs.algebraic z hz))

section Convolution

variable (G : WeightedBlock.Kernel) (s : ℝ → ℂ)

/-- Planar convolution with the zero extension of the density. -/
def conv (x : ℝ) : ℂ :=
  ∫ y, (G.V (x-y) : ℂ) * (both F).indicator s y

lemma both_measurable : MeasurableSet (both F) :=
  measurableSet_Icc.union (measurableSet_Icc.preimage measurable_neg)

lemma both_compact : IsCompact (both F) := by
  have hn : Neg.neg ⁻¹' plus F = Neg.neg '' plus F := by
    ext x
    simp only [mem_preimage,mem_image]
    exact ⟨fun h => ⟨-x,h,neg_neg _⟩, by rintro ⟨y,hy,rfl⟩; simpa using hy⟩
  have hp : IsCompact (plus F) := isCompact_Icc
  rw [both, hn]
  exact hp.union (hp.image continuous_neg)

lemma convolution_mem (hs : Integrable s (ν F)) (x : ℝ) :
    Integrable (fun y => (G.V (x-y) : ℂ) * s y) (ν F) := by
  have hc : Continuous (fun y => (G.V (x-y) : ℂ)) :=
    Complex.continuous_ofReal.comp (G.cont.comp (continuous_const.sub continuous_id))
  obtain ⟨C,hC⟩ := (both_compact F).exists_bound_of_continuousOn hc.continuousOn
  exact hs.bdd_mul hc.aestronglyMeasurable
    ((ae_restrict_mem (μ := volume) (both_measurable F)).mono fun x hx => hC x hx)

theorem conv_split (hs : Integrable s (ν F)) (x : ℝ) :
    conv F G s x = ∫ y, ((G.V (x-y) : ℂ) * s y + (G.V (x+y) : ℂ) * s (-y)) ∂μ F := by
  have he : conv F G s x = ∫ y, (G.V (x-y) : ℂ) * s y ∂ν F := by
    rw [conv, ν, ← integral_indicator (both_measurable F)]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by by_cases hy : y ∈ both F <;> simp [hy]
  have hi := convolution_mem F G s hs x
  rw [measure_split] at hi
  have h₁ := hi.left_of_add_measure
  have h₂ := hi.right_of_add_measure
  rw [he, measure_split, integral_add_measure h₁ h₂, measurableEmbedding_neg.integral_map]
  rw [measurableEmbedding_neg.integrable_map_iff] at h₂
  simp only [Function.comp_def, sub_neg_eq_add] at h₂ ⊢
  exact (integral_add h₁ h₂).symm

theorem conv_split_neg (hs : Integrable s (ν F)) (x : ℝ) :
    conv F G s (-x) = ∫ y, ((G.V (x+y) : ℂ) * s y + (G.V (x-y) : ℂ) * s (-y)) ∂μ F := by
  rw [conv_split F G _ hs]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only
    rw [show -x-y = -(x+y) by ring, show -x+y = -(x-y) by ring, G.even, G.even]

lemma p_ae : ∀ᵐ y ∂μ F, (p F y : ℂ) = ((F.φ y ^ 2 : ℝ) : ℂ) := by
  filter_upwards [ae_pos F] with y hy
  rw [p, Real.sign_of_pos hy.1, one_mul]

lemma p_integrable : Integrable (fun y => (p F y : ℂ)) (ν F) := by
  rw [measure_split, integrable_add_measure, measurableEmbedding_neg.integrable_map_iff]
  have hi : Integrable (fun y => ((F.φ y ^ 2 : ℝ) : ℂ)) (μ F) :=
    (Complex.continuous_ofReal.comp (F.smooth.continuous.pow 2)).integrableOn_Icc
  constructor
  · exact hi.congr (Filter.EventuallyEq.symm (p_ae F))
  · apply hi.neg.congr
    filter_upwards [p_ae F] with y hy
    rw [Function.comp_apply, Pi.neg_apply, p_odd, Complex.ofReal_neg, hy]

def background (x : ℝ) : ℂ :=
  conv F P.G₀ (fun y => (p F y : ℂ)) x + ((P.B * x : ℝ) : ℂ)

lemma background_pos (x : ℝ) :
    background F P x = ((U F P).value x : ℂ) := by
  rw [background, conv_split _ _ _ (p_integrable F), add_comm]
  change _ = ((P.B*x + average F (M P.G₀ (-1) x) : ℝ) : ℂ)
  rw [Complex.ofReal_add, WeightedBlock.average, ← integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  filter_upwards [p_ae F] with y hy
  rw [p_odd, Complex.ofReal_neg, hy, M]
  push_cast
  ring

lemma background_neg (x : ℝ) :
    background F P (-x) = -((U F P).value x : ℂ) := by
  rw [← background_pos, background, background, conv_split_neg _ _ _ (p_integrable F),
    conv_split _ _ _ (p_integrable F), neg_add, mul_neg, Complex.ofReal_neg, ← integral_neg]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun y => by dsimp only; rw [p_odd, Complex.ofReal_neg]; ring

/-- On the positive branch convolution exhibits T⁺ on P and T⁻ on Q. -/
theorem conv_pos (v : Pair F) {x : ℝ} (hx : x ∈ plus F) :
    conv F P.G (fun y => (p F y : ℂ) * energy F v y) x =
      row F (kernel F P.G 1) v.fst x + row F (kernel F P.G (-1)) v.snd x := by
  rw [conv_split F _ _ (source_mem F (energy F v)), row, row, ← integral_add
    (row_integrable F (kernel F P.G 1) v.fst hx)
    (row_integrable F (kernel F P.G (-1)) v.snd hx)]
  apply integral_congr_ae
  filter_upwards [(energy_source F v).1, (energy_source F v).2] with y h₁ h₂
  simp only [h₁,h₂,kernel,M,mulProfile]
  change _ = (((P.G.V (x-y) + 1 * P.G.V (x+y) : ℝ) : ℂ) * (F.φ y * v.ofLp.1 y)) +
    (((P.G.V (x-y) + -1 * P.G.V (x+y) : ℝ) : ℂ) * (F.φ y * v.ofLp.2 y))
  push_cast
  ring

theorem conv_neg (v : Pair F) {x : ℝ} (hx : x ∈ plus F) :
    conv F P.G (fun y => (p F y : ℂ) * energy F v y) (-x) =
      row F (kernel F P.G 1) v.fst x - row F (kernel F P.G (-1)) v.snd x := by
  rw [conv_split_neg F _ _ (source_mem F (energy F v)), row, row, ← integral_sub
    (row_integrable F (kernel F P.G 1) v.fst hx)
    (row_integrable F (kernel F P.G (-1)) v.snd hx)]
  apply integral_congr_ae
  filter_upwards [(energy_source F v).1, (energy_source F v).2] with y h₁ h₂
  simp only [h₁,h₂,kernel,M,mulProfile]
  change _ = (((P.G.V (x-y) + 1 * P.G.V (x+y) : ℝ) : ℂ) * (F.φ y * v.ofLp.1 y)) -
    (((P.G.V (x-y) + -1 * P.G.V (x+y) : ℝ) : ℂ) * (F.φ y * v.ofLp.2 y))
  push_cast
  ring

end Convolution

lemma component (s : ℝ) (f : H F) :
    ∀ᵐ x ∂μ F, ((-Complex.I * P.κ) • difference F (U F P) (kernel F P.G s) f : H F) x =
      (-Complex.I * P.κ) * ((U F P).value x * f x -
        F.φ x * row F (kernel F P.G s) f x) := by
  let V := U F P
  let A := kernel F P.G s
  filter_upwards [Lp.coeFn_smul (-Complex.I * P.κ) (difference F V A f),
    Lp.coeFn_sub (mult F V f) (operator F A f), mult_ae F V f, operator_ae F A f]
    with x hc hs hm ht
  change ((-Complex.I * P.κ) • difference F V A f : H F) x = _
  rw [hc, Pi.smul_apply, smul_eq_mul]
  change (-Complex.I * P.κ) * (mult F V f - operator F A f) x = _
  rw [hs, Pi.sub_apply, hm, ht]
  rfl

/-- Exact scalar equation on the whole weighted space from §2.1. -/
theorem scalar_ae (f : W F) :
    ∀ᵐ y ∂weighted F, scalar F P f y = Complex.I * P.κ *
      (-background F P y * f y + conv F P.G (fun z => (p F z : ℂ) * f z) y) := by
  obtain ⟨v,rfl⟩ := energy_onto F f
  have h₁ : ∀ᵐ x ∂μ F, (block F P v).fst x =
      (-Complex.I * P.κ) * ((U F P).value x * v.snd x -
        F.φ x * row F (kernel F P.G (-1)) v.snd x) := component F P _ _
  have h₂ : ∀ᵐ x ∂μ F, (block F P v).snd x =
      (-Complex.I * P.κ) * ((U F P).value x * v.fst x -
        F.φ x * row F (kernel F P.G 1) v.fst x) := component F P _ _
  rw [intertwine, ae_weighted, ae_split]
  constructor
  · filter_upwards [(energy_formula F (block F P v)).1, (energy_formula F v).1,
      h₁, h₂, ae_pos F, ae_plus F] with x hg hf ha hb hp hx
    rw [hg, hf, ha, hb, background_pos, conv_pos F P v hx]
    field_simp [Complex.ofReal_ne_zero.mpr hp.2.ne']
    ring
  · filter_upwards [(energy_formula F (block F P v)).2, (energy_formula F v).2,
      h₁, h₂, ae_pos F, ae_plus F] with x hg hf ha hb hp hx
    rw [hg, hf, ha, hb, background_neg, conv_neg F P v hx]
    field_simp [Complex.ofReal_ne_zero.mpr hp.2.ne']
    ring

/-- Equality of weighted classes is exactly equality in the scalar
equation almost everywhere. -/
theorem scalar_iff (f g : W F) :
    g = scalar F P f ↔ ∀ᵐ y ∂weighted F, g y = Complex.I * P.κ *
      (-background F P y * f y + conv F P.G (fun z => (p F z : ℂ) * f z) y) := by
  constructor
  · rintro rfl
    exact scalar_ae F P f
  · intro hg
    apply Lp.ext
    filter_upwards [hg,scalar_ae F P f] with x hx hy using hx.trans hy.symm

end Gsqg.WeightedConjugacy
