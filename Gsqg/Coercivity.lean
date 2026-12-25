module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The low spectrum of an operator coercive on a hyperplane

The arguments of §2, Lemmas 2.3–2.5, in an arbitrary complex Hilbert space.
The combined result is rankOne_spectrum. It takes the projected kernel and
multiplication bounds as inputs, and uses no ambient finite-dimensionality.
The spectral conclusion includes the absence of continuous spectrum below the gap.
We use closed range on a finite-codimension subspace to avoid a Borel spectral
projection. In the two applications the linear functional is first the coefficient
along the profile and then its pullback under the positive square root of K.
-/

noncomputable section
open scoped InnerProductSpace
open InnerProductSpace

namespace Gsqg.Coercivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real quadratic form, with the inner product linear in the second slot. -/
def form (D : E →L[ℂ] E) (x : E) : ℝ := (⟪x, D x⟫_ℂ).re

/-- Lower bound on the hyperplane cut out by one linear functional. -/
def Gap (D : E →L[ℂ] E) (φ : E →L[ℂ] ℂ) (g : ℝ) : Prop :=
  ∀ x, φ x = 0 → g * ‖x‖ ^ 2 ≤ form D x

variable {D U T : E →L[ℂ] E} {φ : E →L[ℂ] ℂ} {g t : ℝ}

/-- The orthogonal projection onto the complement of a unit profile. -/
def cut (u : E) : E →L[ℂ] E := 1 - rankOne ℂ u u

theorem cut_apply (u x : E) : cut u x = x - ⟪u, x⟫_ℂ • u := rfl

theorem cut_perp {u : E} (hu : ‖u‖ = 1) (x : E) : ⟪u, cut u x⟫_ℂ = 0 := by
  simp [cut_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]

theorem inner_cut {u x : E} (hx : ⟪u, x⟫_ℂ = 0) (y : E) :
    ⟪x, cut u y⟫_ℂ = ⟪x, y⟫_ℂ := by
  simp [cut_apply, inner_sub_right, inner_smul_right, inner_eq_zero_symm.mp hx]

theorem cut_contracts {u : E} (hu : ‖u‖ = 1) (x : E) : ‖cut u x‖ ≤ ‖x‖ := by
  by_cases hc : cut u x = 0
  · simp [hc]
  have h := re_inner_le_norm (𝕜 := ℂ) (cut u x) x
  rw [← inner_cut (cut_perp hu x) x, ← norm_sq_eq_re_inner, sq] at h
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hc)).mp h

theorem cut_approx {u : E} (hu : ‖u‖ = 1) (x : E) (a : ℂ) :
    ‖cut u x‖ ≤ ‖x - a • u‖ := by
  have hu' : cut u u = 0 := by simp [cut_apply, inner_self_eq_norm_sq_to_K, hu]
  simpa [hu'] using cut_contracts hu (x - a • u)

/-- The projected remainder estimate from 2.2(ii) gives the first bound in
2.4(ii). There is no restriction on the size of the rank-one part of T. -/
theorem rankOne_gap (u : E) {c B δ : ℝ}
    (hB : 0 ≤ B) (hδ : δ ≤ c) (hc : 0 ≤ c)
    (hU : ∀ x, 4 * c * (1 + B) * ‖x‖ ^ 2 ≤ form U x)
    (hT : ‖cut u ∘L T‖ ≤ δ) :
    Gap (U - T) (innerSL ℂ u) (3 * c * (1 + B)) := by
  intro x hx
  change ⟪u, x⟫_ℂ = 0 at hx
  have hTx : ‖cut u (T x)‖ ≤ δ * ‖x‖ :=
    (cut u ∘L T).le_of_opNorm_le hT x
  have hq : form T x ≤ ‖x‖ * (δ * ‖x‖) := by
    rw [form, ← inner_cut hx]
    exact (re_inner_le_norm (𝕜 := ℂ) x _).trans (mul_le_mul_of_nonneg_left hTx (norm_nonneg x))
  have hδ' : δ ≤ c * (1 + B) := by nlinarith
  rw [show form (U - T) x = form U x - form T x by
    simp [form, inner_sub_right]]
  nlinarith [hU x, mul_le_mul_of_nonneg_right hδ' (sq_nonneg ‖x‖)]

/-- The second estimate of 2.4(ii), using only the oscillation of U and the
projected norm bound on T from 2.2. -/
theorem rankOne_residual {u : E} (hu : ‖u‖ = 1) {a : ℂ} {B δ : ℝ}
    (hB : 0 ≤ B) (hU : ‖U u - a • u‖ ≤ δ * (1 + B)) (hT : ‖cut u ∘L T‖ ≤ δ) :
    ‖cut u ((U - T) u)‖ ≤ 2 * δ * (1 + B) := by
  have hδ := (norm_nonneg _).trans hT
  have hT' : ‖cut u (T u)‖ ≤ δ := by
    simpa [hu] using (cut u ∘L T).le_of_opNorm_le hT u
  rw [show (U - T) u = U u - T u from rfl, map_sub]
  refine (norm_sub_le _ _).trans ?_
  nlinarith [(cut_approx hu (U u) a).trans hU]

theorem form_eigen {v : E} (hv : D v = (t : ℂ) • v) :
    form D v = t * ‖v‖ ^ 2 := by
  rw [form, hv, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
  exact congrArg (t * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm

/-- A nonzero eigenvector below the gap has a nonzero hyperplane coefficient. -/
theorem Gap.coeff_ne (h : Gap D φ g) (ht : t < g) {v : E} (hv : D v = (t : ℂ) • v)
    (hne : v ≠ 0) : φ v ≠ 0 := by
  intro he
  have hh := h v he
  rw [form_eigen hv] at hh
  exact (not_le_of_gt (mul_lt_mul_of_pos_right ht (pow_pos (norm_pos_iff.mpr hne) 2))) hh

/-- In particular the eigenspace is a line. -/
theorem Gap.simple (h : Gap D φ g) (ht : t < g) {v : E}
    (hv : D v = (t : ℂ) • v) (hn : φ v = 1)
    (x : E) (hx : D x = (t : ℂ) • x) : x = φ x • v := by
  apply sub_eq_zero.mp
  by_contra hne
  have hev : D (x - φ x • v) = (t : ℂ) • (x - φ x • v) := by
    rw [map_sub, map_smul, hv, hx, smul_sub, smul_comm (φ x)]
  exact h.coeff_ne ht hev hne (by simp [hn])

/-- Coercivity transfers to the complement of the low mode, as in 2.4(iii).
No lower bound for the angle with the original hyperplane is needed. -/
theorem Gap.orthogonal (h : Gap D φ g) (hs : D.toLinearMap.IsSymmetric)
    (ht : t < g) {v : E} (hv : D v = (t : ℂ) • v) (hn : φ v = 1) :
    Gap D (innerSL ℂ v) g := by
  intro x hx
  change ⟪v, x⟫_ℂ = 0 at hx
  let w := (-φ x) • v
  have hw : D w = (t : ℂ) • w := by
    dsimp only [w]
    rw [map_smul, hv, smul_comm (-φ x)]
  have hwx : ⟪w, x⟫_ℂ = 0 := by simp [w, inner_smul_left, hx]
  have hxw := inner_eq_zero_symm.mp hwx
  have hsum := h (x + w) (by simp [w, hn])
  have h1 : ⟪w, D x⟫_ℂ = 0 := by
    rw [← hs.apply_clm, hw, inner_smul_left, hwx, mul_zero]
  have h2 : ⟪x, D w⟫_ℂ = 0 := by rw [hw, inner_smul_right, hxw, mul_zero]
  have he : form D (x + w) = form D x + form D w := by
    simp [form, inner_add_left, inner_add_right, h1, h2]
  rw [he, form_eigen hw, norm_add_sq (𝕜 := ℂ), hxw, map_zero, mul_zero, add_zero] at hsum
  nlinarith [mul_le_mul_of_nonneg_right ht.le (sq_nonneg ‖w‖)]

/-- Both the inverse-vector and eigenvector error bounds reduce to this estimate.
The only contribution coupling the two components is the projected residual. -/
theorem Gap.transverse {u : E} (hu : ‖u‖ = 1) (h : Gap D (innerSL ℂ u) g)
    {x : E} {z : ℂ} (hx : D x = (t : ℂ) • x + z • u) :
    (g - t) * ‖cut u x‖ ≤ ‖⟪u, x⟫_ℂ‖ * ‖cut u (D u)‖ := by
  let w := cut u x
  let a := ⟪u, x⟫_ℂ
  have hw : ⟪u, w⟫_ℂ = 0 := cut_perp hu x
  have hwu := inner_eq_zero_symm.mp hw
  have hq : form D w = t * ‖w‖ ^ 2 + (⟪w, (-a) • cut u (D u)⟫_ℂ).re := by
    have heq : D w = (t : ℂ) • x + z • u - a • D u := by
      rw [show w = x - a • u from rfl, map_sub, hx, map_smul]
    have hwx : ⟪w, x⟫_ℂ = ⟪w, w⟫_ℂ := (inner_cut hw x).symm
    rw [form, heq, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, inner_cut hw, hwu, hwx,
      mul_zero, add_zero, neg_mul, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re]
    have he : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
    rw [he, sub_eq_add_neg]
  by_cases hw0 : w = 0
  · change (g - t) * ‖w‖ ≤ _
    rw [hw0, norm_zero, mul_zero]
    positivity
  have he := h w hw
  rw [hq] at he
  have hb := re_inner_le_norm (𝕜 := ℂ) w ((-a) • cut u (D u))
  rw [norm_smul, norm_neg] at hb
  change (⟪w, (-a) • cut u (D u)⟫_ℂ).re ≤ _ at hb
  change (g - t) * ‖w‖ ≤ ‖a‖ * ‖cut u (D u)‖
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hw0)).mp
  nlinarith

variable [CompleteSpace E]

/-- Coercivity on the kernel of one functional gives closed range on the whole
space. This also works when the functional is identically zero. -/
theorem Gap.closedRange (h : Gap D φ g) (hg : 0 < g) :
    IsClosed (D.range : Set E) := by
  have : φ.ker.CoFG := Submodule.CoFG.ker φ.toLinearMap
  have : CompleteSpace φ.ker := φ.isClosed_ker.completeSpace_coe
  let A := D.domRestrict φ.ker
  have hanti : AntilipschitzWith (g⁻¹).toNNReal A := by
    refine A.antilipschitz_of_bound ?_
    intro x
    rw [Real.coe_toNNReal _ (inv_pos.mpr hg).le, le_inv_mul_iff₀ hg]
    by_cases hx : x = 0
    · simp [hx]
    have hh := (h x x.property).trans (re_inner_le_norm (𝕜 := ℂ) (x : E) (D x))
    change g * ‖x‖ ^ 2 ≤ ‖x‖ * ‖A x‖ at hh
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hx)).mp
    nlinarith
  apply LinearMap.isClosed_range_of_isClosed_map_of_finiteDimensional_quotient
    (s := φ.ker) (f := D.toLinearMap)
  rw [← LinearMap.range_domRestrict]
  exact hanti.isClosed_range A.uniformContinuous

/-- Every real spectral value below the gap is an eigenvalue. -/
theorem Gap.eigen (h : Gap D φ g) (hs : D.toLinearMap.IsSymmetric)
    (ht : t < g) (hspec : (t : ℂ) ∈ spectrum ℂ D) :
    ∃ v : E, φ v = 1 ∧ D v = (t : ℂ) • v := by
  let A : E →L[ℂ] E := D - (t : ℂ) • 1
  have ha : Gap A φ (g - t) := by
    intro x hx
    have he : form A x = form D x - t * ‖x‖ ^ 2 := by
      rw [form, show A x = D x - (t : ℂ) • x by simp [A],
        inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact congrArg (form D x - t * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    rw [he, sub_mul]
    exact sub_le_sub (h x hx) le_rfl
  have has : A.toLinearMap.IsSymmetric :=
    hs.sub (LinearMap.IsSymmetric.smul (by simp : starRingEnd ℂ (t : ℂ) = t)
      LinearMap.IsSymmetric.one)
  have hk : A.ker ≠ ⊥ := by
    intro hker
    have := (ha.closedRange (sub_pos.mpr ht)).completeSpace_coe
    have hr : A.range = ⊤ := by
      rw [← A.range.orthogonal_orthogonal]
      have horth : A.rangeᗮ = A.ker := has.orthogonal_range
      rw [horth, hker, Submodule.bot_orthogonal_eq_top]
    have hu : IsUnit A := ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hr⟩
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, IsUnit.sub_iff] at hspec
    exact hspec hu
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have he : D x = (t : ℂ) • x := by
    simpa [A, sub_eq_zero] using (show A x = 0 from hx)
  have hp := h.coeff_ne ht he hne
  refine ⟨(φ x)⁻¹ • x, by simp [hp], ?_⟩
  rw [map_smul, he, smul_comm]


/-- Any second spectral value below the gap must equal the first one.
This excludes a second low mode without assuming compactness of the operator. -/
theorem Gap.unique (h : Gap D φ g) (hs : D.toLinearMap.IsSymmetric)
    (ht : t < g) (hspec : (t : ℂ) ∈ spectrum ℂ D)
    {s : ℝ} (hs' : s < g) (hspec' : (s : ℂ) ∈ spectrum ℂ D) : t = s := by
  obtain ⟨v, hn, hv⟩ := h.eigen hs ht hspec
  obtain ⟨w, hm, hw⟩ := h.eigen hs hs' hspec'
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hm
  have hne := (h.orthogonal hs ht hv hn).coeff_ne hs' hw hw0
  change ⟪v, w⟫_ℂ ≠ 0 at hne
  have he := hs.apply_clm v w
  rw [hv, hw, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at he
  exact Complex.ofReal_injective (mul_right_cancel₀ hne he)

omit [CompleteSpace E] in
/-- Transferring the hyperplane estimate under congruence, for H in 2.5(i). -/
theorem Gap.congruence (h : Gap D φ g) (hg : 0 ≤ g)
    {R : E →L[ℂ] E} (hs : R.toLinearMap.IsSymmetric)
    {b : ℝ} (hb : ∀ x, b * ‖x‖ ^ 2 ≤ ‖R x‖ ^ 2) :
    Gap (R ∘L D ∘L R) (φ ∘L R) (g * b) := by
  intro x hx
  change g * b * ‖x‖ ^ 2 ≤ (⟪x, R (D (R x))⟫_ℂ).re
  rw [← hs.apply_clm, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hb x) hg).trans (h _ hx)

/-- A negative test vector forces negative spectrum, by positivity of the
continuous functional calculus on the nonnegative half-line. -/
theorem negative_spectrum (hs : D.toLinearMap.IsSymmetric) {x : E}
    (hx : form D x < 0) : ∃ t : ℝ, t < 0 ∧ (t : ℂ) ∈ spectrum ℂ D := by
  have hn : ¬ 0 ≤ D := fun h =>
    hx.not_ge ((ContinuousLinearMap.nonneg_iff_isPositive.mp h).re_inner_nonneg_right x)
  have ha : IsSelfAdjoint D := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hs
  rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) D ha] at hn
  push Not at hn
  obtain ⟨t, ht, ht'⟩ := hn
  exact ⟨t, ht', spectrum.algebraMap_mem ℂ ht⟩

/-- With one negative test vector there is exactly one point of the spectrum
below the positive gap. It has the sign, simplicity and orthogonal complement
estimate used in Lemma 2.5(i). -/
theorem Gap.unstable (h : Gap D φ g) (hs : D.toLinearMap.IsSymmetric)
    (hg : 0 < g) {x : E} (hx : form D x < 0) :
    ∃ (t : ℝ) (v : E),
      t < 0 ∧ (t : ℂ) ∈ spectrum ℂ D ∧
      (∀ s : ℝ, s < g → (s : ℂ) ∈ spectrum ℂ D → t = s) ∧
      φ v = 1 ∧ D v = (t : ℂ) • v ∧
      (∀ y, D y = (t : ℂ) • y → y = φ y • v) ∧ Gap D (innerSL ℂ v) g := by
  obtain ⟨t, ht, hspec⟩ := negative_spectrum hs hx
  have ht' := ht.trans hg
  obtain ⟨v, hn, hv⟩ := h.eigen hs ht' hspec
  exact ⟨t, v, ht, hspec, fun _ => h.unique hs ht' hspec,
    hn, hv, h.simple ht' hv hn, h.orthogonal hs ht' hv hn⟩

/-- A strictly positive form bound is enough for invertibility on the whole space. -/
theorem unit_of_lower {K : E →L[ℂ] E} {b : ℝ} (hb : 0 < b)
    (hK : ∀ x, b * ‖x‖ ^ 2 ≤ form K x) : IsUnit K := by
  apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map K
    (c := ⟨b, hb.le⟩) hb
  intro x
  change ‖x‖ ^ 2 * b ≤ ‖⟪K x, x⟫_ℂ‖
  rw [mul_comm, norm_inner_symm]
  exact (hK x).trans (Complex.re_le_norm _)

/-- Apply the transverse estimate to K x = u.  In Lemma 2.3(iii), b is a lower
bound for K, g is a lower bound on the orthogonal complement of u and r bounds
the oscillation of the coefficient in K u. -/
theorem inverse_residual {K : E →L[ℂ] E} {u : E} (hu : ‖u‖ = 1)
    {b r : ℝ} (hb : 0 < b) (hg : 0 < g)
    (hK : ∀ x, b * ‖x‖ ^ 2 ≤ form K x)
    (h : Gap K (innerSL ℂ u) g) (hr : ‖cut u (K u)‖ ≤ r) :
    ∃ x, K x = u ∧ ‖x‖ ≤ 1 / b ∧ ‖cut u x‖ ≤ r / (b * g) := by
  obtain ⟨x, hx⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp (unit_of_lower hb hK)).2 u
  have hx' : ‖x‖ ≤ 1 / b := by
    by_cases h0 : x = 0
    · rw [h0, norm_zero]
      positivity
    have ha := (hK x).trans (re_inner_le_norm (𝕜 := ℂ) x (K x))
    rw [hx, hu] at ha
    apply (le_div_iff₀ hb).mpr
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr h0)).mp
    nlinarith
  refine ⟨x, hx, hx', ?_⟩
  have ht : g * ‖cut u x‖ ≤ ‖⟪u, x⟫_ℂ‖ * ‖cut u (K u)‖ := by
    simpa using h.transverse hu (x := x) (z := 1) (t := 0) (by simp [hx])
  have ha : ‖⟪u, x⟫_ℂ‖ ≤ 1 / b :=
    le_trans (norm_inner_le_norm _ _) (by simpa [hu] using hx')
  have hm := ht.trans (mul_le_mul ha hr (norm_nonneg _) (by positivity))
  rw [div_mul_eq_mul_div, one_mul] at hm
  rw [← div_div, le_div_iff₀ hg, mul_comm]
  exact hm

/-- Basic identities for the positive square root used to symmetrize the
system. The lower bound is squared on the norm side. -/
theorem sqrt_data {K : E →L[ℂ] E} {b : ℝ}
    (hK : 0 ≤ K) (hl : ∀ x, b * ‖x‖ ^ 2 ≤ form K x)
    (hs : D.toLinearMap.IsSymmetric) :
    let R := CFC.sqrt K
    let H := R ∘L D ∘L R
    R.toLinearMap.IsSymmetric ∧ (∀ y, K y = R (R y)) ∧
    (∀ y, ‖R y‖ ^ 2 = form K y) ∧ (∀ y, b * ‖y‖ ^ 2 ≤ ‖R y‖ ^ 2) ∧
    H.toLinearMap.IsSymmetric ∧ (∀ y, form H y = form D (R y)) := by
  intro R H
  have hR : R.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (.of_nonneg (CFC.sqrt_nonneg K))
  have hsq : ∀ y, K y = R (R y) :=
    fun y => congrArg (fun f : E →L[ℂ] E => f y) (CFC.sqrt_mul_sqrt_self K hK).symm
  have hnorm : ∀ y, ‖R y‖ ^ 2 = form K y := by
    intro y
    rw [form, hsq y, ← hR.apply_clm, norm_sq_eq_re_inner (𝕜 := ℂ)]
    rfl
  have hrl : ∀ y, b * ‖y‖ ^ 2 ≤ ‖R y‖ ^ 2 :=
    fun y => (hl y).trans_eq (hnorm y).symm
  have hH : H.toLinearMap.IsSymmetric := by
    intro y z
    change ⟪R (D (R y)), z⟫_ℂ = ⟪y, R (D (R z))⟫_ℂ
    rw [hR.apply_clm, hs.apply_clm, hR.apply_clm y]
  have hform : ∀ y, form H y = form D (R y) := by
    intro y
    change (⟪y, R (D (R y))⟫_ℂ).re = (⟪R y, D (R y)⟫_ℂ).re
    rw [hR.apply_clm]
  exact ⟨hR, hsq, hnorm, hrl, hH, hform⟩

/-- The low mode of K^(1/2) D K^(1/2) in 2.5(i), obtained from the two form
bounds and a negative direction of D. The test vector is pulled back through
the positive square root. -/
theorem congruence_unstable {K : E →L[ℂ] E} {b : ℝ}
    (hK : 0 ≤ K) (hb : 0 < b) (hl : ∀ x, b * ‖x‖ ^ 2 ≤ form K x)
    (hs : D.toLinearMap.IsSymmetric) (h : Gap D φ g) (hg : 0 < g)
    {x : E} (hx : form D x < 0) :
    let R := CFC.sqrt K
    let H := R ∘L D ∘L R
    ∃ (t : ℝ) (v : E),
      t < 0 ∧ (t : ℂ) ∈ spectrum ℂ H ∧
      (∀ s : ℝ, s < g * b → (s : ℂ) ∈ spectrum ℂ H → t = s) ∧
      φ (R v) = 1 ∧ H v = (t : ℂ) • v ∧
      (∀ y, H y = (t : ℂ) • y → y = φ (R y) • v) ∧ Gap H (innerSL ℂ v) (g * b) := by
  intro R H
  obtain ⟨hr, hsq, _, hrl, hH, _⟩ := sqrt_data hK hl hs
  obtain ⟨y, hy⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp (unit_of_lower hb hl)).2 x
  have hneg : form H (R y) < 0 := by
    change (⟪R y, R (D (R (R y)))⟫_ℂ).re < 0
    rw [← hr.apply_clm, ← hsq, hy]
    exact hx
  exact (h.congruence hg.le hr hrl).unstable hH (mul_pos hg hb) hneg

/-- The only spectral value below the gap is a lower bound for the whole form. -/
theorem Gap.lower (h : Gap D φ g) (hs : D.toLinearMap.IsSymmetric)
    (ht : t < g) (hspec : (t : ℂ) ∈ spectrum ℂ D) (x : E) :
    t * ‖x‖ ^ 2 ≤ form D x := by
  have ha : IsSelfAdjoint D := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hs
  have hle : algebraMap ℝ (E →L[ℂ] E) t ≤ D := by
    apply (algebraMap_le_iff_le_spectrum ha).2
    intro s hmem
    by_cases hsg : s < g
    · exact le_of_eq (h.unique hs ht hspec hsg (spectrum.algebraMap_mem ℂ hmem))
    · exact ht.le.trans (le_of_not_gt hsg)
  have hp := (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_right x
  rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℂ t (1 : E →L[ℂ] E)] at hp
  change 0 ≤ (⟪x, D x - (t : ℂ) • x⟫_ℂ).re at hp
  rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg] at hp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact hp

/-- Constrained minimizer with coefficient one, constructed by inverting D.
In the unstable case zero is outside the spectrum by the gap lemma.
This avoids choosing an inverse for the compressed operator on a subtype. -/
theorem Gap.minimizer {u : E} (hu : ‖u‖ = 1) (h : Gap D (innerSL ℂ u) g)
    (hs : D.toLinearMap.IsSymmetric) (hg : 0 < g) (hr : ‖cut u (D u)‖ ≤ g)
    (ht : t < 0) (hspec : (t : ℂ) ∈ spectrum ℂ D) :
    ∃ (e : E) (z : ℂ), ⟪u, e⟫_ℂ = 1 ∧ D e = z • u ∧ ‖e‖ ^ 2 ≤ 2 := by
  have hd : IsUnit D := by
    rw [← spectrum.zero_notMem_iff ℂ]
    intro h0
    exact ht.ne (h.unique hs (ht.trans hg) hspec (s := 0) hg (by simpa using h0))
  obtain ⟨x, hx⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hd).2 u
  have ha : ⟪u, x⟫_ℂ ≠ 0 := by
    intro ha0
    have h0 := h x ha0
    rw [form, hx, inner_eq_zero_symm.mp ha0, Complex.zero_re] at h0
    have hne : x ≠ 0 := by
      rintro rfl
      rw [← hx, map_zero, norm_zero] at hu
      exact zero_ne_one hu
    exact (mul_pos hg (pow_pos (norm_pos_iff.mpr hne) 2)).not_ge h0
  let z := (⟪u, x⟫_ℂ)⁻¹
  let e := z • x
  have he : ⟪u, e⟫_ℂ = 1 := by simp [e, z, inner_smul_right, ha]
  have hde : D e = z • u := by rw [show e = z • x from rfl, map_smul, hx]
  refine ⟨e, z, he, hde, ?_⟩
  have hc : ‖cut u e‖ ≤ 1 := by
    have h0 := h.transverse hu (x := e) (z := z) (t := 0) (by simp [hde])
    rw [sub_zero, he, norm_one, one_mul] at h0
    apply (mul_le_mul_iff_right₀ hg).mp
    rw [mul_one]
    exact h0.trans hr
  have he' : e = u + cut u e := by rw [cut_apply, he, one_smul, add_sub_cancel]
  calc
    ‖e‖ ^ 2 = ‖u + cut u e‖ ^ 2 := congrArg (fun x => ‖x‖ ^ 2) he'
    _ ≤ 2 := by
      rw [norm_add_sq (𝕜 := ℂ), cut_perp hu, map_zero, hu]
      nlinarith [norm_nonneg (cut u e)]

/-- The completed-square inequality of 2.5(ii). -/
theorem Gap.completed_square {u : E} (hu : ‖u‖ = 1) (h : Gap D (innerSL ℂ u) g)
    (hs : D.toLinearMap.IsSymmetric) (hg : 0 < g) (hr : ‖cut u (D u)‖ ≤ g)
    (ht : t < 0) (hspec : (t : ℂ) ∈ spectrum ℂ D) (x : E) :
    2 * t * ‖⟪u, x⟫_ℂ‖ ^ 2 ≤ form D x := by
  obtain ⟨e, z, he, hde, hnorm⟩ := h.minimizer hu hs hg hr ht hspec
  let a := ⟪u, x⟫_ℂ
  let w := a • e
  let y := x - w
  have hy : ⟪u, y⟫_ℂ = 0 := by simp [y, w, a, inner_sub_right, inner_smul_right, he]
  have hyw : ⟪y, D w⟫_ℂ = 0 := by
    simp [w, hde, inner_smul_right, inner_eq_zero_symm.mp hy]
  have hwy : ⟪w, D y⟫_ℂ = 0 := by
    rw [← hs.apply_clm, inner_eq_zero_symm.mpr hyw]
  have hsplit : form D x = form D y + form D w := by
    calc
      form D x = form D (y + w) := by rw [show y + w = x from sub_add_cancel x w]
      _ = _ := by simp [form, inner_add_left, inner_add_right, hyw, hwy]
  have hpos := le_trans (mul_nonneg hg.le (sq_nonneg ‖y‖)) (h y hy)
  calc
    2 * t * ‖a‖ ^ 2 = t * (‖a‖ ^ 2 * 2) := by ring
    _ ≤ t * ‖w‖ ^ 2 := by
      rw [show w = a • e from rfl, norm_smul, mul_pow]
      exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)) ht.le
    _ ≤ form D w := h.lower hs (ht.trans hg) hspec w
    _ ≤ form D x := by rw [hsplit]; exact le_add_of_nonneg_left hpos

/-- Quantitative comparison of the negative eigenvalues in 2.5(ii).
Taking b = c ϑ and using the upper bound on the profile energy from 2.3(iii)
gives c |m| ϑ ≤ τ² ≤ C |m| ϑ with t = -τ². -/
theorem growth_bounds {K : E →L[ℂ] E} {b m : ℝ} {u : E}
    (hK : 0 ≤ K) (hb : 0 < b) (hl : ∀ x, b * ‖x‖ ^ 2 ≤ form K x)
    (hu : ‖u‖ = 1) (hs : D.toLinearMap.IsSymmetric)
    (h : Gap D (innerSL ℂ u) g) (hg : 0 < g) (hr : ‖cut u (D u)‖ ≤ g)
    (hm : m < 0) (hms : (m : ℂ) ∈ spectrum ℂ D)
    (ht : t < 0) (hts : (t : ℂ) ∈ spectrum ℂ (CFC.sqrt K ∘L D ∘L CFC.sqrt K)) :
    b * (-m) ≤ -t ∧ -t ≤ 2 * form K u * (-m) := by
  let R := CFC.sqrt K
  let H := R ∘L D ∘L R
  obtain ⟨hR, hsq, hnorm, hrl, hH, hform⟩ := sqrt_data hK hl hs
  have hgap : Gap H (innerSL ℂ u ∘L R) (g * b) := h.congruence hg.le hR hrl
  have ht' := ht.trans (mul_pos hg hb)
  constructor
  · obtain ⟨v, hnv, hv⟩ := h.eigen hs (hm.trans hg) hms
    obtain ⟨z, hz⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp (unit_of_lower hb hl)).2 v
    let y := R z
    have hy : R y = v := (hsq z).symm.trans hz
    have hy0 : y ≠ 0 := by
      intro h0
      rw [← hy, h0, map_zero, map_zero] at hnv
      exact zero_ne_one hnv
    have hy' := hgap.lower hH ht' hts y
    rw [hform, hy, form_eigen hv, ← hy] at hy'
    have hb' := hy'.trans (mul_le_mul_of_nonpos_left (hrl y) hm.le)
    have hx : t ≤ m * b := by
      rw [← mul_assoc] at hb'
      exact (mul_le_mul_iff_left₀ (pow_pos (norm_pos_iff.mpr hy0) 2)).mp hb'
    linarith
  · obtain ⟨v, hnv, hv⟩ := hgap.eigen hH ht' hts
    have hv0 : v ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hnv
      exact zero_ne_one hnv
    have hu' := norm_inner_le_norm (𝕜 := ℂ) (R u) v
    have hu'' : ‖⟪u, R v⟫_ℂ‖ ^ 2 ≤ form K u * ‖v‖ ^ 2 := by
      rw [← hR.apply_clm, ← hnorm, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hu' _
    have hh := (mul_le_mul_of_nonpos_left hu'' (by linarith : 2 * m ≤ 0)).trans
      (h.completed_square hu hs hg hr hm hms (R v))
    rw [← hform, form_eigen hv, ← mul_assoc] at hh
    have hx := (mul_le_mul_iff_left₀ (pow_pos (norm_pos_iff.mpr hv0) 2)).mp hh
    linarith

section Block

open ContinuousLinearMap

/-- The frozen generator on a pair of fields. The product norm is immaterial
for invertibility since the product topology agrees with the Hilbert topology. -/
def generator (K D : E →L[ℂ] E) (c : ℂ) : E × E →L[ℂ] E × E :=
  (c • (K ∘L snd ℂ E E)).prod (c • (D ∘L fst ℂ E E))

omit [CompleteSpace E] in
theorem generator_apply (K D : E →L[ℂ] E) (c : ℂ) (x : E × E) :
    generator K D c x = (c • K x.2, c • D x.1) := rfl

omit [CompleteSpace E] in
/-- The symmetry (P,Q) ↦ (P,-Q) conjugates the block generator to its negative. -/
theorem generator_neg_spectrum (K D : E →L[ℂ] E) (c : ℂ) :
    spectrum ℂ (-generator K D c) = spectrum ℂ (generator K D c) := by
  let J : E × E →L[ℂ] E × E := (1 : E →L[ℂ] E).prodMap (-1 : E →L[ℂ] E)
  have he : J * J = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext
    · rfl
    · change - -x.2 = x.2
      exact neg_neg _
  let j : (E × E →L[ℂ] E × E)ˣ := ⟨J, J, he, he⟩
  have hc : -generator K D c = (j : E × E →L[ℂ] E × E) * generator K D c * j⁻¹ := by
    apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext
    · change -(c • K x.2) = c • K (-x.2)
      rw [map_neg, smul_neg]
    · rfl
  rw [hc, spectrum.units_conjugate]

omit [CompleteSpace E] in
/-- Squaring the spectral variable loses no information on this block system. -/
theorem generator_square_mem (K D : E →L[ℂ] E) (c z : ℂ) :
    z ∈ spectrum ℂ (generator K D c) ↔ z ^ 2 ∈ spectrum ℂ (generator K D c ^ 2) := by
  let A := generator K D c
  let zz := algebraMap ℂ (E × E →L[ℂ] E × E) z
  have hc : Commute zz A := Algebra.commutes _ _
  have hcomm : Commute (zz + A) (zz - A) :=
    ((Commute.refl zz).add_left hc.symm).sub_right (hc.add_left (Commute.refl A))
  have he : ¬IsUnit (zz + A) ↔ ¬IsUnit (zz - A) := by
    change ¬IsUnit (zz + generator K D c) ↔ ¬IsUnit (zz - generator K D c)
    rw [← sub_neg_eq_add]
    exact (spectrum.mem_iff (R := ℂ) (r := z) (a := -generator K D c)).symm.trans
      ((Set.ext_iff.mp (generator_neg_spectrum K D c) z).trans spectrum.mem_iff)
  rw [spectrum.mem_iff, spectrum.mem_iff, map_pow, hc.sq_sub_sq, hcomm.isUnit_mul_iff,
    not_and_or, he, or_self]

theorem prod_spectrum (K D : E →L[ℂ] E) (z : ℂ) :
    z ∈ spectrum ℂ (K.prodMap D) ↔ z ∈ spectrum ℂ K ∨ z ∈ spectrum ℂ D := by
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_bijective]
  change ¬Function.Bijective (Prod.map (⇑(z • 1 - K)) (⇑(z • 1 - D))) ↔ _
  rw [Prod.map_bijective, not_and_or]

/-- Spectrum of the block system reduced to that of the self-adjoint operator.
The scalar c can be any nonzero complex number. -/
theorem generator_spectrum {K : E →L[ℂ] E} (D : E →L[ℂ] E)
    (hK : 0 ≤ K) (hk : IsUnit K) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    z ∈ spectrum ℂ (generator K D c) ↔
      z ^ 2 / c ^ 2 ∈ spectrum ℂ (CFC.sqrt K ∘L D ∘L CFC.sqrt K) := by
  have hsq : generator K D c ^ 2 = (c ^ 2 • (K * D)).prodMap (c ^ 2 • (D * K)) := by
    rw [pow_two]
    apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext
    · change c • K (c • D x.1) = c ^ 2 • K (D x.1)
      rw [map_smul, smul_smul, pow_two]
    · change c • D (c • K x.2) = c ^ 2 • D (K x.2)
      rw [map_smul, smul_smul, pow_two]
  have hmul (L : E →L[ℂ] E) : z ^ 2 ∈ spectrum ℂ (c ^ 2 • L) ↔
      z ^ 2 / c ^ 2 ∈ spectrum ℂ L := by
    have hn := pow_ne_zero 2 hc
    have h := spectrum.smul_mem_smul_iff (a := L) (s := z ^ 2 / c ^ 2) (r := Units.mk0 _ hn)
    change c ^ 2 * (z ^ 2 / c ^ 2) ∈ spectrum ℂ (c ^ 2 • L) ↔ _ at h
    rwa [mul_div_cancel₀ _ hn] at h
  have hroot := CFC.sqrt_mul_sqrt_self K hK
  have hu : IsUnit (CFC.sqrt K) := isUnit_mul_self_iff.mp (hroot.symm ▸ hk)
  let r := hu.unit
  let H := CFC.sqrt K ∘L D ∘L CFC.sqrt K
  have hk' : (r : E →L[ℂ] E) * r = K := hroot
  have heq : H = (r : E →L[ℂ] E) * D * r := rfl
  have h1 : spectrum ℂ (K * D) = spectrum ℂ H := by
    have hh : K * D = (r : E →L[ℂ] E) * H * r⁻¹ := by
      rw [heq, ← mul_assoc, ← mul_assoc, hk', mul_assoc (K * D), Units.mul_inv, mul_one]
    rw [hh, spectrum.units_conjugate]
  have h2 : spectrum ℂ (D * K) = spectrum ℂ H := by
    have hh : D * K = (↑r⁻¹ : E →L[ℂ] E) * H * r := by
      rw [heq, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, hk']
    rw [hh, spectrum.units_conjugate']
  rw [generator_square_mem, hsq, prod_spectrum, hmul, hmul, h1, h2, or_self]


/-- The resolvent reduction for the frozen generator with c = -iκ. -/
theorem frozen_spectrum {K : E →L[ℂ] E} (D : E →L[ℂ] E)
    (hK : 0 ≤ K) (hk : IsUnit K) {κ : ℝ} (hκ : 0 < κ) (z : ℂ) :
    z ∈ spectrum ℂ (generator K D (-Complex.I * κ)) ↔
      -(z / (κ : ℂ)) ^ 2 ∈ spectrum ℂ (CFC.sqrt K ∘L D ∘L CFC.sqrt K) := by
  have hn : (-Complex.I * κ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hκ.ne')
  rw [generator_spectrum D hK hk hn, mul_pow, neg_sq, Complex.I_sq, neg_one_mul, div_neg, div_pow]

/-- The two real points of the block spectrum in 2.5(i). -/
theorem frozen_real_spectrum {K : E →L[ℂ] E} (D : E →L[ℂ] E)
    (hK : 0 ≤ K) (hk : IsUnit K) {κ τ : ℝ} (hκ : 0 < κ)
    (hg : 0 < g)
    (hmode : ((-τ ^ 2 : ℝ) : ℂ) ∈ spectrum ℂ (CFC.sqrt K ∘L D ∘L CFC.sqrt K))
    (huniq : ∀ s : ℝ, s < g → (s : ℂ) ∈ spectrum ℂ (CFC.sqrt K ∘L D ∘L CFC.sqrt K) →
      -τ ^ 2 = s)
    (z : ℝ) : (z : ℂ) ∈ spectrum ℂ (generator K D (-Complex.I * κ)) ↔
      z = κ * τ ∨ z = -(κ * τ) := by
  rw [frozen_spectrum D hK hk hκ, ← Complex.ofReal_div, ← Complex.ofReal_pow,
    ← Complex.ofReal_neg]
  constructor
  · intro hz
    have he := huniq (-(z / κ) ^ 2) ((neg_nonpos.mpr (sq_nonneg _)).trans_lt hg) hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (neg_injective he.symm) with h | h
    · left
      rw [mul_comm]
      exact (div_eq_iff hκ.ne').mp h
    · right
      rw [mul_comm, ← neg_mul]
      exact (div_eq_iff hκ.ne').mp h
  · rintro (rfl | rfl)
    · rwa [mul_div_cancel_left₀ _ hκ.ne']
    · rwa [neg_div, mul_div_cancel_left₀ _ hκ.ne', neg_sq]

omit [CompleteSpace E] in
/-- Algebraic simplicity as a statement about all powers of the shifted operator.
The generator eigenvalue z is nonzero, and the corresponding spectral value of
the symmetrized operator is the real number t. -/
theorem generator_simple {K R : E →L[ℂ] E} (D : E →L[ℂ] E)
    (hR : Function.Bijective R) (hsq : ∀ y, K y = R (R y))
    (hs : (R ∘L D ∘L R).toLinearMap.IsSymmetric)
    {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0)
    (he : z ^ 2 = c ^ 2 * (t : ℂ))
    {v : E} (hvn : v ≠ 0) (hv : R (D (R v)) = (t : ℂ) • v)
    (hline : ∀ x, R (D (R x)) = (t : ℂ) • x → ∃ a : ℂ, x = a • v) :
    let A := generator K D c
    ∃ w : E × E, w ≠ 0 ∧ A w = z • w ∧
      ∀ (n : ℕ) (y : E × E), ((A - z • 1) ^ n) y = 0 → ∃ a : ℂ, y = a • w := by
  intro A
  let H := R ∘L D ∘L R
  let B : E × E →L[ℂ] E × E := A - z • 1
  let L := R ∘L snd ℂ E E
  have hsqA (x : E × E) : L (A (A x)) = c ^ 2 • H (L x) := by
    change R (c • D (c • K x.2)) = c ^ 2 • R (D (R (R x.2)))
    rw [hsq, map_smul, map_smul, map_smul, smul_smul, pow_two]
  have heig (x : E × E) (hx : A x = z • x) : H (L x) = (t : ℂ) • L x := by
    have hh := hsqA x
    rw [hx, map_smul, hx, map_smul, map_smul, smul_smul, ← pow_two, he, mul_smul] at hh
    exact (smul_right_injective _ (pow_ne_zero 2 hc)) hh.symm
  have hzero (x : E × E) (hx : A x = z • x) (hl : L x = 0) : x = 0 := by
    have hq : x.2 = 0 := hR.1 (show R x.2 = R 0 from hl.trans (map_zero R).symm)
    have hp : c • K x.2 = z • x.1 := congrArg Prod.fst hx
    rw [hq, map_zero, smul_zero] at hp
    exact Prod.ext ((smul_eq_zero.mp hp.symm).resolve_left hz) hq
  have hb (x : E × E) : B x = 0 ↔ A x = z • x := by
    change A x - z • x = 0 ↔ _
    exact sub_eq_zero
  have hgen (y : E × E) (hy : B (B y) = 0) : B y = 0 := by
    let x := B y
    have hx : A x = z • x := (hb (B y)).mp hy
    apply hzero x hx
    have hA : A (A y) = z • x + (z • x + z ^ 2 • y) := by
      have hi : A y = x + z • y := (sub_eq_iff_eq_add).mp (show A y - z • y = x from rfl)
      calc
        A (A y) = A (x + z • y) := congrArg A hi
        _ = _ := by rw [map_add, hx, map_smul, hi, smul_add, smul_smul, pow_two]
    have hp : ⟪L x, H (L y)⟫_ℂ = (t : ℂ) * ⟪L x, L y⟫_ℂ := by
      rw [← hs.apply_clm, heig x hx, inner_smul_left, Complex.conj_ofReal]
    have hi := congrArg (fun p : E => ⟪L x, p⟫_ℂ) (hsqA y)
    rw [hA, map_add, map_add, map_smul, map_smul, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right, hp, he, mul_assoc] at hi
    have hzz : z * ⟪L x, L x⟫_ℂ + z * ⟪L x, L x⟫_ℂ = 0 := by
      rw [← add_assoc] at hi
      exact add_right_cancel (hi.trans (zero_add _).symm)
    have hzero' := (mul_eq_zero.mp (show (2 : ℂ) * (z * ⟪L x, L x⟫_ℂ) = 0 by
      rw [two_mul, hzz])).resolve_left two_ne_zero
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp hzero').resolve_left hz)
  obtain ⟨q, hq⟩ := hR.2 v
  let w : E × E := ((c / z) • K q, q)
  have hwv : L w = v := hq
  have hw0 : w ≠ 0 := by
    intro hh
    rw [hh, map_zero] at hwv
    exact hvn hwv.symm
  have hq' : D (K q) = (t : ℂ) • q := by
    apply hR.1
    rw [map_smul, hsq, hq]
    exact hv
  have hw : A w = z • w := by
    apply Prod.ext
    · change c • K q = z • (c / z) • K q
      rw [smul_smul, mul_div_cancel₀ _ hz]
    · change c • D ((c / z) • K q) = z • q
      rw [map_smul, hq', smul_smul, smul_smul]
      have hcoeff : c * (c / z * (t : ℂ)) = z := by
        rw [div_mul_eq_mul_div, ← mul_div_assoc, ← mul_assoc, ← pow_two, ← he, pow_two,
          mul_div_cancel_right₀ _ hz]
      rw [mul_assoc, hcoeff]
  have hker (n : ℕ) (y : E × E) (hy : (B ^ n) y = 0) : B y = 0 := by
    induction n generalizing y with
    | zero =>
      rw [pow_zero, one_apply_eq_self] at hy
      rw [hy, map_zero]
    | succ n ih =>
      rw [pow_succ] at hy
      exact hgen y (ih (B y) hy)
  refine ⟨w, hw0, hw, ?_⟩
  intro n y hy
  have hy' := (hb y).mp (hker n y hy)
  obtain ⟨a, ha⟩ := hline (L y) (heig y hy')
  refine ⟨a, sub_eq_zero.mp (hzero (y - a • w) ?_ ?_)⟩
  · rw [map_sub, map_smul, hw, hy', smul_sub, smul_comm a]
  · rw [map_sub, map_smul, hwv, ha, sub_self]

/-- Instantiation of algebraic simplicity at either nonzero real branch of
the frozen spectrum. -/
theorem frozen_simple {K : E →L[ℂ] E} {b : ℝ}
    (hK : 0 ≤ K) (hb : 0 < b) (hl : ∀ x, b * ‖x‖ ^ 2 ≤ form K x)
    (hs : D.toLinearMap.IsSymmetric) (h : Gap D φ g) (hg : 0 < g)
    {κ z : ℝ} (hκ : 0 < κ) (hz : z ≠ 0)
    (hzs : (z : ℂ) ∈ spectrum ℂ (generator K D (-Complex.I * κ))) :
    let A := generator K D (-Complex.I * κ)
    ∃ w : E × E, w ≠ 0 ∧ A w = (z : ℂ) • w ∧
      ∀ (n : ℕ) (y : E × E), ((A - (z : ℂ) • 1) ^ n) y = 0 → ∃ a : ℂ, y = a • w := by
  let R := CFC.sqrt K
  let H := R ∘L D ∘L R
  let s := -(z / κ) ^ 2
  obtain ⟨hR, hsq, _, hrl, hH, _⟩ := sqrt_data hK hl hs
  have hroot := CFC.sqrt_mul_sqrt_self K hK
  have hgap : Gap H (φ ∘L R) (g * b) := h.congruence hg.le hR hrl
  have hs' : s < g * b := (neg_nonpos.mpr (sq_nonneg _)).trans_lt (mul_pos hg hb)
  have hku := unit_of_lower hb hl
  have hru : IsUnit R := isUnit_mul_self_iff.mp (hroot.symm ▸ hku)
  rw [frozen_spectrum D hK hku hκ, ← Complex.ofReal_div, ← Complex.ofReal_pow,
    ← Complex.ofReal_neg] at hzs
  obtain ⟨v, hn, hv⟩ := hgap.eigen hH hs' hzs
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hn
    exact zero_ne_one hn
  have hc : (-Complex.I * κ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hκ.ne')
  have he : (z : ℂ) ^ 2 = (-Complex.I * κ) ^ 2 * (s : ℂ) := by
    rw [mul_pow, neg_sq, Complex.I_sq, neg_one_mul, show s = -(z / κ) ^ 2 from rfl,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_div, div_pow, neg_mul_neg,
      mul_div_cancel₀ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hκ.ne'))]
  exact generator_simple D (isUnit_iff_bijective.mp hru) hsq hH hc
    (Complex.ofReal_ne_zero.mpr hz) he hv0 hv (fun x hx => ⟨_, hgap.simple hs' hv hn x hx⟩)

omit [CompleteSpace E] in
theorem scaled_roots {κ z a : ℂ} (hk : κ ≠ 0) :
    (z / κ) ^ 2 = a ^ 2 ↔ z = κ * a ∨ z = -(κ * a) := by
  rw [sq_eq_sq_iff_eq_or_eq_neg, div_eq_iff hk, div_eq_iff hk, neg_mul, mul_comm a]

/-- The full set equality of 2.5(i) in pointwise form, including imaginary
spectral points whether or not they are eigenvalues. -/
theorem frozen_full_spectrum {K : E →L[ℂ] E} (D : E →L[ℂ] E)
    (hK : 0 ≤ K) (hk : IsUnit K) (hs : D.toLinearMap.IsSymmetric)
    {κ τ : ℝ} (hκ : 0 < κ) (hg : 0 < g)
    (hmode : ((-τ ^ 2 : ℝ) : ℂ) ∈ spectrum ℂ (CFC.sqrt K ∘L D ∘L CFC.sqrt K))
    (huniq : ∀ s : ℝ, s < g → (s : ℂ) ∈ spectrum ℂ (CFC.sqrt K ∘L D ∘L CFC.sqrt K) →
      -τ ^ 2 = s)
    (z : ℂ) :
    z ∈ spectrum ℂ (generator K D (-Complex.I * κ)) ↔
      (z = κ * (τ : ℂ) ∨ z = -(κ * (τ : ℂ))) ∨
      ∃ s : ℝ, 0 < s ∧ (s : ℂ) ∈ spectrum ℂ (CFC.sqrt K ∘L D ∘L CFC.sqrt K) ∧
        (z = (κ : ℂ) * (Complex.I * Real.sqrt s) ∨
         z = -((κ : ℂ) * (Complex.I * Real.sqrt s))) := by
  let R := CFC.sqrt K
  let H := R ∘L D ∘L R
  have hR : R.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (.of_nonneg (CFC.sqrt_nonneg K))
  have hH : IsSelfAdjoint H := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro y z
    change ⟪R (D (R y)), z⟫_ℂ = ⟪y, R (D (R z))⟫_ℂ
    rw [hR.apply_clm, hs.apply_clm, hR.apply_clm y]
  have hκ0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hsqrt (s : ℝ) (hpos : 0 < s) : (Complex.I * (Real.sqrt s : ℂ)) ^ 2 = -(s : ℂ) := by
    rw [mul_pow, Complex.I_sq, neg_one_mul, ← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
  rw [frozen_spectrum D hK hk hκ]
  change (-(z / (κ : ℂ)) ^ 2 ∈ spectrum ℂ H) ↔ _
  constructor
  · intro hz
    have him : -(z / (κ : ℂ)) ^ 2 ∈ algebraMap ℝ ℂ '' spectrum ℝ H := by
      rw [hH.spectrumRestricts.algebraMap_image]
      exact hz
    obtain ⟨s, _, he⟩ := him
    change (s : ℂ) = -(z / (κ : ℂ)) ^ 2 at he
    have hmem : (s : ℂ) ∈ spectrum ℂ H := he.symm ▸ hz
    by_cases hpos : 0 < s
    · refine Or.inr ⟨s, hpos, hmem, (scaled_roots hκ0).mp ?_⟩
      rw [hsqrt s hpos, he, neg_neg]
    · left
      have hval := huniq s ((le_of_not_gt hpos).trans_lt hg) hmem
      rw [← hval, Complex.ofReal_neg, Complex.ofReal_pow] at he
      exact (scaled_roots hκ0).mp (neg_injective he.symm)
  · rintro (ha | ⟨s, hpos, hmem, ha⟩)
    · rw [(scaled_roots hκ0).mpr ha, ← Complex.ofReal_pow, ← Complex.ofReal_neg]
      exact hmode
    · rw [(scaled_roots hκ0).mpr ha, hsqrt s hpos, neg_neg]
      exact hmem

/-- Lemma 2.5(i)–(ii), abstract operator form. The hypotheses are the profile
normalization and the estimates on U, the projected integral operator T and K.
The unstable regime uses the actual infimum of the real spectrum of U - T.
No eigenvalue, projection or eigenvector of either operator is assumed. -/
theorem rankOne_spectrum {K : E →L[ℂ] E} {u : E} {a : ℂ} {κ b c B δ : ℝ}
    (hκ : 0 < κ) (hu : ‖u‖ = 1) (hB : 0 ≤ B) (hc : 0 < c) (hδ : δ ≤ c)
    (hU : ∀ x, 4 * c * (1 + B) * ‖x‖ ^ 2 ≤ form U x)
    (hUu : ‖U u - a • u‖ ≤ δ * (1 + B)) (hT : ‖cut u ∘L T‖ ≤ δ)
    (hK : 0 ≤ K) (hb : 0 < b) (hl : ∀ x, b * ‖x‖ ^ 2 ≤ form K x)
    (hs : (U - T).toLinearMap.IsSymmetric)
    (hm : sInf (spectrum ℝ (U - T)) < 0) :
    let D := U - T
    let m := sInf (spectrum ℝ D)
    let R := CFC.sqrt K
    let H := R ∘L D ∘L R
    let A := generator K D (-Complex.I * κ)
    let gap := 3 * c * (1 + B) * b
    ∃ τ : ℝ, 0 < τ ∧
      (∀ s : ℝ, s < gap → ((s : ℂ) ∈ spectrum ℂ H ↔ s = -τ ^ 2)) ∧
      (∃ v : E, v ≠ 0 ∧ H v = ((-τ ^ 2 : ℝ) : ℂ) • v ∧
        (∀ y, H y = ((-τ ^ 2 : ℝ) : ℂ) • y → ∃ q : ℂ, y = q • v) ∧
        Gap H (innerSL ℂ v) gap) ∧
      (∀ z : ℂ, z ∈ spectrum ℂ A ↔
        (z = κ * (τ : ℂ) ∨ z = -(κ * (τ : ℂ))) ∨
        ∃ s : ℝ, 0 < s ∧ (s : ℂ) ∈ spectrum ℂ H ∧
          (z = (κ : ℂ) * (Complex.I * Real.sqrt s) ∨
           z = -((κ : ℂ) * (Complex.I * Real.sqrt s)))) ∧
      (∀ z : ℝ, (z : ℂ) ∈ spectrum ℂ A ↔ z = κ * τ ∨ z = -(κ * τ)) ∧
      (∀ z : ℝ, (z : ℂ) ∈ spectrum ℂ A →
        ∃ w : E × E, w ≠ 0 ∧ A w = (z : ℂ) • w ∧
          ∀ (n : ℕ) (y : E × E), ((A - (z : ℂ) • 1) ^ n) y = 0 → ∃ q : ℂ, y = q • w) ∧
      b * |m| ≤ τ ^ 2 ∧ τ ^ 2 ≤ 2 * form K u * |m| := by
  intro D m R H A gap
  let g := 3 * c * (1 + B)
  have hg : 0 < g := by unfold g; positivity
  have hgap : Gap D (innerSL ℂ u) g := rankOne_gap u hB hδ hc.le hU hT
  have hr : ‖cut u (D u)‖ ≤ g := by
    apply (rankOne_residual hu hB hUu hT).trans
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hnon : (spectrum ℝ D).Nonempty := by
    by_contra h
    change sInf (spectrum ℝ D) < 0 at hm
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty] at hm
    exact lt_irrefl _ hm
  have hms : (m : ℂ) ∈ spectrum ℂ D :=
    spectrum.algebraMap_mem ℂ ((spectrum.isCompact ℝ D).sInf_mem hnon)
  obtain ⟨x, hnx, hx⟩ := hgap.eigen hs (hm.trans hg) hms
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hnx
    exact zero_ne_one hnx
  have hneg : form D x < 0 := by
    rw [form_eigen hx]
    exact mul_neg_of_neg_of_pos hm (pow_pos (norm_pos_iff.mpr hx0) 2)
  obtain ⟨t, v, ht, hts, huni, hnv, hv, hvec, horth⟩ :=
    congruence_unstable hK hb hl hs hgap hg hneg
  let τ := Real.sqrt (-t)
  have hτ : 0 < τ := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have hτ2 : τ ^ 2 = -t := Real.sq_sqrt (neg_pos.mpr ht).le
  have he : -τ ^ 2 = t := by rw [hτ2, neg_neg]
  have hmode : ((-τ ^ 2 : ℝ) : ℂ) ∈ spectrum ℂ H := he.symm ▸ hts
  have hu' : ∀ s : ℝ, s < gap → (s : ℂ) ∈ spectrum ℂ H → -τ ^ 2 = s :=
    fun s hsg hp => he.trans (huni s hsg hp)
  have hk := unit_of_lower hb hl
  have hreal := frozen_real_spectrum D hK hk hκ (mul_pos hg hb) hmode hu'
  refine ⟨τ, hτ, ?_, ?_, frozen_full_spectrum D hK hk hs hκ (mul_pos hg hb) hmode hu',
    hreal, ?_, ?_⟩
  · intro s hs'
    exact ⟨fun hp => (hu' s hs' hp).symm, fun hst => hst.symm ▸ hmode⟩
  · rw [he]
    refine ⟨v, ?_, hv, fun y hy => ⟨_, hvec y hy⟩, horth⟩
    intro hv0
    simp [hv0] at hnv
  · intro z hzs
    have hz : z ≠ 0 := by
      rcases (hreal z).mp hzs with h | h
      · exact h.symm ▸ (mul_pos hκ hτ).ne'
      · exact h.symm ▸ neg_ne_zero.mpr (mul_pos hκ hτ).ne'
    exact frozen_simple hK hb hl hs hgap hg hκ hz hzs
  · rw [hτ2, abs_of_neg hm]
    exact growth_bounds hK hb hl hu hs hgap hg hr hm hms ht hts

end Block
section Complement

omit [CompleteSpace E]

/-- A vector normal to η is controlled by any translation along ξ, provided
ξ is not normal to η. This estimates the oblique projection in 2.5(iv). -/
theorem oblique_bound {x ξ η : E} (hx : ⟪η, x⟫_ℂ = 0)
    (hne : ⟪η, ξ⟫_ℂ ≠ 0) (a : ℂ) :
    ‖x‖ ≤ (1 + ‖η‖ * ‖ξ‖ / ‖⟪η, ξ⟫_ℂ‖) * ‖x - a • ξ‖ := by
  let y := x - a • ξ
  have ha : ‖a‖ * ‖⟪η, ξ⟫_ℂ‖ ≤ ‖η‖ * ‖y‖ := by
    have hh : ⟪η, y⟫_ℂ = -(a * ⟪η, ξ⟫_ℂ) := by
      rw [show y = x - a • ξ from rfl, inner_sub_right, hx, inner_smul_right, zero_sub]
    have hh' := norm_inner_le_norm (𝕜 := ℂ) η y
    rwa [hh, norm_neg, norm_mul] at hh'
  have hz : ‖a • ξ‖ ≤ ‖η‖ * ‖ξ‖ / ‖⟪η, ξ⟫_ℂ‖ * ‖y‖ := by
    rw [norm_smul, div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.mpr hne)]
    nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg ξ)]
  rw [add_mul, one_mul]
  exact (show ‖x‖ ≤ ‖y‖ + ‖a • ξ‖ by
    simpa [y] using norm_add_le y (a • ξ)).trans (add_le_add le_rfl hz)

/-- Transfer the gap for D to η-perpendicular vectors. Along the correction
direction ξ the form is negative and the mixed terms with x vanish exactly. -/
theorem Gap.mode_perp {u ξ η : E} (h : Gap D (innerSL ℂ u) g)
    (hs : D.toLinearMap.IsSymmetric) (hg : 0 ≤ g)
    (hξ : ⟪u, ξ⟫_ℂ ≠ 0) (hη : ⟪ξ, η⟫_ℂ = 1)
    (ht : t ≤ 0) (he : D ξ = (t : ℂ) • η) :
    Gap D (innerSL ℂ η) (g / (1 + ‖η‖ * ‖ξ‖) ^ 2) := by
  intro x hx
  change ⟪η, x⟫_ℂ = 0 at hx
  let a := ⟪u, x⟫_ℂ / ⟪u, ξ⟫_ℂ
  let y := x - a • ξ
  have hy : ⟪u, y⟫_ℂ = 0 := by
    simp [y, a, inner_sub_right, inner_smul_right, hξ]
  have hη' : ⟪η, ξ⟫_ℂ = 1 := by rw [← inner_conj_symm, hη]; simp
  have hnorm := oblique_bound hx (ne_zero_of_eq_one hη') a
  rw [hη', norm_one, div_one] at hnorm
  have hm : ⟪x, D (a • ξ)⟫_ℂ = 0 := by
    rw [map_smul, he, inner_smul_right, inner_smul_right, inner_eq_zero_symm.mp hx]
    simp
  have hm' : ⟪a • ξ, D x⟫_ℂ = 0 := by rw [← hs.apply_clm, inner_eq_zero_symm.mpr hm]
  have he' : form D (a • ξ) ≤ 0 := by
    rw [form, map_smul, he, inner_smul_left, inner_smul_right, inner_smul_right, hη,
      mul_one, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_re]
    rw [Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht
  have hsplit : form D y = form D x + form D (a • ξ) := by
    simp only [y, form, map_sub, inner_sub_left, inner_sub_right, hm, hm']
    simp
  have hform : form D y ≤ form D x := by rw [hsplit]; exact add_le_of_nonpos_right he'
  apply le_trans _ ((h y hy).trans hform)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hb : ‖x‖ ^ 2 ≤ (1 + ‖η‖ * ‖ξ‖) ^ 2 * ‖y‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm _
  nlinarith [mul_le_mul_of_nonneg_left hb hg]

/-- The K estimate of 2.5(iv), from the projected lower bound of 2.3(ii). -/
theorem projected_mode_perp {u ξ : E} (hu : ‖u‖ = 1)
    (hξ : ⟪u, ξ⟫_ℂ ≠ 0) (hg : 0 ≤ g) (h : ∀ x, g * ‖cut u x‖ ^ 2 ≤ form D x) :
    Gap D (innerSL ℂ ξ) (g / (1 + ‖ξ‖ / ‖⟪u, ξ⟫_ℂ‖) ^ 2) := by
  intro x hx
  change ⟪ξ, x⟫_ℂ = 0 at hx
  have hnorm := oblique_bound hx (mt inner_eq_zero_symm.mp hξ) ⟪u, x⟫_ℂ
  rw [hu, mul_one, norm_inner_symm, ← cut_apply] at hnorm
  apply le_trans _ (h x)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hb := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow] at hb
  nlinarith [mul_le_mul_of_nonneg_left hb hg]

end Complement

/-- Normalized pair of 2.5(iii). The eigenvalue t here denotes -τ². -/
def IsMode (K D : E →L[ℂ] E) (u : E) (t : ℝ) (p : E × E) : Prop :=
  K p.2 = p.1 ∧ D p.1 = (t : ℂ) • p.2 ∧ ⟪p.1, p.2⟫_ℂ = 1 ∧
    ∃ a : ℝ, 0 < a ∧ ⟪u, p.1⟫_ℂ = a

/-- The phase is fixed in the complex Hilbert space before using any real
structure. The coefficient of the first component is prescribed to be positive. -/
theorem unique_mode {K : E →L[ℂ] E} {b : ℝ} {u : E}
    (hK : 0 ≤ K) (hb : 0 < b) (hl : ∀ x, b * ‖x‖ ^ 2 ≤ form K x)
    (hs : D.toLinearMap.IsSymmetric) (h : Gap D (innerSL ℂ u) g) (hg : 0 < g)
    (ht : t < 0) (hts : (t : ℂ) ∈ spectrum ℂ (CFC.sqrt K ∘L D ∘L CFC.sqrt K)) :
    ∃! p : E × E, IsMode K D u t p := by
  let R := CFC.sqrt K
  let H := R ∘L D ∘L R
  obtain ⟨hR, hsq, _, hrl, hH, _⟩ := sqrt_data hK hl hs
  have hgap : Gap H (innerSL ℂ u ∘L R) (g * b) := h.congruence hg.le hR hrl
  have ht' := ht.trans (mul_pos hg hb)
  obtain ⟨v, hnv, hv⟩ := hgap.eigen hH ht' hts
  change ⟪u, R v⟫_ℂ = 1 at hnv
  have hv0 : v ≠ 0 := by
    intro h0
    simp [h0] at hnv
  have hroot := CFC.sqrt_mul_sqrt_self K hK
  have hku := unit_of_lower hb hl
  have hru : IsUnit R := isUnit_mul_self_iff.mp (hroot.symm ▸ hku)
  have hr := ContinuousLinearMap.isUnit_iff_bijective.mp hru
  obtain ⟨η, hη⟩ := hr.2 v
  let ξ := R v
  have hξ : K η = ξ := by rw [hsq, hη]
  have he : D ξ = (t : ℂ) • η := by
    apply hr.1
    rw [map_smul, hη]
    exact hv
  have hn (a : ℝ) : ⟪(a : ℂ) • ξ, (a : ℂ) • η⟫_ℂ = ((a * ‖v‖) ^ 2 : ℝ) := by
    change ⟪(a : ℂ) • R v, (a : ℂ) • η⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hR.apply_clm, hη,
      inner_self_eq_norm_sq_to_K, Complex.ofReal_pow, Complex.ofReal_mul, mul_pow, ← mul_assoc,
      ← pow_two]
    rfl
  let a := ‖v‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hv0)
  refine ⟨((a : ℂ) • ξ, (a : ℂ) • η), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, a, ha, ?_⟩
    · exact (map_smul K (a : ℂ) η).trans (congrArg ((a : ℂ) • ·) hξ)
    · change D ((a : ℂ) • ξ) = (t : ℂ) • (a : ℂ) • η
      rw [map_smul, he, smul_comm]
    · exact (hn a).trans (by simp [a, hv0])
    · change ⟪u, (a : ℂ) • R v⟫_ℂ = _
      rw [inner_smul_right, hnv, mul_one]
  · rintro ⟨x, y⟩ ⟨(hky : K y = x), (hdx : D x = (t : ℂ) • y), (hxy : ⟪x,y⟫_ℂ = 1),
      c, hc, (hcx : ⟪u, x⟫_ℂ = c)⟩
    have hx : R (R y) = x := (hsq y).symm.trans hky
    have hey : H (R y) = (t : ℂ) • R y := by
      change R (D (R (R y))) = (t : ℂ) • R y
      rw [hx, hdx, map_smul]
    have hw : R y = (c : ℂ) • v := by
      have hw := hgap.simple ht' hv hnv (R y) hey
      change R y = ⟪u, R (R y)⟫_ℂ • v at hw
      rwa [hx, hcx] at hw
    have hy' : y = (c : ℂ) • η := hr.1 (by rw [hw, map_smul, hη])
    have hx' : x = (c : ℂ) • ξ := by rw [← hky, hy', map_smul, hξ]
    rw [hx', hy', hn] at hxy
    have hs' : (c * ‖v‖) ^ 2 = 1 := by exact_mod_cast hxy
    have hc' : c * ‖v‖ = 1 := by
      nlinarith [mul_pos hc (norm_pos_iff.mpr hv0)]
    have heq : c = a := eq_inv_of_mul_eq_one_left hc'
    rw [hx', hy', heq]

omit [CompleteSpace E] in
/-- Complex conjugation preserves the normalized eigenpair, so both components
lie in the real subspace. This uses only the actions on K, D, inner products
and the profile. -/
theorem mode_real {K : E →L[ℂ] E} {u : E} {p : E × E}
    (hunique : ∃! p : E × E, IsMode K D u t p) (hp : IsMode K D u t p)
    (C : E → E) (hu : C u = u) (hr : ∀ x, C ((t : ℂ) • x) = (t : ℂ) • C x)
    (hinner : ∀ x y, ⟪C x, C y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ)
    (hK : ∀ x, C (K x) = K (C x)) (hD : ∀ x, C (D x) = D (C x)) :
    C p.1 = p.1 ∧ C p.2 = p.2 := by
  have hc : IsMode K D u t (C p.1, C p.2) := by
    obtain ⟨hk, hd, hn, a, ha, he⟩ := hp
    refine ⟨(hK _).symm.trans (congrArg C hk), (hD _).symm.trans ?_, ?_, a, ha, ?_⟩
    · rw [hd, hr]
    · simpa [hn] using hinner p.1 p.2
    · simpa [hu, he] using hinner u p.1
  have heq := hunique.unique hc hp
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

section Transverse

variable {K : E →L[ℂ] E} {u : E} {b k δ : ℝ}

/-- The inverse of a strictly positive operator has lower form bound
1 / ‖K‖. Use the square root to keep this bound independent of b. -/
theorem inverse_form (hK : 0 ≤ K) {L : E →L[ℂ] E}
    (hinv : ∀ y, K (L y) = y) (x : E) :
    ‖x‖ ^ 2 ≤ ‖K‖ * form L x := by
  let R := CFC.sqrt K
  have hR : IsSelfAdjoint R := .of_nonneg (CFC.sqrt_nonneg K)
  have hm : R.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hR
  have hsq : R * R = K := CFC.sqrt_mul_sqrt_self K hK
  have hsq' : R (R (L x)) = x :=
    (congrArg (fun f : E →L[ℂ] E => f (L x)) hsq).trans (hinv x)
  have hnorm : ‖R‖ ^ 2 = ‖K‖ := by rw [CStarRing.norm_sq, hR.star_eq, hsq]
  have hinner : ‖R (L x)‖ ^ 2 = form L x := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hm.apply_clm, hsq']
    rfl
  have h := pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm (R (L x))) 2
  rwa [hsq', mul_pow, hnorm, hinner] at h

/-- The ξ₁ estimate of 2.5(iii). The dimensionless δ absorbs the fixed constants
in the two residual estimates. The bound is uniform even when -t is large. -/
theorem mode_transverse (hu : ‖u‖ = 1) (hK : 0 ≤ K) (hb : 0 < b)
    (hl : ∀ x, b * ‖x‖ ^ 2 ≤ form K x) (hg : 0 < g) (hk : 0 < k)
    (hd : Gap D (innerSL ℂ u) g) (h : Gap K (innerSL ℂ u) k)
    (hD : ‖cut u (D u)‖ ≤ δ * g)
    (hr : ‖cut u (K u)‖ * ‖K‖ ≤ δ * (b * k))
    {ξ η : E} (hx : K η = ξ) (hy : D ξ = (t : ℂ) • η) (ht : t < 0) :
    ‖cut u ξ‖ ≤ δ * ‖⟪u, ξ⟫_ℂ‖ := by
  have hn : 0 < ‖K‖ := by
    have hu' := (hl u).trans (re_inner_le_norm (𝕜 := ℂ) u (K u))
    have hku := K.le_opNorm u
    rw [hu] at hu' hku
    nlinarith
  let e := (unit_of_lower hb hl).unit
  let L := (↑e⁻¹ : E →L[ℂ] E)
  have hi : ∀ y, K (L y) = y := fun y =>
    congrArg (fun f : E →L[ℂ] E => f y) e.mul_inv
  have hL : ‖cut u (L u)‖ ≤ δ / ‖K‖ := by
    obtain ⟨y, hy', _, hres⟩ := inverse_residual hu hb hk hl h (le_refl ‖cut u (K u)‖)
    have heq := (ContinuousLinearMap.isUnit_iff_bijective.mp (unit_of_lower hb hl)).1
      ((hi u).trans hy'.symm)
    rw [heq]
    exact hres.trans ((div_le_div_iff₀ (mul_pos hb hk) hn).mpr hr)
  let A := D + ((-t : ℝ) : ℂ) • L
  let G := g + (-t) / ‖K‖
  have hG : 0 < G := add_pos hg (div_pos (neg_pos.mpr ht) hn)
  have hA : Gap A (innerSL ℂ u) G := by
    intro y hy'
    have heq : form A y = form D y + -t * form L y := by
      rw [form, show A y = D y + ((-t : ℝ) : ℂ) • L y from rfl,
        inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rfl
    rw [heq, show G = g + (-t) / ‖K‖ from rfl, add_mul, div_mul_eq_mul_div]
    apply add_le_add (hd y hy')
    rw [div_le_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left (inverse_form hK hi y) (neg_pos.mpr ht).le]
  have hres : ‖cut u (A u)‖ ≤ δ * G := by
    rw [show A u = D u + ((-t : ℝ) : ℂ) • L u from rfl, map_add, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (neg_pos.mpr ht).le]
    have he : δ * G = δ * g + -t * (δ / ‖K‖) := by
      rw [show G = g + (-t) / ‖K‖ from rfl, mul_add, ← mul_div_assoc, mul_comm δ (-t),
        mul_div_assoc]
    rw [he]
    exact add_le_add hD (mul_le_mul_of_nonneg_left hL (neg_pos.mpr ht).le)
  have hzero : A ξ = 0 := by
    have hξη := (ContinuousLinearMap.isUnit_iff_bijective.mp (unit_of_lower hb hl)).1
      ((hi ξ).trans hx.symm)
    rw [show A ξ = D ξ + ((-t : ℝ) : ℂ) • L ξ from rfl, hy, hξη,
      Complex.ofReal_neg, neg_smul, add_neg_cancel]
  have ht' : G * ‖cut u ξ‖ ≤ ‖⟪u, ξ⟫_ℂ‖ * ‖cut u (A u)‖ := by
    simpa using hA.transverse hu (x := ξ) (z := 0) (t := 0) (by simp [hzero])
  apply (mul_le_mul_iff_right₀ hG).mp
  nlinarith [mul_le_mul_of_nonneg_left hres (norm_nonneg ⟪u, ξ⟫_ℂ)]

omit [CompleteSpace E] in
/-- A forced version of the transverse estimate. Use it with x = η. -/
theorem Gap.cut_forced (hu : ‖u‖ = 1) (h : Gap K (innerSL ℂ u) k) (x : E) :
    k * ‖cut u x‖ ≤ ‖cut u (K x)‖ + ‖⟪u, x⟫_ℂ‖ * ‖cut u (K u)‖ := by
  let y := cut u x
  by_cases h0 : y = 0
  · change k * ‖y‖ ≤ _
    rw [h0, norm_zero, mul_zero]
    positivity
  have hy := cut_perp hu x
  have hh := h y hy
  rw [form, ← inner_cut hy] at hh
  have he := hh.trans (re_inner_le_norm (𝕜 := ℂ) y (cut u (K y)))
  have hb : ‖cut u (K y)‖ ≤ ‖cut u (K x)‖ + ‖⟪u, x⟫_ℂ‖ * ‖cut u (K u)‖ := by
    rw [show y = x - ⟪u, x⟫_ℂ • u from rfl, map_sub, map_smul, map_sub, map_smul, ← norm_smul]
    exact norm_sub_le _ _
  change k * ‖y‖ ≤ _
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr h0)).mp
  nlinarith [mul_le_mul_of_nonneg_left hb (norm_nonneg y)]

omit [CompleteSpace E] in
/-- The two complementary controls for η₁ in 2.5(iii), before substitution of
the scale bounds for the residuals, the compressed operator and the amplitudes. -/
theorem mode_eta_bounds (hu : ‖u‖ = 1) (h : Gap K (innerSL ℂ u) k)
    {ξ η : E} (hx : K η = ξ) (hy : D ξ = (t : ℂ) • η) :
    k * ‖cut u η‖ ≤ ‖cut u ξ‖ + ‖⟪u, η⟫_ℂ‖ * ‖cut u (K u)‖ ∧
    |t| * ‖cut u η‖ ≤ ‖⟪u, ξ⟫_ℂ‖ * ‖cut u (D u)‖ + ‖cut u ∘L D ∘L cut u‖ * ‖cut u ξ‖ := by
  refine ⟨by simpa [hx] using h.cut_forced hu η, ?_⟩
  have hid : cut u (cut u ξ) = cut u ξ := by rw [cut_apply u (cut u ξ), cut_perp hu]; simp
  have hd := (cut u ∘L D ∘L cut u).le_opNorm (cut u ξ)
  change ‖cut u (D (cut u (cut u ξ)))‖ ≤ _ at hd
  rw [hid] at hd
  have he : cut u (D ξ) = ⟪u, ξ⟫_ℂ • cut u (D u) + cut u (D (cut u ξ)) := by
    rw [cut_apply u ξ, map_sub, map_smul, map_sub, map_smul, add_sub_cancel]
  have ht' : |t| * ‖cut u η‖ = ‖cut u (D ξ)‖ := by
    rw [hy, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  rw [ht', he, ← norm_smul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hd)

omit [CompleteSpace E] in
/-- The compressed D norm need not pay the large rank-one component of T. -/
theorem compressed_norm (hu : ‖u‖ = 1) (hT : ‖cut u ∘L T‖ ≤ δ) :
    ‖cut u ∘L (U - T) ∘L cut u‖ ≤ ‖U‖ + δ := by
  have hδ := (norm_nonneg _).trans hT
  refine (cut u ∘L (U - T) ∘L cut u).opNorm_le_bound (add_nonneg (norm_nonneg _) hδ) ?_
  intro x
  let y := cut u x
  change ‖cut u (U y - T y)‖ ≤ _
  rw [map_sub, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (cut_contracts hu _).trans (U.le_of_opNorm_le_of_le le_rfl (cut_contracts hu x))
  · exact (cut u ∘L T).le_of_opNorm_le_of_le hT (cut_contracts hu x)

/-- Quantitative norm and amplitude estimates of 2.5(iii).
When b and the profile energy are comparable to ϑ and δ ≤ 1, these give the
stated square-root sizes of ξ, η and the first amplitude. -/
theorem mode_sizes (hu : ‖u‖ = 1) (hK : 0 ≤ K)
    (hl : ∀ x, b * ‖x‖ ^ 2 ≤ form K x)
    {ξ η : E} (hx : K η = ξ) (hn : ⟪ξ, η⟫_ℂ = 1)
    (hδ : ‖cut u ξ‖ ≤ δ * ‖⟪u, ξ⟫_ℂ‖) :
    ‖⟪u, ξ⟫_ℂ‖ ^ 2 ≤ form K u ∧ b ≤ ‖ξ‖ ^ 2 ∧
    ‖ξ‖ ≤ (1 + δ) * ‖⟪u, ξ⟫_ℂ‖ ∧ b * ‖η‖ ^ 2 ≤ 1 ∧ 1 ≤ ‖ξ‖ * ‖η‖ := by
  let R := CFC.sqrt K
  obtain ⟨hR, hsq, hnorm, hrl, _, _⟩ := sqrt_data hK hl
    (D := K) (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (.of_nonneg hK))
  have hη : form K η = 1 := by
    rw [form, hx, ← inner_conj_symm, hn, map_one, Complex.one_re]
  have hη' : ‖R η‖ ^ 2 = 1 := (hnorm η).trans hη
  have hξ : R (R η) = ξ := (hsq η).symm.trans hx
  refine ⟨?_, ?_, ?_, (hl η).trans_eq hη, ?_⟩
  · have hi := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (R u) (R η)) 2
    rwa [hR.apply_clm, hξ, mul_pow, hη', mul_one, hnorm] at hi
  · have hi := hrl (R η)
    rwa [hξ, hη', mul_one] at hi
  · have hi := norm_add_le (⟪u, ξ⟫_ℂ • u) (cut u ξ)
    rw [show ⟪u, ξ⟫_ℂ • u + cut u ξ = ξ by rw [cut_apply, add_sub_cancel],
      norm_smul, hu, mul_one] at hi
    rw [add_mul, one_mul]
    exact hi.trans (add_le_add le_rfl hδ)
  · simpa [hn] using norm_inner_le_norm (𝕜 := ℂ) ξ η

omit [CompleteSpace E] in
/-- The product of the two profile coefficients differs from one by the inner
product of the transverse components. -/
theorem coefficient_product (hu : ‖u‖ = 1) {ξ η : E} (hn : ⟪ξ, η⟫_ℂ = 1) :
    ‖1 - starRingEnd ℂ ⟪u, ξ⟫_ℂ * ⟪u, η⟫_ℂ‖ ≤ ‖cut u ξ‖ * ‖cut u η‖ := by
  have he : ⟪cut u ξ, cut u η⟫_ℂ = 1 - starRingEnd ℂ ⟪u, ξ⟫_ℂ * ⟪u, η⟫_ℂ := by
    rw [inner_cut (cut_perp hu ξ), cut_apply, inner_sub_left, inner_smul_left, hn]
  rw [← he]
  exact norm_inner_le_norm _ _

omit [CompleteSpace E] in
/-- Once the transverse product is small, the second real amplitude is positive
and comparable to the reciprocal of the first. -/
theorem second_coefficient (hu : ‖u‖ = 1) {ξ η : E} (hn : ⟪ξ, η⟫_ℂ = 1)
    {a β : ℝ} (ha : 0 < a) (hξ : ⟪u, ξ⟫_ℂ = a) (hη : ⟪u, η⟫_ℂ = β)
    (hsmall : ‖cut u ξ‖ * ‖cut u η‖ ≤ 1 / 2) :
    0 < β ∧ 1 / 2 ≤ a * β ∧ a * β ≤ 3 / 2 := by
  have h := (coefficient_product hu hn).trans hsmall
  rw [hξ, hη, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_le] at h
  have hpos : 0 < a * β := by linarith
  exact ⟨pos_of_mul_pos_right hpos ha.le, by linarith, by linarith⟩

end Transverse
end Gsqg.Coercivity
