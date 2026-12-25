module

public import Gsqg.PeriodicBandLimit
public import Gsqg.WeightedGroup

@[expose] public section

/-!
# Uniform frozen stability on a neighborhood of the tuned shear

This treats the time-independent generator at every value of the
oscillatory shear. It makes no stability assertion for the nonautonomous
propagator obtained by varying that shear.
-/

noncomputable section
open scoped InnerProductSpace ComplexOrder
namespace Gsqg.PeriodicBandLimitStable
open Weighted WeightedBlock WeightedGroup
open PeriodicBandLimit PeriodicResonance
open Coercivity (cut form)
open Dispersion (input)
open FrozenParam (shear)

variable (F : Front) {m M v r δ α κ : ℝ}

theorem shear_norm : ‖shear F‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have hi := (shear F - 1).le_opNorm x
  change ‖shear F x - x‖ ≤ _ at hi
  apply (norm_le_norm_sub_add (shear F x) x).trans
  have hu : ‖shear F - 1‖ ≤ 1 := (shear_error F).trans (by linarith [F.small.2])
  linarith only [hi,mul_le_mul_of_nonneg_right hu (norm_nonneg x)]

private theorem split_form (x : H F) :
    form (limit F v r) x =
      r*‖x‖^2 + (v-r)*‖cut (profile F) x‖^2 := by
  have he : limit F v r x = r • x + (v-r) • cut (profile F) x := by
    change v • (x - proj F x) + r • proj F x = r • x + (v-r) • (x - proj F x)
    simp only [sub_smul,smul_sub]
    abel
  have hx : (⟪x,x⟫_ℂ).re = ‖x‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [← ModeScale.form_cut]
  simp only [form,he,RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal,
    inner_add_right,inner_smul_right,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,hx]

theorem limit_lower (hv : m ≤ v) (hr : m ≤ r) (x : H F) :
    m * ‖x‖^2 ≤ form (limit F v r) x := by
  rw [split_form]
  have h := pow_le_pow_left₀ (norm_nonneg _) (Coercivity.cut_contracts (unit F) x) 2
  linarith only [mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg ‖cut (profile F) x‖),
    mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h)]

private theorem form_le {A : H F →L[ℂ] H F} (ha : ‖A‖ ≤ M) (x : H F) :
    form A x ≤ M * ‖x‖^2 := by
  calc
    _ ≤ ‖x‖ * ‖A x‖ := re_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ ‖x‖ * (M*‖x‖) := mul_le_mul_of_nonneg_left
      ((A.le_opNorm x).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

theorem comparison {A : H F →L[ℂ] H F}
    (hv : m ≤ v) (hr : m ≤ r) (ha : ‖A - limit F v r‖ ≤ δ)
    (hh : δ + (|v|+|r|) ≤ M) (x : H F) :
    (m-δ)*‖x‖^2 ≤ form A x ∧ form A x ≤ M*‖x‖^2 := by
  refine ⟨?_,form_le F (((norm_le_norm_sub_add A (limit F v r)).trans
    (add_le_add ha (limit_norm F v r))).trans hh) x⟩
  have he := Dispersion.variation (limit F v r) A x
  rw [norm_sub_rev] at he
  linarith only [he,limit_lower F hv hr x,mul_le_mul_of_nonneg_right ha (sq_nonneg ‖x‖)]

structure Positive (P : Data) (m M : ℝ) : Prop where
  lo : 0 < m
  hi : 0 < M
  dForm : ∀ x, m * ‖x‖^2 ≤ form (D F P) x ∧ form (D F P) x ≤ M * ‖x‖^2
  kForm : ∀ x, m * ‖x‖^2 ≤ form (K F P) x ∧ form (K F P) x ≤ M * ‖x‖^2

namespace Positive

variable {F} {P : Data} (h : Positive F P m M)

include h

theorem bottom : m ≤ WeightedBlock.m F P :=
  (CriticalBand.le_inf_iff (unit F) (D_sa F P)).mpr fun x => (h.dForm x).1

theorem strict : IsStrictlyPositive (D F P) ∧ IsStrictlyPositive (K F P) := by
  have aux {A : H F →L[ℂ] H F} (hs : IsSelfAdjoint A)
      (ha : ∀ x, m*‖x‖^2 ≤ form A x) : IsStrictlyPositive A := by
    refine (Coercivity.unit_of_lower h.lo ha).isStrictlyPositive ?_
    refine ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs, ?_⟩
    intro x
    change 0 ≤ RCLike.re ⟪A x,x⟫_ℂ
    rw [inner_re_symm]
    exact (mul_nonneg h.lo.le (sq_nonneg _)).trans (ha x)
  exact ⟨aux (D_sa F P) (fun x => (h.dForm x).1),aux (K_sa F P) (fun x => (h.kForm x).1)⟩

theorem energy (x : Pair F) :
    m * ‖x‖^2 ≤ E F P x ∧ E F P x ≤ M * ‖x‖^2 := by
  rw [E_eq,WithLp.prod_norm_sq_eq_of_L2,mul_add m,mul_add M]
  obtain ⟨hl,hu⟩ := h.dForm x.fst
  obtain ⟨hl',hu'⟩ := h.kForm x.snd
  exact ⟨add_le_add hl hl',add_le_add hu hu'⟩

theorem stable (t : ℝ) : ‖S F P t‖ ≤ Real.sqrt (M/m) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  have hu := (h.energy (S F P t x)).1.trans
    ((E_conserved F P x t).le.trans (h.energy x).2)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (div_nonneg h.hi.le h.lo.le),div_mul_eq_mul_div,
    le_div_iff₀ h.lo,mul_comm _ m]
  exact hu

end Positive

theorem uniform (ha : 0 < α) (h1 : α < 1) (ht : Tuning α κ) :
    ∃ m > (0:ℝ), ∃ M > (0:ℝ), ∃ r > (0:ℝ), ∃ ε > (0:ℝ),
      ∀ F : Front, F.ε ≤ ε → ∀ B : ℝ, |B-1| ≤ r → ∀ hB : 0 ≤ B,
        Positive F (input ha h1 hB κ) m M := by
  let μ := min (V α) (d α κ)
  have hμ : 0 < μ := lt_min ht.hV ht.hd
  have hv : μ ≤ V α := min_le_left ..
  have hd : μ ≤ d α κ := min_le_right ..
  let δ := μ / 4
  have hδ : 0 < δ := by unfold δ; positivity
  let m := μ-(δ+δ)
  have hm : 0 < m := by unfold m δ; linarith only [hμ]
  let M := δ+δ+(|V α|+|d α κ|)+|b α κ|
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨ε,hε,h⟩ := approx ha h1 ht.hz hδ
  refine ⟨m,hm,M,hM,min (1/2) (δ/2),by positivity,ε,hε,?_⟩
  intro F he B hb hB
  let P := input ha h1 hB κ
  let P₀ := input ha h1 zero_le_one κ
  obtain ⟨hD,hK,_⟩ := h F he
  obtain ⟨hd',hk'⟩ := affine F ha h1 ht.hz hB
  have hs : ‖(B-1) • shear F‖ ≤ δ := by
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul (le_min_iff.mp hb).2 (shear_norm F) (norm_nonneg _) (by positivity)).trans ?_
    linarith
  have hD' : ‖D F P - limit F (V α) (d α κ)‖ ≤ δ+δ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (D F P₀) _).trans
      (add_le_add (by rw [hd']; exact hs) hD)
  have hK' : ‖K F P - limit F (V α) (b α κ)‖ ≤ δ+δ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (K F P₀) _).trans
      (add_le_add (by rw [hk']; exact hs) hK)
  refine ⟨hm,hM,comparison F hv hd hD' ?_,comparison F hv (hd.trans ht.hb.le) hK' ?_⟩
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · unfold M
    linarith only [abs_nonneg (d α κ)]

end Gsqg.PeriodicBandLimitStable
