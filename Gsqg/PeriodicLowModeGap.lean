module

public import Gsqg.PeriodicLowMode

@[expose] public section

/-!
# Spectral isolation for the periodic example after Lemma 4.1

Move the one known eigenvalue to the bulk by a rank-one correction.
The resulting operator is close to a scalar even when the original
profile is not an exact eigenvector. An explicit inverse of a rank-one
factor excludes all other spectrum from the low-frequency region.
-/

noncomputable section

open InnerProductSpace
open scoped InnerProductSpace
namespace Gsqg.PeriodicLowMode

open Weighted (Front H profile unit)
open WeightedBlock (Data D K)

variable {F : Front} {P : Data} {m t c r : ℝ} {x : H F}

/-- Projection with range the actual low mode, along the hyperplane
orthogonal to the profile. -/
def pin (F : Front) (x : H F) : H F →L[ℂ] H F :=
  rankOne ℂ x (profile F)

theorem pin_apply (v : H F) : pin F x v = ⟪profile F,v⟫_ℂ • x := rfl

theorem pin_mul (hn : ⟪profile F,x⟫_ℂ = 1) : pin F x * pin F x = pin F x := by
  apply ContinuousLinearMap.ext
  intro y
  change pin F x (pin F x y) = _
  rw [pin_apply,pin_apply,inner_smul_right,hn,mul_one]

theorem factor (hn : ⟪profile F,x⟫_ℂ = 1) {a b : ℂ} (h : a+b+a*b = 0) :
    (1 + a • pin F x) * (1 + b • pin F x) = 1 := by
  rw [mul_add,mul_one,add_mul,one_mul,smul_mul_assoc,mul_smul_comm,pin_mul hn,smul_smul,
    ← add_assoc,add_assoc 1,← add_smul a b (pin F x),add_assoc 1,
    ← add_smul (a+b) (a*b) (pin F x),h,zero_smul,add_zero]

theorem factor_unit (hn : ⟪profile F,x⟫_ℂ = 1) {z : ℂ}
    (hz : z ≠ (m:ℂ)) (hr : z ≠ (r:ℂ)) :
    IsUnit (1 + (((m:ℂ)-r)/(z-m)) • pin F x) := by
  let a := ((m:ℂ)-r)/(z-m)
  let b := ((r:ℂ)-m)/(z-r)
  have h : a+b+a*b = 0 := by
    have hx := sub_ne_zero.mpr hz
    have hy := sub_ne_zero.mpr hr
    unfold a b
    field_simp
    ring
  exact ⟨⟨1+a • pin F x,1+b • pin F x,factor hn h,
    factor hn (by rw [add_comm b a,mul_comm b a];exact h)⟩,rfl⟩

def moved (F : Front) (P : Data) (x : H F) (m r : ℝ) :=
  (K F P ∘L D F P) + ((m:ℂ)-r) • pin F x - (m:ℂ) • (1 : H F →L[ℂ] H F)

variable (h : Mode F P m t c r x) (hc : 0 < c) (hg : 16*c ≤ m-t)
  (hR : ∀ y, ‖error F P m t y‖ ≤ c * ‖y‖)

include h in
theorem moved_apply (y : H F) :
    moved F P x m r y = error F P m t y - ⟪profile F,y⟫_ℂ • error F P m t x := by
  change K F P (D F P y) + ((m:ℂ)-r) • (⟪profile F,y⟫_ℂ • x) - (m:ℂ) • y = _
  rw [error_apply,error_apply,h.equation,h.normalized,mul_one]
  module

include h in
theorem moved_pin : moved F P x m r * pin F x = 0 := by
  apply ContinuousLinearMap.ext
  intro y
  change moved F P x m r (pin F x y) = 0
  rw [pin_apply,map_smul,moved_apply h,h.normalized,one_smul,sub_self,smul_zero]

include h hc hg in
theorem norm_vector : ‖x‖ ≤ 2 := by
  have hu : ‖x-profile F‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < m-t by linarith)
    linarith [h.vector]
  have hx := norm_le_norm_sub_add x (profile F)
  rw [unit] at hx
  linarith

include h hc hg hR in
theorem norm_moved : ‖moved F P x m r‖ ≤ 3*c := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  rw [moved_apply h]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  have hx := (hR x).trans (mul_le_mul_of_nonneg_left (norm_vector h hc hg) hc.le)
  linarith [hR y,mul_le_mul (coeff F y) hx (norm_nonneg _) (norm_nonneg _)]

include h in
theorem factorization {z : ℂ} (hz : z ≠ (m:ℂ)) :
    algebraMap ℂ (H F →L[ℂ] H F) z - (K F P ∘L D F P) =
      (algebraMap ℂ (H F →L[ℂ] H F) (z-m) - moved F P x m r) *
        (1 + (((m:ℂ)-r)/(z-m)) • pin F x) := by
  rw [mul_add,mul_one,mul_smul_comm,sub_mul,moved_pin h,sub_zero,
    Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul,smul_smul,div_mul_cancel₀ _ (sub_ne_zero.mpr hz),
    moved,sub_smul]
  abel

include h hc hg hR in
theorem isolated {z : ℂ} (hz : z ∈ spectrum ℂ (K F P ∘L D F P)) :
    z = (r:ℂ) ∨ ‖z-m‖ ≤ 3*c := by
  apply or_iff_not_imp_left.mpr
  intro hr
  by_contra! hfar
  have hm : z ≠ (m:ℂ) := by
    rintro rfl
    simp only [sub_self,norm_zero] at hfar
    linarith
  have hu : IsUnit (algebraMap ℂ (H F →L[ℂ] H F) (z-m) - moved F P x m r) := by
    by_contra he
    have hw := spectrum.norm_le_norm_of_mem (spectrum.mem_iff.mpr he)
    exact hfar.not_ge (hw.trans (norm_moved h hc hg hR))
  apply spectrum.mem_iff.mp hz
  rw [factorization h hm]
  exact hu.mul (factor_unit h.normalized hm hr)

include h hc hg hR in
/-- The normalized eigenline admits no generalized eigenvector outside
itself, so simplicity here includes the algebraic assertion. -/
theorem simple (y : H F) (a : ℂ) (hy : K F P (D F P y) = (r:ℂ) • y + a • x) :
    a = 0 ∧ y = ⟪profile F,y⟫_ℂ • x := by
  let w := y - ⟪profile F,y⟫_ℂ • x
  have hn : ⟪profile F,w⟫_ℂ = 0 := by
    rw [show w = y - ⟪profile F,y⟫_ℂ • x from rfl,inner_sub_right,
      inner_smul_right,h.normalized,mul_one,sub_self]
  have hw : K F P (D F P w) = (r:ℂ) • w + a • x := by
    unfold w
    rw [map_sub,map_smul,map_sub,map_smul,hy,h.equation]
    module
  have he : error F P m t w = ((r:ℂ)-m) • w + a • x := by
    rw [error_apply,hn,hw,mul_zero,zero_smul]
    module
  have ha : ‖a‖ ≤ c * ‖w‖ := by
    have ht := (coeff F _).trans (hR w)
    rwa [he,inner_add_right,inner_smul_right,inner_smul_right,hn,h.normalized,
      mul_zero,mul_one,zero_add] at ht
  have hi : (m-r) * ‖w‖ ≤ 3*c*‖w‖ := by
    have ht := (norm_sub_le (error F P m t w) (a • x)).trans
      (add_le_add (hR w) (show ‖a • x‖ ≤ c * ‖w‖ * 2 by
        rw [norm_smul]
        exact mul_le_mul ha (norm_vector h hc hg) (norm_nonneg _) (by positivity)))
    rw [he,add_sub_cancel_right,norm_smul,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_neg (by linarith [(abs_le.mp h.value).2] : r-m < 0)] at ht
    linarith
  have hz : w = 0 := by
    by_contra hw'
    have hm := le_of_mul_le_mul_right hi (norm_pos_iff.mpr hw')
    linarith [(abs_le.mp h.value).2]
  rw [hz,norm_zero,mul_zero] at ha
  exact ⟨norm_le_zero_iff.mp ha,sub_eq_zero.mp hz⟩


open WeightedBlock (Hblock)
open scoped ComplexOrder

def root {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L : E →L[ℂ] E) := CFC.sqrt L

theorem root_data {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : E →L[ℂ] E} (hK : 0 ≤ L) (hk : IsUnit L) :
    root L * root L = L ∧ IsUnit (root L) := by
  have hsq := CFC.sqrt_mul_sqrt_self L hK
  exact ⟨hsq,isUnit_mul_self_iff.mp (hsq.symm ▸ hk)⟩

theorem spectrum_eq (hK : 0 ≤ K F P) (hk : IsUnit (K F P)) :
    spectrum ℂ (K F P ∘L D F P) = spectrum ℂ (Hblock F P) := by
  obtain ⟨hsq,hi⟩ := root_data hK hk
  let R := hi.unit
  have he : Hblock F P = (R : H F →L[ℂ] H F) * D F P * R := rfl
  have h₂ : (R : H F →L[ℂ] H F) * R = K F P := hsq
  have hh : (K F P ∘L D F P) = (R : H F →L[ℂ] H F) * Hblock F P * R⁻¹ := by
    rw [he,← mul_assoc,← mul_assoc,h₂,mul_assoc (K F P * D F P),Units.mul_inv,mul_one]
    rfl
  rw [hh,spectrum.units_conjugate]

include h hc hg hR in
/-- The actual self-adjoint sandwich has a simple low eigenvalue
and every other spectral value is confined to the bulk interval. -/
theorem low_spectrum (hK : 0 ≤ K F P) (hk : IsUnit (K F P)) :
    3*c < m-r ∧
    (∀ z ∈ spectrum ℂ (Hblock F P), z = (r:ℂ) ∨ ‖z-m‖ ≤ 3*c) ∧
    ∃ v : H F, v ≠ 0 ∧ root (K F P) v = x ∧ Hblock F P v = (r:ℂ) • v ∧
      ∀ y : H F, ∀ a : ℂ, Hblock F P y = (r:ℂ) • y + a • v →
        a = 0 ∧ y = ⟪profile F,root (K F P) y⟫_ℂ • v := by
  refine ⟨by linarith [(abs_le.mp h.value).2],?_,?_⟩
  · rw [← spectrum_eq hK hk]
    exact fun _ hz => isolated h hc hg hR hz
  let R := root (K F P)
  obtain ⟨hs,hi⟩ := root_data hK hk
  have hb := ContinuousLinearMap.isUnit_iff_bijective.mp hi
  obtain ⟨v,hv⟩ := hb.2 x
  have he (w : H F) : R (Hblock F P w) = K F P (D F P (R w)) :=
    congrArg (fun A : H F →L[ℂ] H F => A (D F P (R w))) hs
  refine ⟨v,?_,hv,hb.1 ?_,?_⟩
  · intro hn
    have hu := h.normalized
    rw [← hv,hn,map_zero,inner_zero_right] at hu
    exact zero_ne_one hu
  · rw [he,map_smul,hv,h.equation]
  · intro y a hy
    have hy' := congrArg R hy
    rw [he,map_add,map_smul,map_smul,hv] at hy'
    obtain ⟨ha,hu⟩ := simple h hc hg hR _ _ hy'
    exact ⟨ha,hb.1 (by rw [map_smul,hv]; exact hu)⟩

end Gsqg.PeriodicLowMode
