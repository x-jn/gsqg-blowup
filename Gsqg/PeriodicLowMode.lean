module

public import Gsqg.WeightedBlock
public import Gsqg.LateContraction
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# The isolated low mode in the periodic example following Lemma 4.1

The Hilbert space varies with the front. We perform the reduction on each
space separately, with constants depending only on the gap between the two
limiting spectral values. The unknown is the component of a normalized
eigenvector off the profile. Solving its equation by contraction also
fixes the phase and proves reality for the original real kernels.
-/

noncomputable section
open MeasureTheory InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

namespace Gsqg.PeriodicLowMode
open Weighted (Front H profile unit)
open WeightedBlock (Data D K IsReal)
open Coercivity (cut cut_apply cut_perp cut_contracts)

variable {F : Front} {g c m : ℝ} {R : H F →L[ℂ] H F}

def step (F : Front) (g : ℝ) (R : H F →L[ℂ] H F) (z : H F) : H F :=
  ((g:ℂ)⁻¹) • (⟪profile F, R (profile F+z)⟫_ℂ • z - cut (profile F) (R (profile F+z)))

theorem coeff (F : Front) (x : H F) : ‖⟪profile F,x⟫_ℂ‖ ≤ ‖x‖ := by
  simpa only [unit,one_mul] using norm_inner_le_norm (𝕜 := ℂ) (profile F) x

theorem mul_step (hg : 0 < g) (z : H F) :
    (g:ℂ) • step F g R z =
       ⟪profile F,R (profile F+z)⟫_ℂ • z - cut (profile F) (R (profile F+z)) :=
  smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hg.ne') _

theorem norm_real_smul (hg : 0 < g) (x : H F) : ‖(g:ℂ) • x‖ = g * ‖x‖ := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]

theorem norm_step (hg : 0 < g) (hc : 0 < c)
    (hR : ∀ x, ‖R x‖ ≤ c * ‖x‖) (z : H F) (hz : ‖z‖ ≤ 1) :
    g * ‖step F g R z‖ ≤ 4*c := by
  have h : ‖R (profile F+z)‖ ≤ 2*c := by
    apply (hR _).trans
    rw [mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact (norm_add_le _ _).trans (by rw [unit]; linarith)
  rw [← norm_real_smul hg,mul_step hg]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  linarith [mul_le_of_le_one_right (norm_nonneg ⟪profile F,R (profile F+z)⟫_ℂ) hz,
    (coeff F _).trans h, (cut_contracts (unit F) _).trans h]

theorem lipschitz (hg : 0 < g) (hc : 0 < c)
    (hR : ∀ x, ‖R x‖ ≤ c * ‖x‖) (z w : H F) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    g * ‖step F g R z-step F g R w‖ ≤ 4*c*‖z-w‖ := by
  let e := R (profile F + z)
  let f := R (profile F + w)
  have he : ‖e‖ ≤ 2*c := by
    apply (hR _).trans
    rw [mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact (norm_add_le _ _).trans (by rw [unit]; linarith)
  have hd : ‖e-f‖ ≤ c*‖z-w‖ := by
    rw [show e-f = R (z-w) by simp [e,f]]
    exact hR _
  have hx := mul_le_mul_of_nonneg_right ((coeff F _).trans he) (norm_nonneg (z-w))
  have hy := (mul_le_of_le_one_right (norm_nonneg ⟪profile F,e-f⟫_ℂ) hw).trans
    ((coeff F _).trans hd)
  have hu := (cut_contracts (unit F) _).trans hd
  rw [← norm_real_smul hg,smul_sub,
    mul_step hg,mul_step hg]
  change ‖(⟪profile F,e⟫_ℂ • z - cut (profile F) e) -
    (⟪profile F,f⟫_ℂ • w - cut (profile F) f)‖ ≤ _
  rw [sub_sub_sub_comm,← map_sub,
    show ⟪profile F,e⟫_ℂ • z - ⟪profile F,f⟫_ℂ • w =
      ⟪profile F,e⟫_ℂ • (z-w) + ⟪profile F,e-f⟫_ℂ • w by
        rw [inner_sub_right,smul_sub,sub_smul]; abel]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul,norm_smul]
  linarith

theorem fixed (hg : 0 < g) (hc : 0 < c) (hsmall : 16*c ≤ g)
    (hR : ∀ x, ‖R x‖ ≤ c * ‖x‖) : ∃! z, ‖z‖ ≤ 1 ∧ step F g R z = z := by
  refine LateContraction.exists_unique zero_le_one _ ?_ ?_
  · apply le_of_mul_le_mul_left _ hg
    linarith [norm_step hg hc hR 0 (by simp)]
  · intro z w hz hw
    apply le_of_mul_le_mul_left _ hg
    linarith [lipschitz hg hc hR z w hz hw,mul_le_mul_of_nonneg_right hsmall (norm_nonneg (z-w))]

theorem star_smul (F : Front) (a : ℂ) (x : H F) : star (a • x) = conj a • star x := by
  apply Lp.ext
  filter_upwards [WeightedBlock.star_ae F (a • x),Lp.coeFn_smul a x,
    Lp.coeFn_smul (conj a) (star x),WeightedBlock.star_ae F x] with t h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₄,smul_eq_mul,smul_eq_mul,map_mul]

theorem star_add (F : Front) (x y : H F) : star (x+y) = star x + star y := by
  apply Lp.ext
  filter_upwards [WeightedBlock.star_ae F (x+y),Lp.coeFn_add x y,
    Lp.coeFn_add (star x) (star y),WeightedBlock.star_ae F x,WeightedBlock.star_ae F y]
    with t h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,Pi.add_apply,Pi.add_apply,h₄,h₅,map_add]

theorem star_coeff (F : Front) (x : H F) : conj ⟪profile F,x⟫_ℂ = ⟪profile F,star x⟫_ℂ := by
  rw [← WeightedBlock.star_inner,WeightedBlock.profile_real]

theorem star_step (hreal : ∀ x, star (R x) = R (star x)) (z : H F) :
    star (step F g R z) = step F g R (star z) := by
  simp only [step,cut_apply,star_smul,WeightedBlock.star_sub_H,star_coeff,hreal,
    star_add,WeightedBlock.profile_real,map_inv₀,Complex.conj_ofReal]

theorem star_norm (F : Front) (x : H F) : ‖star x‖ = ‖x‖ := by
  have h := congrArg Complex.re (WeightedBlock.star_inner F x x)
  rw [Complex.conj_re] at h
  have hs : ‖star x‖ ^ 2 = ‖x‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (star x)).trans (h.trans (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm)
  nlinarith [norm_nonneg (star x),norm_nonneg x]


variable {P : Data} {t : ℝ}

/-- Error with respect to the limiting operator with eigenvalues t and m. -/
def error (F : Front) (P : Data) (m t : ℝ) : H F →L[ℂ] H F :=
  K F P ∘L D F P - ((m:ℂ) • (1 : H F →L[ℂ] H F) +
    ((t-m:ℝ):ℂ) • rankOne ℂ (profile F) (profile F))

theorem error_apply (x : H F) : error F P m t x = K F P (D F P x) -
    ((m:ℂ) • x + (((t-m:ℝ):ℂ)*⟪profile F,x⟫_ℂ) • profile F) := by
  rw [mul_smul]
  rfl

theorem star_error (x : H F) : star (error F P m t x) = error F P m t (star x) := by
  rw [error_apply,error_apply,WeightedBlock.star_sub_H,WeightedBlock.star_K,WeightedBlock.star_D,
    star_add,star_smul,star_smul,map_mul,star_coeff,WeightedBlock.profile_real,
    Complex.conj_ofReal,Complex.conj_ofReal]

theorem fixed_perp {z : H F} (hg : 0 < g) (hc : 0 < c) (hsmall : 16*c ≤ g)
    (hR : ∀ x, ‖R x‖ ≤ c * ‖x‖) (hz : ‖z‖ ≤ 1) (he : step F g R z = z) :
    ⟪profile F,z⟫_ℂ = 0 := by
  have ha : ⟪profile F,R (profile F+z)⟫_ℂ ≠ (g:ℂ) := by
    have h := (coeff F _).trans (hR (profile F+z))
    have hb : ‖profile F+z‖ ≤ 2 := (norm_add_le _ _).trans (by rw [unit]; linarith)
    intro hh
    rw [hh,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg] at h
    linarith [mul_le_mul_of_nonneg_left hb hc.le]
  have hi := mul_step (R := R) hg z
  rw [he] at hi
  have hj := congrArg (fun x => ⟪profile F,x⟫_ℂ) hi
  simp only [inner_smul_right,inner_sub_right,cut_perp (unit F),sub_zero] at hj
  by_contra h
  exact ha (mul_right_cancel₀ h hj.symm)

/-- Normalized real eigenpair near the lower of the two separated
limiting values. The estimates use the gap m−t and the norm error only. -/
structure Mode (F : Front) (P : Data) (m t c r : ℝ) (x : H F) : Prop where
  normalized : ⟪profile F,x⟫_ℂ = 1
  real : star x = x
  equation : K F P (D F P x) = (r:ℂ) • x
  value : |r-t| ≤ 2*c
  vector : (m-t) * ‖x-profile F‖ ≤ 4*c

theorem eigen (hg : 0 < m-t) (hc : 0 < c) (hsmall : 16*c ≤ m-t)
    (hR : ∀ x, ‖error F P m t x‖ ≤ c * ‖x‖) :
    ∃ (r : ℝ) (x : H F), Mode F P m t c r x := by
  let R := error F P m t
  obtain ⟨z,⟨hz,he⟩,hu⟩ := fixed hg hc hsmall hR
  have hs : star z = z := by
    exact hu (star z) ⟨(star_norm F z).le.trans hz,by rw [← star_step star_error,he]⟩
  have ho := fixed_perp hg hc hsmall hR hz he
  let x := profile F + z
  have hx : star x = x := by rw [show x = profile F+z from rfl,star_add,WeightedBlock.profile_real,hs]
  have hn : ⟪profile F,x⟫_ℂ = 1 := by
    simp [x,inner_add_right,ho,inner_self_eq_norm_sq_to_K,unit]
  let a := ⟪profile F,R x⟫_ℂ
  have hr : (a.re:ℂ) = a := by
    have h : conj a = a := by unfold a R; rw [star_coeff,star_error,hx]
    apply Complex.ext
    · rfl
    · have hi := congrArg Complex.im h
      rw [Complex.conj_im] at hi
      rw [Complex.ofReal_im]
      linarith
  refine ⟨t+a.re,x,hn,hx,?_,?_,?_⟩
  · have hh := mul_step (R := R) hg z
    rw [show step F (m-t) R z = z from he,cut_apply] at hh
    change ((m-t:ℝ):ℂ) • z = a • z - (R x - a • profile F) at hh
    have he' : K F P (D F P x) = R x + ((m:ℂ) • x + ((t-m:ℝ):ℂ) • profile F) := by
      rw [show R x = _ from error_apply x,hn,mul_one,sub_add_cancel]
    rw [he',Complex.ofReal_add,hr]
    have herr : R x = a • z - ((m-t:ℝ):ℂ) • z + a • profile F := by
      rw [hh]; abel
    rw [herr,Complex.ofReal_sub,Complex.ofReal_sub]
    dsimp only [x]
    module
  · rw [add_sub_cancel_left,← Real.norm_eq_abs,← Complex.norm_real,hr]
    refine (coeff F _).trans ((hR x).trans ?_)
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by rw [unit];linarith)) hc.le
  · have hk := norm_step hg hc hR z hz
    rw [he] at hk
    simpa only [x,add_sub_cancel_left] using hk

end Gsqg.PeriodicLowMode
