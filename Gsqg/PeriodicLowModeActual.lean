module

public import Gsqg.PeriodicBandLimit
public import Gsqg.PeriodicLowMode
public import Gsqg.PeriodicResonance
public import Gsqg.Dispersion

@[expose] public section

/-!
# Positive frequency and real elliptic pair for periodic modulation

For the tuned frequency the smaller limiting eigenvalue is (V/2)².
Taking its positive root fixes the frequency of the first oscillator.
The second component of its mode is defined by the actual D of the
front. Its normalization converges to sqrt(d/b), as required for the
first variation of the monodromy.
-/

noncomputable section
open scoped InnerProductSpace Topology
namespace Gsqg.PeriodicLowMode

open Weighted (Front H profile unit)
open WeightedBlock (Data D K IsReal)
open PeriodicResonance (V d b a Tuning)

variable {F : Front} {P : Data} {m t c e r u v C a₀ α κ : ℝ} {x : H F}

theorem tuning_id (h : Tuning α κ) :
    0 < a α κ ∧ (V α/2) * a α κ = d α κ := by
  have hd := h.hd
  have hb := hd.trans h.hb
  have hu := h.hV
  have hr : (V α/2)^2 = d α κ * b α κ := by rw [h.he]; ring
  have ha : 0 < a α κ := by unfold a; positivity
  refine ⟨ha,?_⟩
  have hi : (V α/2*a α κ)^2 = d α κ ^ 2 := by
    rw [mul_pow,hr,a,Real.sq_sqrt (by positivity)]
    field_simp
  nlinarith [show 0 < V α/2*a α κ by positivity]

theorem root_bound (hu : 0 < u) (ht : u^2 = t)
    (he : 4*e ≤ t) (hr : |r-t| ≤ 2*e) :
    0 < r ∧ u/2 ≤ Real.sqrt r ∧ |Real.sqrt r-u| ≤ 2*e/u := by
  have hr' : 0 < r := by nlinarith [(abs_le.mp hr).1]
  have hs := Real.sq_sqrt hr'.le
  have hp := Real.sqrt_pos.mpr hr'
  refine ⟨hr',by nlinarith [(abs_le.mp hr).1],?_⟩
  rw [le_div_iff₀ hu]
  apply le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp.le) (abs_nonneg _))
  rw [← abs_of_pos (add_pos hp hu),← abs_mul,show (Real.sqrt r-u)*(Real.sqrt r+u)=Real.sqrt r ^ 2-u^2 by ring,ht,hs]
  exact hr

theorem companion (h : Mode F P m t e r x) (hr : 0 < r) :
    let w := Real.sqrt r
    let y := (w:ℂ)⁻¹ • D F P x
    IsReal F x ∧ IsReal F y ∧ D F P x = (w:ℂ) • y ∧ K F P y = (w:ℂ) • x := by
  intro w y
  have hn : (w:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  refine ⟨WeightedBlock.isReal_of_star F h.real,WeightedBlock.isReal_of_star F ?_,
    (smul_inv_smul₀ hn _).symm,?_⟩
  · unfold y
    rw [star_smul,map_inv₀,Complex.conj_ofReal,WeightedBlock.star_D,h.real]
  · unfold y
    rw [map_smul,h.equation,smul_smul]
    have hh : (r:ℂ) = (w:ℂ)*(w:ℂ) := by
      exact_mod_cast (show r = w*w by rw [← sq]; exact (Real.sq_sqrt hr.le).symm)
    rw [hh,inv_mul_cancel_left₀ hn]

theorem second_bound (hu : 0 < u) (ha : 0 < a₀)
    (hD : ‖D F P‖ ≤ C) (hp : ‖D F P (profile F)-((u*a₀:ℝ):ℂ) • profile F‖ ≤ e)
    (hv : u/2 ≤ v) (hd : |v-u| ≤ 2*e/u) :
    u/2 * ‖(v:ℂ)⁻¹ • D F P x - (a₀:ℂ) • profile F‖ ≤
      C * ‖x-profile F‖ + e + (2*e/u) * a₀ := by
  have hv' : 0 < v := by linarith
  refine (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans ?_
  rw [← norm_real_smul hv',
    smul_sub,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hv'.ne'),smul_smul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (((u*a₀:ℝ):ℂ) • profile F) _).trans ?_
  apply add_le_add
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (D F P (profile F)) _).trans
      (add_le_add ?_ hp)
    rw [← map_sub]
    exact (D F P).le_of_opNorm_le hD _
  · rw [← sub_smul,← Complex.ofReal_mul,← Complex.ofReal_sub,norm_smul,unit,mul_one,
      Complex.norm_real,Real.norm_eq_abs,← sub_mul,abs_mul,abs_sub_comm,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_right hd ha.le

theorem pair (hg : 0 < m-t) (hu : 0 < u) (ht : u^2 = t) (ha : 0 < a₀)
    (hC : 0 < C) (hD : ‖D F P‖ ≤ C)
    (h : Mode F P m t e r x) (hp : ‖D F P (profile F)-((u*a₀:ℝ):ℂ) • profile F‖ ≤ e)
    (he : 4*e ≤ t) (h₁ : 2*e/u ≤ c) (h₂ : 4*e/(m-t) ≤ c)
    (h₃ : C * (4*e/(m-t)) + e + (2*e/u)*a₀ ≤ u/2*c) :
    ∃ (ρ : ℝ) (y : H F), 0 < ρ ∧ IsReal F x ∧ IsReal F y ∧
      D F P x = (ρ:ℂ) • y ∧ K F P y = (ρ:ℂ) • x ∧
      |ρ-u| ≤ c ∧ ‖x-profile F‖ ≤ c ∧ ‖y-(a₀:ℂ) • profile F‖ ≤ c := by
  obtain ⟨hr,hv,hd⟩ := root_bound hu ht he h.value
  obtain ⟨hrx,hry,hx,hy⟩ := companion h hr
  have hb : ‖x-profile F‖ ≤ 4*e/(m-t) := by
    rw [le_div_iff₀ hg,mul_comm]
    exact h.vector
  refine ⟨_,_,Real.sqrt_pos.mpr hr,hrx,hry,hx,hy,hd.trans h₁,hb.trans h₂,?_⟩
  apply le_of_mul_le_mul_left _ (half_pos hu)
  exact (second_bound hu ha hD hp hv hd).trans
    ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb hC.le) le_rfl) le_rfl).trans h₃)

/-- The single operator-norm tolerance chosen before the front. -/
theorem tolerance (hg : 0 < m-t) (hu : 0 < u) (ht : u^2 = t)
    (hc : 0 < c) (C a₀ : ℝ) :
    ∃ e : ℝ, 0 < e ∧ 16*e ≤ m-t ∧ 4*e ≤ t ∧ 2*e/u ≤ c ∧ 4*e/(m-t) ≤ c ∧
      C * (4*e/(m-t)) + e + (2*e/u)*a₀ ≤ u/2*c := by
  have ht' : 0 < t := by rw [← ht]; positivity
  have hn : ∀ᶠ e : ℝ in 𝓝 (0:ℝ), 16*e < m-t ∧ 4*e < t ∧ 2*e/u < c ∧ 4*e/(m-t) < c ∧
      C * (4*e/(m-t)) + e + (2*e/u)*a₀ < u/2*c := by
    repeat' apply Filter.Eventually.and
    all_goals
      apply ContinuousAt.eventually_lt
      · fun_prop
      · exact continuousAt_const
      · simp only [mul_zero,zero_div,zero_add,zero_mul]
        first | exact hg | exact ht' | exact hc | exact mul_pos (half_pos hu) hc
  obtain ⟨e,he,h₀,h₁,h₂,h₃,h₄⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0))
    (hn.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨e,he,h₀.le,h₁.le,h₂.le,h₃.le,h₄.le⟩

theorem actual (ha : 0 < α) (h1 : α < 1) (ht : Tuning α κ) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Front, F.ε ≤ ε →
      let P := Dispersion.input ha h1 zero_le_one κ
      ∃ (ρ : ℝ) (x y : H F), 0 < ρ ∧ IsReal F x ∧ IsReal F y ∧
        D F P x = (ρ:ℂ) • y ∧ K F P y = (ρ:ℂ) • x ∧ |ρ-V α/2| ≤ c ∧
        ‖x-profile F‖ ≤ c ∧ ‖y-(a α κ:ℂ) • profile F‖ ≤ c := by
  obtain ⟨C,hC,hcomp⟩ := PeriodicBandLimit.product ha h1 ht.hz
  have hg : 0 < V α ^ 2 - d α κ*b α κ := by rw [ht.he]; nlinarith [ht.hV]
  have hu := half_pos ht.hV
  have hq : (V α/2)^2 = d α κ*b α κ := by rw [ht.he]; ring
  obtain ⟨ha',heq⟩ := tuning_id ht
  obtain ⟨e,he,hsmall,hlo,h₁,h₂,h₃⟩ := tolerance hg hu hq hc C (a α κ)
  obtain ⟨ε,hε,hb⟩ := hcomp e he
  refine ⟨ε,hε,?_⟩
  intro F hF P
  obtain ⟨hD,hp,hR⟩ := hb F hF
  have herr (x : H F) : ‖error F P (V α^2) (d α κ*b α κ) x‖ ≤ e * ‖x‖ := by
    rw [error_apply]
    simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal] using hR x
  obtain ⟨r,x,hx⟩ := eigen hg he hsmall herr
  have hp' : ‖D F P (profile F)-((V α/2*a α κ:ℝ):ℂ) • profile F‖ ≤ e := by
    rw [heq]
    simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal] using hp
  obtain ⟨ρ,y,hy⟩ := pair hg hu hq ha' hC hD hx hp' hlo h₁ h₂ h₃
  exact ⟨ρ,x,y,hy⟩


open FrozenParam (shear)

/-- A dimension-free estimate of the change of a real matrix element. -/
theorem inner_change {x y z w : H F} (he : e ≤ 1)
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hx : ‖x-z‖ ≤ e) (hy : ‖y-w‖ ≤ e) :
    |⟪x,y⟫_ℝ - ⟪z,w⟫_ℝ| ≤ 3*e := by
  have hp := (norm_nonneg _).trans hx
  have hb : ‖y‖ ≤ 2 := by linarith [norm_le_norm_sub_add y w]
  rw [show ⟪x,y⟫_ℝ - ⟪z,w⟫_ℝ = ⟪x-z,y⟫_ℝ + ⟪z,y-w⟫_ℝ by
    rw [inner_sub_left,inner_sub_right]; ring]
  refine (abs_add_le _ _).trans ?_
  have h₁ := (abs_real_inner_le_norm (x-z) y).trans (mul_le_mul hx hb (norm_nonneg _) hp)
  have h₂ := (abs_real_inner_le_norm z (y-w)).trans
    (mul_le_mul hz hy (norm_nonneg _) zero_le_one)
  linarith

theorem shear_change {z : H F} (he : e ≤ 1) (hε : F.ε ≤ e)
    (hz : ‖z‖ ≤ 1) (hx : ‖x-z‖ ≤ e) :
    |⟪x,shear F x⟫_ℝ - ‖z‖^2| ≤ 7*e := by
  have hp := (norm_nonneg _).trans hx
  have hb : ‖x‖ ≤ 2 := by linarith [norm_le_norm_sub_add x z]
  have hh : ‖shear F x-x‖ ≤ e*2 :=
    ((shear F - 1).le_opNorm x).trans
      (mul_le_mul ((PeriodicBandLimit.shear_error F).trans hε) hb (norm_nonneg _) hp)
  have hv := (abs_real_inner_le_norm x (shear F x-x)).trans
    (mul_le_mul hb hh (norm_nonneg _) zero_le_two)
  rw [inner_sub_right] at hv
  have ht := inner_change he hz hz hx hx
  rw [real_inner_self_eq_norm_sq z] at ht
  exact (abs_sub_le _ ⟪x,x⟫_ℝ _).trans (by linarith)

theorem shear_signs {y : H F} (ha : 0 < a₀) (hb : a₀ < 1)
    (he : e ≤ a₀/10) (hu : e ≤ (1-a₀^2)/32) (hε : F.ε ≤ e)
    (hx : ‖x-profile F‖ ≤ e) (hy : ‖y-(a₀:ℂ) • profile F‖ ≤ e) :
    0 < ⟪y,x⟫_ℝ ∧ ⟪y,shear F y⟫_ℝ < ⟪x,shear F x⟫_ℝ := by
  have hl : e ≤ 1 := by linarith
  have hq : ‖(a₀:ℂ) • profile F‖ = a₀ := by rw [norm_real_smul ha,unit,mul_one]
  have hw := hq.le.trans hb.le
  have hp := inner_change hl hw (unit F).le hy hx
  have hpx : ⟪(a₀:ℂ) • profile F,profile F⟫_ℝ = a₀ := by
    rw [← RCLike.ofReal_eq_complex_ofReal,← RCLike.real_smul_eq_coe_smul,
      real_inner_smul_left,real_inner_self_eq_norm_sq,unit]
    ring
  rw [hpx] at hp
  have h₁ := shear_change hl hε (unit F).le hx
  have h₂ := shear_change hl hε hw hy
  rw [unit] at h₁
  rw [hq] at h₂
  constructor
  · linarith [(abs_le.mp hp).1]
  · nlinarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2]

/-- Both real matrix elements have the signs needed to obtain distinct
Floquet multipliers. The same vectors solve the two physical equations. -/
theorem actual_signs (ha : 0 < α) (h1 : α < 1) (ht : Tuning α κ) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Front, F.ε ≤ ε →
      let P := Dispersion.input ha h1 zero_le_one κ
      ∃ (ρ : ℝ) (x y : H F), 0 < ρ ∧ IsReal F x ∧ IsReal F y ∧
        D F P x = (ρ:ℂ) • y ∧ K F P y = (ρ:ℂ) • x ∧ |ρ-V α/2| ≤ c ∧
        ‖x-profile F‖ ≤ c ∧ ‖y-(a α κ:ℂ) • profile F‖ ≤ c ∧
        0 < ⟪y,x⟫_ℝ ∧ ⟪y,shear F y⟫_ℝ < ⟪x,shear F x⟫_ℝ := by
  have hp := (tuning_id ht).1
  have hb : a α κ < 1 := by
    have hb := ht.hd.trans ht.hb
    have he := Real.sq_sqrt (div_nonneg ht.hd.le hb.le)
    change (a α κ)^2 = _ at he
    nlinarith [(div_lt_one hb).mpr ht.hb]
  have hu : 0 < 1 - a α κ ^ 2 := by nlinarith
  let e := min c (min (a α κ/10) ((1-a α κ ^ 2)/32))
  have he : 0 < e := by unfold e; positivity
  obtain ⟨ε,hε,hA⟩ := actual ha h1 ht he
  refine ⟨min ε e,lt_min hε he,?_⟩
  intro F hF P
  obtain ⟨ρ,x,y,hρ,hrx,hry,hx,hy,hv,hp₁,hp₂⟩ := hA F (hF.trans (min_le_left ..))
  have he' : e ≤ c := min_le_left ..
  refine ⟨ρ,x,y,hρ,hrx,hry,hx,hy,hv.trans he',hp₁.trans he',hp₂.trans he',?_⟩
  exact shear_signs hp hb ((min_le_right ..).trans (min_le_left ..))
    ((min_le_right ..).trans (min_le_right ..)) (hF.trans (min_le_right ..)) hp₁ hp₂

end Gsqg.PeriodicLowMode
