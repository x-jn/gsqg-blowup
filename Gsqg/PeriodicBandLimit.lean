module

public import Gsqg.PeriodicResonance
public import Gsqg.TwoFrontLimit
public import Gsqg.FrozenParam

@[expose] public section

/-!
# Narrow-profile operator limit for the modulation after Lemma 4.1

The Hilbert space is allowed to depend on the profile. The comparison
uses its own normalized vector throughout. All approximation thresholds
are uniform over fronts of the indicated thickness, for fixed frequency
and exponent.
-/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped InnerProductSpace Topology
namespace Gsqg.PeriodicBandLimit
open Weighted WeightedBlock
open FrozenParam (shear coordinate)
open Dispersion (input)

def proj (F : Front) : H F →L[ℂ] H F := rankOne ℂ (profile F) (profile F)

def limit (F : Front) (V d : ℝ) : H F →L[ℂ] H F :=
  V • (1-proj F) + d • proj F

variable (F : Front) {δ : ℝ}

theorem proj_apply (x : H F) : proj F x = ⟪profile F,x⟫_ℂ • profile F := rfl

theorem proj_profile : proj F (profile F) = profile F := by
  rw [proj_apply,inner_self_eq_norm_sq_to_K,unit]
  simp

theorem limit_apply (V d : ℝ) (x : H F) :
    limit F V d x = V • x + (d-V) • proj F x := by
  change V • (x - proj F x) + d • proj F x = _
  rw [smul_sub,sub_smul]
  abel

theorem limit_profile (V d : ℝ) : limit F V d (profile F) = d • profile F := by
  rw [limit_apply,proj_profile,← add_smul]
  simp

theorem close {x : ℝ} (hx : x ∈ plus F) : |x-1| ≤ F.ε :=
  abs_le.mpr ⟨by linarith [show 1-F.ε ≤ x from hx.1],
    by linarith [show x ≤ 1+F.ε from hx.2]⟩

theorem shear_error : ‖shear F - 1‖ ≤ F.ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ F.small.1.le
  intro x
  change ‖mult F (coordinate F) x - x‖ ≤ _
  simpa only [Complex.ofReal_one,one_smul] using
    mult_oscillation F (coordinate F) (a := 1) (fun _ => close F) x

open TwoFrontLimit (base coefficient tolerance model D_approx K_approx)

/-- The two descriptions of the comparison operator agree exactly. -/
theorem model_eq (a t : ℝ) : model F a t = limit F a (a-t) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [TwoFrontLimit.model_split]
  change _ = a • (x - ⟪profile F,x⟫_ℂ • profile F) + (a-t) • (⟪profile F,x⟫_ℂ • profile F)
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal]

theorem tolerance_small (r : Regime) (hδ : 0 < δ) :
    ∃ ε > (0:ℝ), ∀ F : Front, F.ε ≤ ε → tolerance r F ≤ δ ∧ F.ε ≤ δ := by
  have he := ((TwoFrontLimit.tolerance_limit r).eventually (gt_mem_nhds hδ)).and
    (TwoFrontLimit.thickness.eventually (gt_mem_nhds hδ))
  obtain ⟨ε,hε,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (eventually_comap.mp he)
  refine ⟨ε,hε,fun F hF => ?_⟩
  have hh := h (show F.ε ∈ Ioc (0:ℝ) ε from ⟨F.small.1,hF⟩) F rfl
  exact ⟨hh.1.le,hh.2.le⟩

open PeriodicResonance (V d b Tuning)

variable {α κ : ℝ} (ha : 0 < α) (h1 : α < 1)

theorem approx (hk : 0 < κ) {c : ℝ} (hc : 0 < c) :
    ∃ ε > (0:ℝ), ∀ F : Front, F.ε ≤ ε →
      let P := input ha h1 zero_le_one κ
      ‖D F P - limit F (V α) (d α κ)‖ ≤ c ∧
      ‖K F P - limit F (V α) (b α κ)‖ ≤ c ∧ ‖shear F - 1‖ ≤ c := by
  let r := Dispersion.regime ha h1 zero_le_one κ
  have hv : base r.α + r.B = V α := by
    change base α + 1 = V α
    rw [← TwoFrontLimit.base_eq ha h1,coefficient,FrozenKernel.G_origin,V]
    ring
  have hd : V α - coefficient r.α r.κ 1 = d α κ := by
    simp only [coefficient,r,Dispersion.regime,ite_eq_left hk,d]
    ring
  have hb : V α - coefficient r.α r.κ (-1) = b α κ := by
    simp only [coefficient,r,Dispersion.regime,ite_eq_left hk,b]
    ring
  obtain ⟨ε,hε,h⟩ := tolerance_small r hc
  refine ⟨ε,hε,?_⟩
  intro F he
  obtain ⟨hu,hs⟩ := h F he
  have hD := (D_approx F r).trans hu
  have hK := (K_approx F r).trans hu
  rw [model_eq,hv,hd] at hD
  rw [model_eq,hv,hb] at hK
  exact ⟨hD,hK,(shear_error F).trans hs⟩

theorem proj_contracts (x : H F) : ‖proj F x‖ ≤ ‖x‖ := by
  rw [proj_apply,norm_smul,unit,mul_one]
  exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans_eq (by rw [unit,one_mul])

theorem limit_norm (v r : ℝ) : ‖limit F v r‖ ≤ |v|+|r| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖v • Coercivity.cut (profile F) x + r • proj F x‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Coercivity.cut_contracts (unit F) _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (proj_contracts F _) (abs_nonneg _))

theorem proj_sq (x : H F) : proj F (proj F x) = proj F x := by
  rw [proj_apply F x,map_smul,proj_profile]

theorem proj_limit (v r : ℝ) (x : H F) :
    proj F (limit F v r x) = r • proj F x := by
  rw [limit_apply,map_add,ContinuousLinearMap.map_smul_of_tower,ContinuousLinearMap.map_smul_of_tower,proj_sq,← add_smul]
  simp

theorem limit_mul (v r t : ℝ) (x : H F) :
    limit F v t (limit F v r x) =
      v^2 • x + (((r*t-v^2 : ℝ):ℂ) * ⟪profile F,x⟫_ℂ) • profile F := by
  rw [limit_apply F v t,proj_limit,limit_apply,smul_add,smul_smul,smul_smul,smul_smul,
    add_assoc,← add_smul,show v*(r-v)+(t-v)*r = r*t-v^2 by ring,← sq,proj_apply,
    mul_smul]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal]

theorem product_error {D K : H F →L[ℂ] H F} {v r t C : ℝ}
    (hd : ‖D-limit F v r‖ ≤ δ) (hk : ‖K-limit F v t‖ ≤ δ)
    (hC : ‖D‖ ≤ C) (x : H F) :
    ‖K (D x) - limit F v t (limit F v r x)‖ ≤
      δ * (C + (|v|+|t|)) * ‖x‖ := by
  have h := (norm_nonneg _).trans hd
  calc
    _ ≤ ‖(K-limit F v t) (D x)‖ + ‖limit F v t ((D-limit F v r) x)‖ := by
      change _ ≤ ‖K (D x) - limit F v t (D x)‖ + ‖limit F v t (D x - limit F v r x)‖
      rw [map_sub]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ * (C*‖x‖) + (|v|+|t|) * (δ*‖x‖) := by
      refine add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
        ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      · exact mul_le_mul hk ((D.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hC (norm_nonneg _))) (norm_nonneg _) h
      · exact mul_le_mul (limit_norm F v t) (((D-limit F v r).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Composition in the original coordinates. The operator norm bound on D
is chosen before the approximation tolerance. -/
theorem product (hk : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ c > (0:ℝ),
    ∃ ε > (0:ℝ), ∀ F : Front, F.ε ≤ ε →
      let P := input ha h1 zero_le_one κ
      ‖D F P‖ ≤ C ∧ ‖D F P (profile F) - d α κ • profile F‖ ≤ c ∧
      ∀ x, ‖K F P (D F P x) - ((V α)^2 • x +
        (((d α κ*b α κ - (V α)^2:ℝ) : ℂ) * ⟪profile F,x⟫_ℂ) • profile F)‖ ≤ c*‖x‖ := by
  let C := 1 + (|V α| + |d α κ|)
  have hC : 0 < C := by unfold C; positivity
  let J := C + (|V α|+|b α κ|)
  have hJ : 0 < J := by unfold J; positivity
  refine ⟨C,hC,?_⟩
  intro c hc
  let δ := min 1 (min c (c / J))
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨ε,hε,h⟩ := approx ha h1 hk hp
  refine ⟨ε,hε,?_⟩
  intro F he P
  obtain ⟨hd,hk',_⟩ := h F he
  have hD : ‖D F P‖ ≤ C := by
    exact (norm_le_norm_sub_add (D F P) (limit F (V α) (d α κ))).trans
      (add_le_add (hd.trans (min_le_left ..)) (limit_norm ..))
  refine ⟨hD,?_,?_⟩
  · rw [← limit_profile F (V α) (d α κ)]
    have hi := (D F P - limit F (V α) (d α κ)).le_opNorm (profile F)
    rw [unit,mul_one] at hi
    exact hi.trans (hd.trans ((min_le_right ..).trans (min_le_left ..)))
  intro x
  rw [← limit_mul]
  exact (product_error F hd hk' hD x).trans
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ hJ).mp
      ((min_le_right ..).trans (min_le_right ..))) (norm_nonneg _))

theorem family_eq (hk : 0 < κ) {B : ℝ} (hb : 0 ≤ B) (s : ℝ) :
    FrozenParam.family F ha h1 s (κ,B) =
      difference F (U F (input ha h1 hb κ)) (kernel F (input ha h1 hb κ).G s) := by
  have h := FrozenParam.family_physical F (Dispersion.regime ha h1 hb κ) s
  rw [show (Dispersion.regime ha h1 hb κ).κ = κ by simp [Dispersion.regime,hk]] at h
  exact h

theorem affine (hk : 0 < κ) {B : ℝ} (hb : 0 ≤ B) :
    let P := input ha h1 hb κ
    let P₀ := input ha h1 zero_le_one κ
    D F P - D F P₀ = (B - 1) • shear F ∧ K F P - K F P₀ = (B - 1) • shear F := by
  intro P P₀
  have h (s : ℝ) :
      difference F (U F P) (kernel F P.G s) - difference F (U F P₀) (kernel F P₀.G s) =
        (B-1) • shear F := by
    rw [← family_eq F ha h1 hk hb s,← family_eq F ha h1 hk zero_le_one s]
    rw [show (B-1) • shear F = B • shear F - (1:ℝ) • shear F from sub_smul B 1 (shear F)]
    simp only [FrozenParam.family]
    abel
  exact ⟨h 1,h (-1)⟩

theorem derivative (κ : ℝ) :
    HasDerivAt (fun B => FrozenParam.family F ha h1 1 (κ,B)) (shear F) 1 ∧
    HasDerivAt (fun B => FrozenParam.family F ha h1 (-1) (κ,B)) (shear F) 1 ∧
    ‖shear F - 1‖ ≤ F.ε :=
  ⟨FrozenParam.family_deriv_shear F ha h1 1 κ 1,
   FrozenParam.family_deriv_shear F ha h1 (-1) κ 1,shear_error F⟩

end Gsqg.PeriodicBandLimit
