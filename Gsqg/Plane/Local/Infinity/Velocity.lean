module

public import Gsqg.Plane.Local.Infinity.FirstTime

/-!
# The deformation rate at a potential first contact

The weighted gradient bound gives a linear modulus for increments with
one endpoint fixed. The near radius is proportional to the weight at
that endpoint. The far part uses just the transported amplitude.
-/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Gsqg.Plane.Local.Infinity

variable {A R M α S t : ℝ} {f : Data} {θ : ScalarPath} {u : VectorPath} {x : E}

def modulus (M : ℝ) : ℝ := 4*M+2

def coefficient (α M : ℝ) : ℝ := gradientConstant α * M^(1-α)

theorem coefficient_nonneg (ha : 0 < α) (hb : α < 1) (hM : 0 ≤ M) :
    0 ≤ coefficient α M :=
  mul_nonneg (gradientConstant_nonneg ha hb) (Real.rpow_nonneg hM _)

theorem fixed_increment (hA : 0 ≤ A) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hm : ∀ z, ‖θ t z‖ ≤ M)
    (hw : 0 < weight A R t x) (hs : ∀ y, score A R θ t y ≤ 1) (y : E) :
    ‖θ t y - θ t x‖ ≤ (modulus M / weight A R t x) * ‖y - x‖ := by
  by_cases hy : y ∈ ball x (weight A R t x / 2)
  · refine Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => ((θ t).smooth 1).differentiable (by simp) z)
      ?_ (convex_ball x (weight A R t x / 2)) (mem_ball_self (half_pos hw)) hy
    intro z hz
    rw [mem_ball,dist_eq_norm] at hz
    have hl : weight A R t x ≤ 2 * weight A R t z := by
      linarith only [hz,weight_step (R := R) hA ht x z]
    have hd := hs z
    unfold score at hd
    rw [le_div_iff₀ hw,modulus]
    linarith only [hM,hd,mul_le_mul_of_nonneg_right hl (norm_nonneg (fderiv ℝ (θ t) z))]
  · rw [mem_ball,dist_eq_norm,not_lt] at hy
    refine (norm_sub_le _ _).trans ((add_le_add (hm y) (hm x)).trans ?_)
    rw [div_mul_eq_mul_div,le_div_iff₀ hw,modulus]
    linarith only [mul_le_mul_of_nonneg_left hy hM,norm_nonneg (y-x)]

theorem contact_deformation (ha : 0 < α) (hb : α < 1)
    (h : Solves α f S θ u) (hA : 0 ≤ A) (ht : t ∈ Icc 0 S)
    (hw : 0 < weight A R t x) (hs : ∀ y, score A R θ t y ≤ 1) :
    weight A R t x * ‖fderiv ℝ (u t) x‖ ≤
      coefficient α (datumSize α f) * (weight A R t x + modulus (datumSize α f)) := by
  let M := datumSize α f
  have hM : 0 ≤ M := datumSize_nonneg ha hb f
  have hm : ∀ z, ‖θ t z‖ ≤ M := fun z =>
    (scalar_le_datumSize α _ z).trans_eq (datumSize_conserved ha hb h ht)
  let L := modulus M / weight A R t x
  have hL : 0 ≤ L := by unfold L modulus; positivity
  have hp : L^α ≤ 1 + L := by
    rcases le_total L 1 with hl | hl
    · exact (Real.rpow_le_one hL hl ha.le).trans (le_add_of_nonneg_right hL)
    · exact (Real.rpow_le_rpow_of_exponent_le hl hb.le).trans
        ((Real.rpow_one _).trans_le (le_add_of_nonneg_left one_pos.le))
  have hv : ‖fderiv ℝ (u t) x‖ ≤ coefficient α M * L^α := by
    rw [(h.law t ht).eq_velocity,(hasFDerivAt_velocity ha hb (θ t) x).fderiv]
    exact norm_centeredDerivative_le ha hb (θ t).continuous.measurable hm hL
      (fixed_increment hA ht.1 hM hm hw hs)
  refine (mul_le_mul_of_nonneg_left (hv.trans
    (mul_le_mul_of_nonneg_left hp (coefficient_nonneg ha hb hM))) hw.le).trans_eq ?_
  change _ = coefficient α M * (weight A R t x + modulus M)
  unfold L
  field_simp

end Gsqg.Plane.Local.Infinity
