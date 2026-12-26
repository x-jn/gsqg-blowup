module

public import Gsqg.HeatVelocity
public import Gsqg.Plane.Local.Basic

/-!
# Heat kernel increments on the entire positive time axis

At short times the two first derivatives are separately integrable with
the Mellin weight. At long times we use cancellation before taking the
spatial integral. The resulting extra half power makes the integral
converge at infinity for every positive exponent.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped Real

namespace Gsqg.Plane.Torus

open HeatKernel HeatBound

local instance pointHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

private theorem radius_sub (x y : Point) :
    Kernel.radius y - Kernel.radius x ≤ Kernel.radius (x-y) := by
  have he (z : Point) : Kernel.radius z = ‖Local.L z‖ := by
    simp [Kernel.radius, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [he, he, he, map_sub, norm_sub_rev]
  exact norm_sub_norm_le _ _

private theorem exp_increment {r s d t : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (hd : s-r ≤ d) (ht : 0 < t) :
    r * |exp (-(r^2 / (4*t))) - exp (-(s^2 / (4*t)))| +
      d * exp (-(s^2 / (4*t))) ≤ 6*d*exp (-(r^2 / (8*t))) := by
  let a := r^2 / (4*t)
  let b := s^2 / (4*t)
  have ha : 0 ≤ a := by unfold a; positivity
  have hd' : 0 ≤ d := (sub_nonneg.mpr hrs).trans hd
  have hab : a ≤ b := div_le_div_of_nonneg_right (pow_le_pow_left₀ hr hrs 2) (by positivity)
  have he := exp_le_exp.mpr (neg_le_neg hab)
  have h : r * (1 - exp (a-b)) ≤ (3*a+1) * d := by
    rcases le_total r d with h | h
    · refine (mul_le_of_le_one_right hr (sub_le_self _ (exp_pos _).le)).trans ?_
      exact h.trans (le_mul_of_one_le_left hd' (by linarith only [ha]))
    have h₁ : 1 - exp (a-b) ≤ b-a := by linarith only [add_one_le_exp (a-b)]
    have h₂ : r*(b-a) ≤ 3*a*d := by
      have hb : (s-r)*(s+r) ≤ d*(3*r) :=
        mul_le_mul hd (by linarith only [hd,h]) (by linarith only [hr,hrs]) hd'
      rw [show b-a = (s-r)*(s+r)/(4*t) by unfold a b; ring]
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by positivity))
        hr).trans_eq ?_
      unfold a
      ring
    exact ((mul_le_mul_of_nonneg_left h₁ hr).trans h₂).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd')
  change r * |exp (-a) - exp (-b)| + d * exp (-b) ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr he),
    show exp (-a) - exp (-b) = (1 - exp (a-b)) * exp (-a) by
      rw [sub_mul, one_mul, ← exp_add, show a-b + -a = -b by ring], ← mul_assoc]
  refine (add_le_add (mul_le_mul_of_nonneg_right h (exp_pos _).le)
    (mul_le_mul_of_nonneg_left he hd')).trans ?_
  calc
    _ = (3*a+2) * d * exp (-a) := by ring
    _ ≤ 6 * exp (a/2) * d * exp (-a) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hd') (exp_pos _).le
      linarith only [add_one_le_exp (a/2)]
    _ = _ := by
      rw [mul_right_comm (6:ℝ), mul_assoc, ← exp_add]
      congr 2
      unfold a
      ring

private theorem heatD_ordered {t : ℝ} {v x y : Point} (ht : 0 < t) (hv : UnitDirection v)
    (hxy : Kernel.radius x ≤ Kernel.radius y) :
    ‖heatD t v x - heatD t v y‖ ≤
      6 * Kernel.radius (x-y) / t * heat (2*t) x := by
  let a := x.1*v.1 + x.2*v.2
  let b := y.1*v.1 + y.2*v.2
  let A := exp (-(Kernel.radius x ^ 2 / (4*t)))
  let B := exp (-(Kernel.radius y ^ 2 / (4*t)))
  have h₁ : |a| ≤ Kernel.radius x := dot_le hv x
  have h₂ : |a-b| ≤ Kernel.radius (x-y) := by
    rw [show a-b = (x-y).1*v.1 + (x-y).2*v.2 by
      simp only [a,b,Prod.fst_sub,Prod.snd_sub]; ring]
    exact dot_le hv (x-y)
  have h₃ : |a*A-b*B| ≤ 6 * Kernel.radius (x-y) * exp (-(Kernel.radius x^2/(8*t))) := by
    rw [show a*A-b*B = a*(A-B)+(a-b)*B by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < B from exp_pos _)]
    exact (add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
      (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le)).trans
        (exp_increment (sqrt_nonneg _) hxy (radius_sub x y) ht)
  have h₄ : heatD t v x - heatD t v y = -(a*A-b*B) / (8*π*t^2) := by
    unfold heatD heat a b A B
    field_simp
    ring
  rw [h₄, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 8*π*t^2)]
  refine (div_le_div_of_nonneg_right h₃ (by positivity)).trans_eq ?_
  rw [heat, show 4 * (2*t) = 8*t by ring]
  field_simp
  ring

private theorem heatD_difference {t : ℝ} {v : Point} (ht : 0 < t) (hv : UnitDirection v)
    (x y : Point) :
    ‖heatD t v x - heatD t v y‖ ≤
      6 * Kernel.radius (x-y) / t * (heat (2*t) x + heat (2*t) y) := by
  have hc : 0 ≤ 6 * Kernel.radius (x-y) / t := by unfold Kernel.radius; positivity
  rcases le_total (Kernel.radius x) (Kernel.radius y) with h | h
  · exact (heatD_ordered ht hv h).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (heat_nonneg (by positivity) _)) hc)
  have hrad : Kernel.radius (y-x) = Kernel.radius (x-y) := by
    rw [← neg_sub x y]
    simp only [Kernel.radius, Prod.fst_neg, Prod.snd_neg, neg_sq]
  rw [norm_sub_rev]
  have he := heatD_ordered ht hv h
  rw [hrad] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (heat_nonneg (by positivity) _)) hc)

private theorem short_norm {t : ℝ} {v : Point} (ht : 0 < t)
    (hv : UnitDirection v) (x : Point) :
    (∫ y, ‖heatD t v (x-y) - heatD t v (0-y)‖) ≤ 4 / √t := by
  obtain ⟨hi,hb⟩ := heatD_integrable ht hv
  have hx := hi.comp_sub_left x
  have hz := hi.comp_sub_left 0
  have hsum : Integrable (fun y => ‖heatD t v (x-y)‖ + ‖heatD t v (0-y)‖) :=
    hx.norm.add hz.norm
  refine (integral_mono (hx.sub hz).norm hsum (fun _ => norm_sub_le _ _)).trans ?_
  rw [integral_add hx.norm hz.norm, integral_sub_left_eq_self (fun y => ‖heatD t v y‖) volume x,
    integral_sub_left_eq_self (fun y => ‖heatD t v y‖) volume 0]
  exact (add_le_add hb hb).trans_eq (by ring)

private theorem long_norm {t : ℝ} {v : Point} (ht : 0 < t)
    (hv : UnitDirection v) (x : Point) :
    (∫ y, ‖heatD t v (x-y) - heatD t v (0-y)‖) ≤ 12 * Kernel.radius x / t := by
  have hi := (heatD_integrable ht hv).1
  obtain ⟨hh,hb⟩ := heat_mass (by positivity : 0 < 2*t)
  have hx := hh.comp_sub_left x
  have hz := hh.comp_sub_left 0
  have hsum : Integrable (fun y => 6 * Kernel.radius x / t *
      (heat (2*t) (x-y) + heat (2*t) (0-y))) :=
    (hx.add hz).const_mul _
  refine (integral_mono ((hi.comp_sub_left x).sub' (hi.comp_sub_left 0)).norm
    hsum ?_).trans_eq ?_
  · intro y
    have he := heatD_difference ht hv (x-y) (0-y)
    rw [sub_sub_sub_cancel_right, sub_zero] at he
    exact he
  rw [integral_const_mul, integral_add hx hz, integral_sub_left_eq_self (heat (2*t)) volume x,
    integral_sub_left_eq_self (heat (2*t)) volume 0, hb]
  ring

/-- Absolute convergence precedes exchanging the spatial and time integrals.
The derivative must be differenced before using the large-time estimate. -/
theorem heatD_increment_integrable {α : ℝ} {v : Point} (ha : 0 < α) (hu : α < 1)
    (hv : UnitDirection v) (x : Point) :
    Integrable (fun p : ℝ × Point => p.1 ^ (-α/2) *
      (heatD p.1 v (x-p.2) - heatD p.1 v (0-p.2)))
      ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  let F := fun p : ℝ × Point => p.1 ^ (-α/2) *
    (heatD p.1 v (x-p.2) - heatD p.1 v (0-p.2))
  have hm : Measurable F := by unfold F heatD heat Kernel.radius; fun_prop
  change Integrable F _
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have hi := (heatD_integrable (show 0 < t from ht) hv).1
    exact ((hi.comp_sub_left x).sub' (hi.comp_sub_left 0)).const_mul (t ^ (-α/2))
  have hm' : Measurable (fun t : ℝ => ∫ z, ‖F (t,z)‖) :=
    (hm.stronglyMeasurable.norm.integral_prod_right' (ν := volume)).measurable
  rw [← IntegrableOn, ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
    integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun t : ℝ => t ^ (-α/2-1/2)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo,
        intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      linarith
    refine (hi.mul_const 4).mono' hm'.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    have ht' : 0 < t := ht.1
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [F, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht'.le _),
      integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (short_norm ht' hv x)
      (Real.rpow_nonneg ht'.le _)).trans_eq ?_
    rw [sqrt_eq_rpow, Real.rpow_sub ht']
    ring
  · have hi := integrableOn_Ioi_rpow_of_lt (show -α/2-1 < -1 by linarith) zero_lt_one
    refine (hi.mul_const (12 * Kernel.radius x)).mono' hm'.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [F, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht'.le _),
      integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (long_norm ht' hv x)
      (Real.rpow_nonneg ht'.le _)).trans_eq ?_
    rw [Real.rpow_sub_one ht'.ne']
    ring

end Gsqg.Plane.Torus
