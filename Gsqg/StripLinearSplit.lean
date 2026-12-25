module

public import Gsqg.StripLinearLow

@[expose] public section

/-!
# Vertical derivative bounds for the strip linear step

Use the graph estimates at orders zero and one without a lower frequency
cutoff. The early interval costs powers of Q. The late estimates use the
two weight transfers in (st:w2) and the linear gain from (st:abs).
-/

noncomputable section
open Set MeasureTheory
open Gsqg.Weighted (Front both)
open Gsqg.VerticalJet (Jet coord component)
open Gsqg.GraphDuhamel (constant constant_norm)
open Gsqg.GraphFront (phi cost Solution)
open Gsqg.GraphBounds (weightedNorm)
open Gsqg.StripLinearLow (weight second slot fv)
open Gsqg.EvolutionFrozen (radius radius_pos)
open Gsqg.EvolutionPhysical (Slab)
open scoped Gsqg.GraphFront

namespace Gsqg.StripLinearSplit

section Integral
variable {a b m k M : ℝ} {ρ : ℝ → ℝ}

theorem integrate (hab : a ≤ b) (hk : 0 ≤ k) (hm : 0 < m) (hM : 0 ≤ M)
    (hs : ∀ t ∈ Icc a b, m*(b-t) ≤ ρ t - ρ b)
    {g : ℝ → ℝ} (hg : ∀ t ∈ Icc a b, Real.exp (ρ t*k) * |g t| ≤ (1+k)*M) :
    Real.exp (ρ b*k) * (∫ t in a..b, g t) ≤ (b-a + 1/m)*M := by
  let d := fun t => k * Real.exp (m * (t-b) * k)
  have hi : IntervalIntegrable d volume a b :=
    (show Continuous d by unfold d; fun_prop).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun t => (1+d t)*M) volume a b :=
    (intervalIntegrable_const.add hi).mul_const M
  rw [← intervalIntegral.integral_const_mul]
  refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le
    hab ?_ hc).trans ?_)
  · refine .of_forall fun t ht => ?_
    let z := Real.exp (m*(t-b)*k)
    have hp : 0 < z := Real.exp_pos _
    have hz : z ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr ht.2)) hk)
    have he : Real.exp (ρ b*k) ≤ z * Real.exp (ρ t*k) := by
      unfold z
      rw [← Real.exp_add, Real.exp_le_exp, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [hs t (Ioc_subset_Icc_self ht)]) hk
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hg t (Ioc_subset_Icc_self ht)) hp.le).trans ?_
    change z*((1+k)*M) ≤ (1+k*z)*M
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hM
  · rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add intervalIntegrable_const hi,
      intervalIntegral.integral_const, smul_eq_mul,mul_one]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (GraphDuhamel.exp_gain a b k hm)) hM

theorem piece (hab : a ≤ b) (hk : 0 ≤ k) (hm : 0 < m) (hM : 0 ≤ M)
    (hs : ∀ t ∈ Icc a b, m*(b-t) ≤ ρ t - ρ b) {g : ℝ → ℝ}
    {x y : ℝ} (hx : 0 ≤ x) (h : |y-x| ≤ ∫ t in a..b, g t)
    (hg : ∀ t ∈ Icc a b, Real.exp (ρ t*k) * |g t| ≤ (1+k)*M) :
    Real.exp (ρ b*k)*y ≤ Real.exp (ρ a*k)*x + (b-a + 1/m)*M := by
  have he : ρ b ≤ ρ a := by
    linarith [hs a (left_mem_Icc.mpr hab),mul_nonneg hm.le (sub_nonneg.mpr hab)]
  have hy := sub_le_iff_le_add'.mp ((le_abs_self _).trans h)
  refine (mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right he hk)) hx) (integrate hab hk hm hM hs hg)

end Integral

section Pointwise
variable {R A D x y z u e l k B α q : ℝ}

private theorem zero_factor (hR : 1 ≤ R) (hk : 0 < k) (hl : 0 < l) (hlR : l ≤ R)
    (hα : 0 < α) (h1 : α < 1) (hc : |u| ≤ R)
    (he : 0 ≤ e) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hX : e*x ≤ A) (hN : e*(y+q*z) ≤ D) (hq : l*k ≤ (1+k)*R^2*q)
    {v : ℝ} (hv : |v| ≤ y+z) :
    e * |u * (l*k)^α * x + l*k*v| ≤ (1+k)*(R^2*(A+D)) := by
  have hr := zero_lt_one.trans_le hR
  have hp := mul_pos hl hk
  have hpow : (l*k)^α ≤ R*(1+k) := by
    rcases le_total (l*k) 1 with h|h
    · exact (Real.rpow_le_one hp.le h hα.le).trans
        (one_le_mul_of_one_le_of_one_le hR (by linarith))
    exact (Real.rpow_le_self_of_one_le h h1.le).trans
      ((mul_le_mul_of_nonneg_right hlR hk.le).trans
        (mul_le_mul_of_nonneg_left (by linarith) hr.le))
  have hlin : l*k ≤ (1+k)*R^2 := by
    rw [mul_comm (1+k)]
    exact mul_le_mul (hlR.trans (by nlinarith : R ≤ R^2)) (by linarith) hk.le (sq_nonneg _)
  have hpw : |u| *(l*k)^α ≤ (1+k)*R^2 :=
    (mul_le_mul hc hpow (by positivity) hr.le).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) he).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hp.le _),abs_of_nonneg hx,
    abs_mul,abs_of_pos hp]
  have haa := mul_le_mul_of_nonneg_left (add_le_add hX hN)
    (show 0 ≤ (1+k)*R^2 by positivity)
  refine le_trans ?_ (haa.trans_eq (by ring))
  have hn : l*k*|v| ≤ (1+k)*R^2*y + (1+k)*R^2*q*z := by
    refine (mul_le_mul_of_nonneg_left hv hp.le).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hlin hy) (mul_le_mul_of_nonneg_right hq hz)
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hpw hx) hn)
    he).trans_eq (by ring)

private theorem first_factor (hR : 1 ≤ R) (hk : 0 < k) (hl : 0 < l) (hlR : l ≤ R)
    (hB : 0 ≤ B) (hBR : 1+B ≤ R) (hc : |u| ≤ R)
    (he : 0 ≤ e) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : e*x ≤ A) (hN : e*y ≤ D) :
    e * |u * (l*k*(1+B)*x) + l*k*y| ≤ (1+k)*(R^3*(A+D)) := by
  have hr := zero_lt_one.trans_le hR
  have h3 : R ≤ R^3 := by simpa using pow_le_pow_right₀ hR (by norm_num : 1 ≤ (3:ℕ))
  have hlin : l*k ≤ (1+k)*R^3 := by
    rw [mul_comm (1+k)]
    exact mul_le_mul (hlR.trans h3) (by linarith) hk.le (by positivity)
  have hpw : |u| * (l*k*(1+B)) ≤ (1+k)*R^3 :=
    (mul_le_mul hc (mul_le_mul (mul_le_mul hlR (show k ≤ 1+k by linarith)
      hk.le hr.le) hBR (by positivity) (by positivity)) (by positivity) hr.le).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) he).trans ?_
  rw [abs_mul,abs_of_nonneg (show 0 ≤ l*k*(1+B)*x by positivity),
    abs_of_nonneg (show 0 ≤ l*k*y by positivity),← mul_assoc |u|]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hpw hx)
    (mul_le_mul_of_nonneg_right hlin hy)) he).trans ?_
  exact le_trans (le_of_eq (by ring : e * ((1+k)*R^3*x + (1+k)*R^3*y) =
      (1+k)*(R^3*(e*x+e*y))))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hX hN)
      (by positivity)) (by positivity))

end Pointwise

section Graph
variable {F : Front} {α k a c s R m A D : ℝ} {ha : 0 < α} {h1 : α < 1}
    {lam B ρ q : ℝ → ℝ} {f N : ℝ → Jet (both F) 1} {z : ℝ → ℂ}

def val (i : Fin 2) (x : Jet (both F) 1) := ‖coord (both F) 1 i x‖

theorem constant_d (u : ℂ) : coord (both F) 1 1 (constant F u) = 0 := by
  ext y : 1
  change coord (both F) 1 1 (u • VerticalJet.ofContDiffOn (both F) 1
    (GraphFront.unique_diff F) (fun _ => 1) contDiffOn_const) y = 0
  simp [iteratedDerivWithin_const]

structure Graph (ha : 0 < α) (h1 : α < 1) (k a : ℝ)
    (lam B : ℝ → ℝ) (f N : ℝ → Jet (both F) 1) (z : ℝ → ℂ) : Prop where
  positive : ∀ t ∈ Icc a 0, 0 < lam t
  nonnegative : ∀ t ∈ Icc a 0, 0 ≤ B t
  continuous : ContinuousOn lam (Icc a 0)
  continuousB : ContinuousOn B (Icc a 0)
  pos : 0 < k
  regular : IntervalIntegrable N volume a 0
  scalar : IntervalIntegrable z volume a 0
  solution : Solution F 1 ha h1 (fun t => lam t*k) B
    (N + fun t => constant F (z t)) a 0 a (f a) f

namespace Graph
variable (g : Graph ha h1 k a lam B f N z)
include g

theorem zero_piece (hc : c ∈ Icc a 0) (hs : s ∈ Icc c 0)
    (hm : 0 < m) (hρ : ∀ t ∈ Icc c s, m*(s-t) ≤ ρ t - ρ s)
    (hR : 1 ≤ R) (hG : |FrozenKernel.g α * Real.sqrt 2| ≤ R)
    (hl : ∀ t ∈ Icc c s, lam t ≤ R)
    (hq : ∀ t ∈ Icc c s, lam t*k ≤ (1+k)*R^2*q t)
    (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hx : ∀ t ∈ Icc c s, Real.exp (ρ t*k)*weightedNorm (phi F) (f t) ≤ A)
    (hn : ∀ t ∈ Icc c s, Real.exp (ρ t*k)*(val 0 (N t)+q t*‖z t‖) ≤ D) :
    Real.exp (ρ s*k)*val 0 (f s) ≤ Real.exp (ρ c*k)*val 0 (f c) + (s-c+1/m)*(R^2*(A+D)) := by
  have hi := g.solution.zero_order (fun t ht => mul_pos (g.positive t ht) g.pos)
    (g.continuous.mul continuousOn_const)
    g.nonnegative g.continuousB
    (GraphDuhamel.source_input g.regular g.scalar) hc (Icc_subset_Icc_left hc.1 hs) hs.1
  refine piece hs.1 g.pos.le hm (by positivity) hρ (norm_nonneg _) hi ?_
  intro t ht
  have ht' := Icc_subset_Icc hc.1 hs.2 ht
  refine zero_factor hR g.pos (g.positive t ht') (hl t ht) ha h1 hG
    (Real.exp_pos _).le (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _) (hx t ht) (hn t ht)
    (hq t ht) ?_
  rw [abs_of_nonneg (norm_nonneg _),Pi.add_apply,map_add]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    ((VerticalJet.norm_coord_le _ _ _ _).trans_eq (constant_norm _)))

theorem first_piece (hc : c ∈ Icc a 0) (hs : s ∈ Icc c 0)
    (hm : 0 < m) (hρ : ∀ t ∈ Icc c s, m*(s-t) ≤ ρ t - ρ s)
    (hR : 1 ≤ R) (hG : |cost F 1 ha h1 1| ≤ R)
    (hl : ∀ t ∈ Icc c s, lam t ≤ R)
    (hb : ∀ t ∈ Icc c s, 1+B t ≤ R)
    (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hx : ∀ t ∈ Icc c s, Real.exp (ρ t*k)*val 0 (f t) ≤ A)
    (hn : ∀ t ∈ Icc c s, Real.exp (ρ t*k)*val 1 (N t) ≤ D) :
    Real.exp (ρ s*k)*val 1 (f s) ≤ Real.exp (ρ c*k)*val 1 (f c) + (s-c+1/m)*(R^3*(A+D)) := by
  have hi := g.solution.first_order (fun t ht => mul_pos (g.positive t ht) g.pos)
    (g.continuous.mul continuousOn_const)
    g.nonnegative g.continuousB
    (GraphDuhamel.source_input g.regular g.scalar) hc (Icc_subset_Icc_left hc.1 hs) hs.1 le_rfl
  have hcomp : component (both F) 1 1 = coord (both F) 1 1 := VerticalJet.component_eq _ _ le_rfl
  simp only [hcomp, Pi.add_apply, map_add, constant_d,add_zero] at hi
  refine piece hs.1 g.pos.le hm (by positivity) hρ (norm_nonneg _) hi ?_
  intro t ht
  have ht' := Icc_subset_Icc hc.1 hs.2 ht
  exact first_factor hR g.pos (g.positive t ht') (hl t ht) (g.nonnegative t ht')
    (hb t ht) hG (Real.exp_pos _).le (norm_nonneg _) (norm_nonneg _) (hx t ht) (hn t ht)

end Graph
end Graph


section Weights
variable {Q μ T h r₀ ω δ s u : ℝ} {n₆ n₇ : ℕ}

/-- Denominators in the two graph seminorms, with the late value at -T. -/
def denom (Q μ T h r₀ ω : ℝ) (n₇ i : ℕ) (t : ℝ) :=
  weight T h r₀ ω t * (if t < -T then Q^((1+i)*n₇) else slot Q μ T h r₀ n₇ i t)

structure Weights (Q μ T h r₀ ω δ : ℝ) (n₆ n₇ : ℕ) : Prop where
  large : 1 ≤ Q
  pos : 0 < μ
  mono : 0 ≤ h
  amp : 0 < r₀
  endpoint : ω = Q^n₆ * radius h r₀ (-T)
  sep : 1+Q^n₆ ≤ 2*μ^2*Q^n₇
  square : ∀ s ∈ Icc (-T) 0, second T h r₀ ω δ s ≤ 4*r₀*radius h r₀ s

namespace Weights
variable (w : Weights Q μ T h r₀ ω δ n₆ n₇)
include w

theorem omega : 0 < ω := by
  rw [w.endpoint]
  exact mul_pos (pow_pos (zero_lt_one.trans_le w.large) _) (radius_pos w.amp _ _)

theorem low (t : ℝ) : ω ≤ weight T h r₀ ω t := by
  unfold weight
  split
  · exact le_rfl
  exact le_add_of_nonneg_left (radius_pos w.amp _ _).le

theorem high (ht : s ≤ -T) : weight T h r₀ ω s ≤ 2*ω := by
  have he : radius h r₀ (-T) ≤ ω := by
    rw [w.endpoint]
    exact le_mul_of_one_le_left (radius_pos w.amp _ _).le (one_le_pow₀ w.large)
  rcases ht.eq_or_lt with rfl|ht
  · simp only [weight,lt_self_iff_false,ite_false]
    linarith
  rw [weight,ite_eq_left ht]
  linarith [w.omega]

theorem rad (hu : u ≤ s) : radius h r₀ u ≤ radius h r₀ s :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu w.mono)) w.amp.le

theorem inc (hu : -T ≤ u) (hs : u ≤ s) : weight T h r₀ ω u ≤ weight T h r₀ ω s := by
  rw [weight,weight,ite_eq_right (not_lt.mpr hu),ite_eq_right (not_lt.mpr (hu.trans hs))]
  exact add_le_add (w.rad hs) le_rfl

theorem main (i : ℕ) (hu : -T ≤ u) :
    weight T h r₀ ω u * (μ^(3+2*i))⁻¹ ≤ denom Q μ T h r₀ ω n₇ i u := by
  rw [denom,ite_eq_right (not_lt.mpr hu),slot]
  have hq := zero_lt_one.trans_le w.large
  have he := radius_pos w.amp h (-T)
  have hr := radius_pos w.amp h u
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (w.omega.le.trans (w.low _))

theorem floor (i : ℕ) (t : ℝ) :
    Q^((1+i)*n₇)*radius h r₀ (-T) ≤ denom Q μ T h r₀ ω n₇ i t := by
  have hq := zero_lt_one.trans_le w.large
  have hp := w.pos
  have he := radius_pos w.amp h (-T)
  have hr := radius_pos w.amp h t
  rw [denom]
  split
  · rw [mul_comm]
    have hu : radius h r₀ (-T) ≤ ω := by
      rw [w.endpoint]
      exact le_mul_of_one_le_left he.le (one_le_pow₀ w.large)
    exact mul_le_mul_of_nonneg_right (hu.trans (w.low _)) (by positivity)
  next h =>
    rw [slot,weight,ite_eq_right h]
    refine le_trans ?_ (mul_le_mul (le_add_of_nonneg_right w.omega.le)
      (le_add_of_nonneg_left (by positivity)) (by positivity) (add_nonneg hr.le w.omega.le))
    rw [mul_div_cancel₀ _ hr.ne']

theorem denom_pos (i : ℕ) (t : ℝ) : 0 < denom Q μ T h r₀ ω n₇ i t :=
  (mul_pos (pow_pos (zero_lt_one.trans_le w.large) _) (radius_pos w.amp _ _)).trans_le (w.floor i t)

theorem transfer (i : ℕ) (hu : u ∈ Icc (-T) s) (hs : s ≤ 0) :
    second T h r₀ ω δ u * slot Q μ T h r₀ n₇ i u ≤
      4*r₀*denom Q μ T h r₀ ω n₇ i s := by
  have hq := zero_lt_one.trans_le w.large
  have hp := w.pos
  have he := radius_pos w.amp h (-T)
  have hr := radius_pos w.amp h u
  have ht := radius_pos w.amp h s
  have h₁ : 0 ≤ slot Q μ T h r₀ n₇ i u := by unfold slot; positivity
  have h₂ : 0 ≤ slot Q μ T h r₀ n₇ i s := by unfold slot; positivity
  refine (mul_le_mul_of_nonneg_right (w.square u ⟨hu.1,hu.2.trans hs⟩) h₁).trans ?_
  rw [mul_assoc,denom, ite_eq_right (not_lt.mpr (hu.1.trans hu.2)),weight,ite_eq_right (not_lt.mpr (hu.1.trans hu.2))]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right w.omega.le) h₂)) (mul_nonneg (by norm_num) w.amp.le)
  rw [slot,slot,mul_add,mul_add,mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ ht.ne']
  exact add_le_add (mul_le_mul_of_nonneg_right (w.rad hu.2) (by positivity)) le_rfl

theorem transfer_first (hu : u ∈ Icc (-T) s) :
    denom Q μ T h r₀ ω n₇ 0 u ≤ 4*μ^2*denom Q μ T h r₀ ω n₇ 1 s := by
  have hq := zero_lt_one.trans_le w.large
  have hp := w.pos
  have he := radius_pos w.amp h (-T)
  have hr := radius_pos w.amp h u
  let D := denom Q μ T h r₀ ω n₇ 1 s
  have hd : 0 < D := w.denom_pos _ _
  have hmain : weight T h r₀ ω u * (μ^3)⁻¹ ≤ μ^2 * D := by
    refine (mul_le_mul_of_nonneg_right (w.inc hu.1 hu.2) (by positivity : 0 ≤ (μ^3)⁻¹)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (w.main 1 (hu.1.trans hu.2)) (sq_nonneg _))
    norm_num
    field_simp
    exact le_rfl
  have hfloor : Q^n₇*Q^n₇*radius h r₀ (-T) ≤ D := by
    simpa [two_mul, pow_add] using w.floor 1 s
  have hw : weight T h r₀ ω u ≤ (1+Q^n₆)*radius h r₀ u := by
    rw [weight,ite_eq_right (not_lt.mpr hu.1),w.endpoint,add_mul,one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (w.rad hu.1) (by positivity))
  have hminor : weight T h r₀ ω u * (Q^n₇*radius h r₀ (-T)/radius h r₀ u) ≤ 2*μ^2 * D := by
    refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
    rw [mul_assoc, mul_div_cancel₀ _ hr.ne']
    refine (mul_le_mul_of_nonneg_right w.sep (by positivity)).trans ?_
    rw [mul_assoc,← mul_assoc (Q^n₇)]
    exact mul_le_mul_of_nonneg_left hfloor (by positivity)
  rw [denom,ite_eq_right (not_lt.mpr hu.1),slot,mul_add]
  change _ * (μ^3)⁻¹ + _ * (Q^(1*n₇)*_ / _) ≤ 4*μ^2*D
  rw [one_mul]
  nlinarith only [hmain,hminor,mul_nonneg (sq_nonneg μ) hd.le]

end Weights
end Weights

end Gsqg.StripLinearSplit
