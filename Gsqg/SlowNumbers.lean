module

public import Gsqg.StripTimes
public import Gsqg.SlowInternal
public import Gsqg.ExteriorPotential
public import Gsqg.TimeChange
public import Gsqg.FirstStretch
public import Gsqg.SlowFlux

@[expose] public section

/-!
# Uniform smallness in the slow iteration

The envelope X is one fixed power of Q. It controls all scale losses
before the physical data and time-dependent fields are chosen. We square
the D^(-α/4) comparison to pay the cubic radius of the ball.
-/

noncomputable section
open Real Filter
open scoped Topology
namespace Gsqg.SlowNumbers
open StripTimes

def width (α l : ℝ) := exp (α / 100 * √l)
def splitScale (D : ℝ) := D ^ (-(1:ℝ)/2)

structure Estimates (X D α R : ℝ) : Prop where
  large : 100 ≤ X
  width : 1 ≤ D
  positive : 0 < α
  upper : α < 1
  radius : 0 ≤ R
  small : X * R ≤ 1/32
  decay : X^8 * D^(-α/2) ≤ R / 100

theorem eventual {α N : ℝ} (ha : 0 < α) (h₁ : α < 1) (hN : 0 < N) :
    ∀ᶠ l : ℝ in atTop, Estimates (q l ^ N) (width α l) α (epsilon l ^ 3) := by
  filter_upwards [strip_comparisons ha zero_lt_one (N*4) 1,
    ((tendsto_rpow_atTop hN).comp tendsto_q).eventually_ge_atTop 100,
    eventually_gt_atTop 0] with l hs hx hl
  let X := q l ^ N
  let D := width α l
  change 100 ≤ X at hx
  have hx' : 1 ≤ X := by linarith
  have hq := q_pos l
  have hd : 1 ≤ D := Real.one_le_exp (mul_nonneg (by positivity) (sqrt_nonneg _))
  have hd' := zero_lt_one.trans_le hd
  have he : 0 < epsilon l := exp_pos _
  have hu : q l ^ (N*4) = X^4 := by simpa using Real.rpow_mul_natCast hq.le N 4
  have hh : X^4 * D^(-α/4) ≤ epsilon l ^ 2 := by
    rw [← hu]
    refine le_trans ?_ hs.2.1
    exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (by positivity)) (by positivity)) (by positivity)
  have hz := hs.2.2.1
  rw [Real.rpow_neg hq.le,hu,← one_div] at hz
  have hX : X * epsilon l ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < X^4)).mp hz
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hx' (by norm_num : (4:ℕ) ≠ 0))
      he.le).trans h
  have hε : epsilon l ≤ 1/100 := by nlinarith
  refine ⟨hx,hd,ha,h₁,by positivity,?_,?_⟩
  · change X * epsilon l ^ 3 ≤ _
    rw [pow_succ',← mul_assoc]
    exact (mul_le_mul hX (pow_le_pow_left₀ he.le hε 2) (by positivity)
      zero_le_one).trans (by norm_num)
  · change X^8 * D^(-α/2) ≤ _
    have hb : (D^(-α/4))^2 = D^(-α/2) := by
      rw [← Real.rpow_mul_natCast hd'.le]
      ring_nf
    calc
      _ = (X^4 * D^(-α/4))^2 := by rw [mul_pow,hb,← pow_mul]
      _ ≤ (epsilon l ^ 2)^2 := pow_le_pow_left₀ (by positivity) hh 2
      _ = epsilon l ^ 3 * epsilon l := by ring
      _ ≤ _ := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hε (by positivity)

namespace Estimates

variable {X D α R T L c A C : ℝ} (e : Estimates X D α R)
include e

theorem one : 1 ≤ X := by linarith [e.large]
theorem pos : 0 < X := zero_lt_one.trans_le e.one
theorem posD : 0 < D := zero_lt_one.trans_le e.width

theorem small_radius : R ≤ 1/32 :=
  (le_mul_of_one_le_left e.radius e.one).trans e.small

theorem unit : R ≤ 1 := e.small_radius.trans (by norm_num)

theorem weight : 1 ≤ D^(-α/2) * D := by
  rw [← Real.rpow_add_one e.posD.ne']
  exact Real.one_le_rpow e.width (by linarith [e.upper])

theorem delta_small : D^(-α/2) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos e.width (by linarith [e.positive])

theorem split_pos : 0 < splitScale D := Real.rpow_pos_of_pos e.posD _

theorem split_small : splitScale D ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos e.width (by norm_num)

theorem split_alpha : splitScale D ^ α = D ^ (-α/2) := by
  unfold splitScale
  rw [← Real.rpow_mul e.posD.le]
  ring_nf

theorem split_high : splitScale D ^ (α-1) ≤ D^(-α/2) * D := by
  unfold splitScale
  rw [← Real.rpow_mul e.posD.le,← Real.rpow_add_one e.posD.ne']
  exact Real.rpow_le_rpow_of_exponent_le e.width (by linarith)

theorem loss {n : ℕ} (hn : n ≤ 8) : X^n * D^(-α/2) ≤ R / 100 :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e.one hn)
    (Real.rpow_nonneg e.posD.le _)).trans e.decay

theorem drive (hT : 0 ≤ T) (ht : T ≤ X) (hA : A ≤ X * D^(-α/2))
    {F : ℝ} (hf : 0 ≤ F) (hF : F ≤ X) : T * (A * F) ≤ R / 4 := by
  have hx := e.pos
  have hd := e.posD
  calc
    _ ≤ X * ((X * D^(-α/2)) * X) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul hA hF hf (by positivity)) hT).trans ?_
      exact mul_le_mul_of_nonneg_right ht (by positivity)
    _ = X^3 * D^(-α/2) := by ring
    _ ≤ _ := (e.loss (n := 3) (by norm_num)).trans (by linarith [e.radius])

theorem low (hT : 0 ≤ T) (ht : T ≤ X) (hC : C ≤ X) :
    T * (2*C*splitScale D^α) ≤ 1/4 := by
  have hx := e.pos
  have hd := e.posD
  rw [e.split_alpha]
  calc
    _ ≤ X * (2*X*D^(-α/2)) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC zero_le_two) (by positivity)) hT).trans ?_
      exact mul_le_mul_of_nonneg_right ht (by positivity)
    _ = 2 * (X^2 * D^(-α/2)) := by ring
    _ ≤ _ := by linarith [e.loss (n := 2) (by norm_num),e.unit]

theorem product {J : ℝ} (hJ : J ≤ X) : J * (8/3) * R ≤ 1/4 := by
  have h := mul_le_mul_of_nonneg_right hJ e.radius
  linarith [e.small]

theorem damp (hL : L ≤ X) (hc : 0 < c) (hi : c⁻¹ ≤ X / D) : 3 * L ≤ c := by
  have hx := e.pos
  have hd := e.posD
  have hD : 1 / D ≤ D^(-α/2) := (div_le_iff₀ hd).mpr e.weight
  rw [← div_le_one hc,div_eq_mul_inv]
  calc
    _ ≤ 3 * X * (X / D) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num)) hi (by positivity) (by positivity)
    _ = 3 * (X^2 * (1/D)) := by ring
    _ ≤ 3 * (X^2 * D^(-α/2)) := by gcongr
    _ ≤ 1 := by linarith [e.loss (n := 2) (by norm_num),e.unit]

theorem quadratic {J U V W : ℝ} (hj : 0 ≤ J) (hJ : J ≤ X) (hU : U ≤ X^4)
    (hV : V ≤ X^2) (hW : W ≤ X^2) :
    2 * (U + 2*V + 2*(W*(8/3))*J^2) * R ≤ 18*X^4 := by
  have hx := e.pos
  have h₂ : X^2 ≤ X^4 := pow_le_pow_right₀ e.one (by norm_num)
  have h₃ : 2*(W*(8/3))*J^2 ≤ 2*(X^2*(8/3))*X^2 :=
    mul_le_mul (by gcongr) (pow_le_pow_left₀ hj hJ _) (by positivity) (by positivity)
  exact (mul_le_mul (show 2 * (U + 2*V + 2*(W*(8/3))*J^2) ≤ 18*X^4 by
    linarith [show 0 ≤ X^4 by positivity]) e.unit e.radius (by positivity)).trans_eq (mul_one _)

theorem high {J F U V W : ℝ} (hT : 0 ≤ T) (ht : T ≤ X) (hl : 0 ≤ L) (hL : L ≤ X)
    (hc : 0 < c) (hi : c⁻¹ ≤ X / D) (hC : C ≤ X) (hA : A ≤ X * D^(-α/2))
    (hf : 0 ≤ F) (hF : F ≤ X) (hj : 0 ≤ J) (hJ : J ≤ X)
    (hU : U ≤ X^4) (hV : V ≤ X^2) (hW : W ≤ X^2) :
    T * (L/c) * ((2*C*splitScale D^(α-1) + J * (A * F)) +
      2 * (U + 2*V + 2*(W*(8/3))*J^2) * R) ≤ 1/4 := by
  have hx := e.pos
  have hd := e.posD
  have hscale : T * (L/c) ≤ X^3 / D := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul ht (mul_le_mul hL hi (by positivity) hx.le)
      (by positivity) hx.le).trans_eq (by ring)
  have h₁ : 2*C*splitScale D^(α-1) ≤ 2*X^4 * (D^(-α/2)*D) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hC.trans
      (le_self_pow₀ e.one (by norm_num))) zero_le_two) e.split_high
      (Real.rpow_nonneg e.split_pos.le _) (by positivity)
  have h₂ : J * (A * F) ≤ X^4 := by
    have hA' := hA.trans (mul_le_of_le_one_right hx.le e.delta_small)
    calc
      _ ≤ J * (X * X) := mul_le_mul_of_nonneg_left (mul_le_mul hA' hF hf hx.le) hj
      _ ≤ X * (X * X) := mul_le_mul_of_nonneg_right hJ (by positivity)
      _ = X^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ e.one (by norm_num)
  have h₃ := e.quadratic hj hJ hU hV hW
  have h₄ := le_mul_of_one_le_right (by positivity : 0 ≤ X^4) e.weight
  calc
    _ ≤ T * (L/c) * (21*X^4 * (D^(-α/2)*D)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂,h₃,h₄]) (by positivity)
    _ ≤ X^3 / D * (21*X^4 * (D^(-α/2)*D)) :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = 21 * (X^7 * D^(-α/2)) := by field_simp
    _ ≤ _ := by linarith [e.loss (n := 7) (by norm_num),e.unit]

theorem broad : 100 * X^2 ≤ D := by
  have h₁ := mul_le_mul_of_nonneg_left e.weight (sq_nonneg X)
  have h₂ := mul_le_mul_of_nonneg_right (e.loss (n := 2) (by norm_num)) e.posD.le
  have h₃ := mul_le_mul_of_nonneg_right e.unit e.posD.le
  linarith

theorem lower : 2 ≤ D := by
  have h := e.broad
  have h' := one_le_pow₀ e.one (n := 2)
  linarith

theorem cutoff {M : ℝ} (hM : 0 < M) (hm : M ≤ X) :
    8 ≤ D / (100*M) := by
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (by nlinarith [e.large] : 8 * (100*M) ≤ 100*X^2) e.broad

end Estimates

open SlowProduct VerticalJet
open Weighted (Front)
variable {X D α R H A : ℝ} {p : SlowStrip.Scales}

theorem product_bound (E : Set ℝ) [CompactSpace E] {m : ℕ} (h : (2:ℝ)^(m+1) ≤ X) :
    (jetProduct E m p).C ≤ X := by
  have h₁ : ‖(1:C(p.I,ℂ))‖ ≤ (1:ℝ) :=
    (ContinuousMap.norm_le _ zero_le_one).mpr fun _ => by simp
  have hn : 0 ≤ (2:ℝ)^(m+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  exact (mul_le_of_le_one_left hn h₁).trans ((sub_le_self _ zero_le_one).trans h)

theorem shear_bound (E : Set ℝ) [CompactSpace E] {m : ℕ} (h : (2:ℝ)^(m+1) ≤ X)
    {w : C(p.I,ℂ)} (hw : ∀ t, ‖w t‖ ≤ H) (hH : 0 ≤ H) (hX : H ≤ X) :
    (profiles E m w).C ≤ X^2 := by
  have hn : 0 ≤ (2:ℝ)^(m+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  exact (mul_le_mul (((ContinuousMap.norm_le w hH).mpr hw).trans hX)
    ((sub_le_self _ zero_le_one).trans h) hn (hH.trans hX)).trans_eq (sq _).symm

theorem internal_bound {B : Front} {m : ℕ}
    (h : SlowInternal.size B α m * SlowPush.polynomial (m+2+1) ≤ X)
    {v : C(p.I,ℝ)} (hv : ∀ t, ‖v t‖ ≤ H) (hH : 0 ≤ H) (hX : H ≤ X)
    (hL : p.L ≤ X) :
    SlowInternal.cost B v α m ≤ X^4 := by
  have hx := hH.trans hX
  have hc := mul_nonneg (SlowInternal.size_nonneg B α m) (SlowPush.polynomial_nonneg (m+2+1))
  unfold SlowInternal.cost
  rw [mul_assoc ‖v‖]
  exact (mul_le_mul
    (mul_le_mul (((ContinuousMap.norm_le v hH).mpr hv).trans hX) h hc hx)
    (pow_le_pow_left₀ p.L_pos.le hL _) (sq_nonneg _) (mul_nonneg hx hx)).trans_eq (by ring)

theorem prefactor_bound (e : Estimates X D α R) {m : ℕ} (h : (2:ℝ)^m * m.factorial ≤ X)
    (hA : A ≤ X * D^(-α/2)) : prefactor m A ≤ X^2 := by
  have hA' := hA.trans (mul_le_of_le_one_right e.pos.le e.delta_small)
  rw [prefactor,mul_assoc,sq]
  exact mul_le_mul hA' h (by positivity) e.pos.le

/-- The exponent is the one fixed by the exterior coefficient estimate. -/
def power (a : ℝ) := ExteriorPotential.exponent a + 1

structure Inputs (B : Front) (m : ℕ) (α a K l : ℝ) : Prop where
  core : Estimates (q l ^ power a) (width α l) α (epsilon l ^ 3)
  time : q l ≤ q l ^ power a
  scale : l^2 ≤ q l ^ power a
  count : q l ^ a ≤ q l ^ power a
  rate : q l ^ (3*a+1) ≤ q l ^ power a
  coefficient : q l ^ 4 ≤ q l ^ power a
  symbol : ∀ H : ℝ, 0 ≤ H → H ≤ q l ^ 4 → H*K ≤ q l ^ power a
  multiplier : (2:ℝ)^(m+1) ≤ q l ^ power a
  internal : SlowInternal.size B α m * SlowPush.polynomial (m+2+1) ≤ q l ^ power a
  derivative : (m.factorial:ℝ) ≤ q l ^ power a
  polynomial : (2:ℝ)^m * m.factorial ≤ q l ^ power a

theorem inputs (B : Front) (m : ℕ) {a : ℝ} (ha : 0 < α) (h₁ : α < 1)
    (hA : 1 ≤ a) (K : ℝ) : ∀ᶠ l : ℝ in atTop, Inputs B m α a K l := by
  have hn : 5 ≤ power a := by unfold power ExteriorPotential.exponent; linarith
  have hp : 0 < power a := by linarith
  have hu := (tendsto_rpow_atTop hp).comp tendsto_q
  filter_upwards [eventual ha h₁ hp, power_absorbed 1 2 zero_lt_one,
    tendsto_q.eventually_ge_atTop K, hu.eventually_ge_atTop ((2:ℝ)^(m+1)),
    hu.eventually_ge_atTop (SlowInternal.size B α m * SlowPush.polynomial (m+2+1)),
    hu.eventually_ge_atTop m.factorial, hu.eventually_ge_atTop ((2:ℝ)^m * m.factorial)]
    with l he hl hk hm hi hf hP
  rw [one_mul,Real.rpow_two,Real.rpow_one] at hl
  have hpow {z : ℝ} (hz : z ≤ power a) := Real.rpow_le_rpow_of_exponent_le (q_ge_one l) hz
  have hq : q l ≤ q l ^ power a := by
    simpa only [Real.rpow_one] using hpow (by linarith : (1:ℝ) ≤ power a)
  refine ⟨he,hq,hl.trans hq,hpow ?_,hpow ?_,?_,?_,hm,hi,hf,hP⟩
  · unfold power ExteriorPotential.exponent; linarith
  · unfold power ExteriorPotential.exponent; linarith
  · simpa using hpow (by linarith : (4:ℝ) ≤ power a)
  · intro H hH hH'
    have hq' := q_pos l
    calc
      _ ≤ H * q l := mul_le_mul_of_nonneg_left hk hH
      _ ≤ q l ^ 4 * q l := mul_le_mul_of_nonneg_right hH' hq'.le
      _ = q l ^ 5 := (pow_succ _ _).symm
      _ ≤ _ := by simpa using hpow hn

theorem inv_width {a l : ℝ} (h : q l^(3*a+1) ≤ X)
    (hc : p.c = q l^(-(3*a+1))*D) (hd : 0 < D) : p.c⁻¹ ≤ X / D := by
  rw [hc,Real.rpow_neg (q_pos _).le,mul_inv,inv_inv,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right h hd.le

theorem width_aux {a l K : ℝ} {B : Front} {m : ℕ}
    (h : Inputs B m α a K l) (hA : 1 ≤ a) :
    let D := width α l
    let M := q l ^ a
    8 ≤ D / (100*M) ∧ 2 ≤ D * q l ^ 1000 ∧ 1 ≤ M := by
  have hm : 1 ≤ q l ^ a := Real.one_le_rpow (q_ge_one _) (by linarith)
  exact ⟨h.core.cutoff (zero_lt_one.trans_le hm) h.count, h.core.lower.trans
    (le_mul_of_one_le_right h.core.posD.le (one_le_pow₀ (q_ge_one _))), hm⟩

open Set TimeChange

/-- The common coefficient and time budgets follow from the global growth
part of (H1) and the scale constraints. In particular they remain independent
of the joining time, and do not use the final shear window. -/
theorem data (ha : 0 < α) (h₁ : α < 1) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {T P a τ : ℝ} {M : ℝ → MovingFrame.Mat}
      {Y : MovingFrame.Frame T M} {r : ℝ → ℝ},
      (∀ t ∈ Icc 0 T, FirstStretch.Box (M t) (C*P)) →
      TimeChange.Data T P a C τ l (nextScale l) (q l) Y r →
      T ≤ q l ∧ (∀ t ∈ Icc 0 T, ‖speed α (q l*P) T Y.g t‖ ≤ q l ^ 4) ∧
        (∀ t ∈ Icc 0 T, ‖transverse Y t‖ ≤ q l ^ 4) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), power_absorbed 1 (5/4*40) zero_lt_one,
    tendsto_q.eventually_ge_atTop (4*C)]
    with l hl hL hC
  rw [one_mul,Real.rpow_one] at hL
  have hα := (Real.rpow_le_rpow_of_exponent_le hl
    (show α ≤ 5/4*40 by linarith)).trans hL
  rw [Real.rpow_mul (zero_le_one.trans hl)] at hL
  intro T P a τ M Y r hM h
  have hP := zero_lt_one.trans_le h.scale
  have hQ := q_pos l
  refine ⟨h.time.trans (by simpa only [nextScale, ← Real.rpow_natCast, Nat.cast_ofNat] using hL),
    ?_,?_⟩
  · intro t ht
    have hR := Y.positive T (right_mem_Icc.mpr (ht.1.trans ht.2))
    have hg := (div_le_iff₀ hR).mpr (h.growth t ht T ⟨ht.2,le_rfl⟩)
    have hp := Y.positive t ht
    have hv := (Real.rpow_le_rpow (div_pos hp hR).le hg ha.le).trans hα
    rw [Real.norm_eq_abs,abs_of_pos (speed_pos α (mul_pos hQ hP) hR hp),speed]
    exact (mul_le_mul h.height hv (Real.rpow_pos_of_pos (div_pos hp hR) _).le
      (by positivity)).trans_eq (pow_succ _ 3).symm
  · intro t ht
    have he := hM t ht
    have hs := Stretch.shear_bound (M t) (Y.unit t ht) he.a he.b he.c he.d
    rw [← mul_assoc] at hs
    rw [Real.norm_eq_abs]
    exact (hs.trans ((mul_le_mul_of_nonneg_right hC hP.le).trans h.height)).trans
      (pow_le_pow_right₀ (q_ge_one _) (by norm_num))


open MeasureTheory

/-- The terminal analytic radius works on the entire slab. The running
minimum at time t bounds both λ(t) and the terminal frequency after
multiplication by the scale ratio. No positivity on the early shear is
needed to transfer the frequency estimate. -/
theorem integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : 3*p.L ≤ p.c) (f : p.Space E) (J : Set p.I) :
    (∫⁻ k : ℝ, ⨆ t ∈ J, ENNReal.ofReal ((1 + p.scale t * |k|)^2 *
      Real.exp (p.scale p.T / 16 * |k|) * ‖SlowStrip.Scales.Symbol.raw f k t‖))
      ≤ ENNReal.ofReal ‖f‖ := by
  apply p.late_integral
  intro t _
  have hT : p.T ∈ p.I := right_mem_Icc.mpr p.time_pos.le
  have hF := (p.upper p.T hT).trans
    (mul_le_mul_of_nonneg_left (p.anti t.property hT t.property.2) p.L_pos.le)
  have hb := (p.bar_pos t).le
  have hc : 3 * (p.L * p.bar t) ≤ p.radius t := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h hb
  linarith only [p.upper t t.property,hF,hc,mul_nonneg p.L_pos.le hb]

theorem shear_size {b : C(p.I,ℝ)} (hb : ∀ t, ‖b t‖ ≤ H) :
    ∀ t, ‖SlowFlux.shear b t‖ ≤ H := by
  intro t
  change ‖-(b t : ℂ)/2‖ ≤ H
  rw [norm_div,norm_neg,Complex.norm_real,Complex.norm_two]
  exact (div_le_self (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans (hb t)

theorem bounds {B : Front} {m : ℕ} {K l a : ℝ} (u : Inputs B m α a K l)
    (ht : p.T ≤ q l) (hl : p.L = l^2) (hc : p.c = q l^(-(3*a+1))*width α l)
    (hH : 0 ≤ H) (hH' : H ≤ q l ^ 4) {v b : C(p.I,ℝ)}
    (hv : ∀ t, ‖v t‖ ≤ H) (hb : ∀ t, ‖b t‖ ≤ H) :
    SlowFlux.Bounds B v b m α (splitScale (width α l))
      (q l ^ power a * width α l ^ (-α/2)) (H*K) (epsilon l ^ 3) := by
  have e := u.core
  have hT := ht.trans u.time
  have hX := hH'.trans u.coefficient
  have hL := hl.trans_le u.scale
  have hi := inv_width u.rate hc e.posD
  have hJ := product_bound (p := p) (domain B.ε) u.multiplier
  have hF : 0 ≤ (m.factorial : ℝ) := by positivity
  have hS := shear_bound (domain B.ε) u.multiplier (shear_size hb) hH hX
  have hQ := internal_bound u.internal hv hH hX hL
  have hC := u.symbol H hH hH'
  refine ⟨e.radius,e.small_radius,(mul_le_mul_of_nonneg_right hL e.radius).trans e.small,
    e.product hJ,e.drive p.time_pos.le hT le_rfl hF u.derivative,e.low p.time_pos.le hT hC,?_⟩
  exact e.high p.time_pos.le hT p.L_pos.le hL p.c_pos hi hC le_rfl hF u.derivative
    (jetProduct (domain B.ε) m p).nonneg hJ hQ hS (prefactor_bound e u.polynomial le_rfl)

/-- All constants are fixed before the time interval, rates, fields and
forcing are chosen. The cutoff and the exterior loss are the same ones
as in SlowExternal.at_scales. -/
theorem at_scales (B : Front) (m : ℕ) {a : ℝ} (ha : 0 < α) (h₁ : α < 1)
    (hA : 1 ≤ a) (K : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      let Q := q l
      let D := exp (α/100 * √l)
      let r := splitScale D
      let A := Q^(ExteriorPotential.exponent a + 1) * D^(-α/2)
      0 < r ∧ r ≤ 1 ∧ 8 ≤ D / (100*Q^a) ∧ 2 ≤ D * Q^1000 ∧ 1 ≤ Q^a ∧
      ∀ p : SlowStrip.Scales, p.T ≤ Q → p.L = l^2 → p.c = Q^(-(3*a+1))*D →
        3*p.L ≤ p.c ∧ ∀ H : ℝ, 0 ≤ H → H ≤ Q^4 → ∀ v b : C(p.I,ℝ),
          (∀ t, ‖v t‖ ≤ H) → (∀ t, ‖b t‖ ≤ H) →
          SlowFlux.Bounds B v b m α r A (H*K) (epsilon l^3) := by
  filter_upwards [inputs B m ha h₁ hA K] with l u
  obtain ⟨hd,hR,hM⟩ := width_aux u hA
  refine ⟨u.core.split_pos,u.core.split_small,hd,hR,hM,?_⟩
  intro p ht hl hc
  refine ⟨u.core.damp (hl.trans_le u.scale) p.c_pos (inv_width u.rate hc u.core.posD),?_⟩
  intro H hH hH' v b hv hb
  exact bounds u ht hl hc hH hH' hv hb

end Gsqg.SlowNumbers
