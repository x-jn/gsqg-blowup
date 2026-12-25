module

public import Gsqg.SpreadPhysical
public import Gsqg.StripFraction
public import Gsqg.StripMatrix
public import Gsqg.Scales

@[expose] public section

/-!
# Self interaction in ou:V0

A first-order kernel is sufficient for every positive order by
`StripEstimate.packet_bound`. In the inner square we use its maximum times
the area of the thin rectangle. The extra factor R_b/d is a fixed power of
Q times a constant and is absorbed before choosing the initial scale.
Outside the square we use the dyadic shells of ou:spread.
-/

noncomputable section
namespace Gsqg.StripSelf
open Set Filter Real MeasureTheory Spread StripEstimate
open StripRegions (Rect)

variable {α r d P L : ℝ} {U : Set Point}

private theorem shell_sum (ha : 0 < α) (ha' : α < 1) (hr : 1 ≤ r) (hP : 1 ≤ P)
    (hL : 1 ≤ L) (hY : ∀ z, 1 ≤ z → z ≤ L → height U z ≤ P * profile z (α/4) (L^(-α)))
    (s : Finset ℕ) (hs : ∀ i ∈ s, 2 * (2^i * r) ≤ L) :
    ∑ i ∈ s, (2^i*r) ^ (-1-α) * height U (2 * (2^i*r)) ≤
      2 * geom α * r^(-1-α) * P * profile r (α/4) (L^(-α)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hq := Real.rpow_lt_one_of_one_lt_of_neg (show (1:ℝ) < 2 by norm_num)
    (neg_lt_zero.mpr ha)
  have hq0 := Real.rpow_nonneg (show (0:ℝ) ≤ 2 by norm_num) (-α)
  have hsum : ∑ i ∈ s, ((2 : ℝ)^(-α))^i ≤ geom α := by
    unfold geom
    rw [← tsum_geometric_of_lt_one hq0 hq]
    exact (summable_geometric_of_lt_one hq0 hq).sum_le_tsum s (fun i _ => pow_nonneg hq0 i)
  let Y := P * profile r (α/4) (L^(-α))
  have hY0 : 0 ≤ Y := by unfold Y profile; positivity
  calc
    _ ≤ ∑ i ∈ s, ((2:ℝ)^(-α))^i * (2 * r ^ (-1-α) * Y) := by
      apply Finset.sum_le_sum
      intro i hi
      have hp : 1 ≤ (2:ℝ)^i := one_le_pow₀ one_le_two
      have hd := one_le_mul_of_one_le_of_one_le one_le_two hp
      have hb : height U (2 * (2^i*r)) ≤ (2 * 2^i) * Y := by
        have hz := hY _ (one_le_mul_of_one_le_of_one_le one_le_two
          (one_le_mul_of_one_le_of_one_le hp hr)) (hs i hi)
        rw [← mul_assoc] at hz ⊢
        refine hz.trans ?_
        rw [show 2 * (2:ℝ)^i * Y =
          P * (2 * 2^i * profile r (α/4) (L^(-α))) by unfold Y; ring]
        exact mul_le_mul_of_nonneg_left (profile_dilate hd hr0.le (by linarith) _) (by linarith)
      refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ((2:ℝ)^i*r)^(-1-α))).trans_eq ?_
      rw [Real.mul_rpow (by positivity) hr0.le]
      have he : ((2:ℝ)^i)^(-1-α) * 2^i = ((2:ℝ)^(-α))^i := by
        rw [← Real.rpow_add_one (by positivity : (2:ℝ)^i ≠ 0), show -1-α+1 = -α by ring,
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm (i : ℝ) (-α)]
      rw [← he]
      ring
    _ = (∑ i ∈ s, ((2:ℝ)^(-α))^i) * (2 * r ^ (-1-α) * Y) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ geom α * (2 * r ^ (-1-α) * Y) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by unfold Y; ring

private theorem weight_far (ha : 0 < α) (ha' : α < 1) (hr : 1 ≤ r)
    (hd : 0 < d) {x y : Point} (hx : ‖x‖ ≤ 2*r) (hy : 4*r ≤ ‖y‖) :
    weight α d (x-y) ≤ 8 * ‖y‖^(-2-α) := by
  have hy0 : 0 < ‖y‖ := by linarith
  have hlo : ‖y‖/2 ≤ d + Kernel.radius (x-y) := by
    have h := norm_sub_norm_le y x
    rw [norm_sub_rev] at h
    linarith [Kernel.norm_le_radius (x-y)]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith : -2-α ≤ 0)).trans ?_
  rw [div_eq_mul_inv,mul_comm ‖y‖, Real.mul_rpow (by positivity) hy0.le,
    Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (Real.rpow_le_rpow_of_exponent_le one_le_two (show -(-2-α) ≤ 3 by linarith)).trans ?_
  norm_num

private theorem split_integral (ha : 0 < α) (ha' : α < 1) (hr : 1 ≤ r)
    (hL : 1 ≤ L) (hd : 0 < d) {x : Point} (hx : ‖x‖ ≤ 2*r) (h0 : 0 ∈ U)
    {g : Point → ℝ} (hg : Integrable g) (hn : ∀ y, 0 ≤ g y)
    (hb : ∀ y, g y ≤ weight α d (x-y)) (hs : ∀ y, g y ≠ 0 → y ∈ U) :
    ∃ s : Finset ℕ, (∀ i ∈ s, 2 * (2^i * r) ≤ L) ∧
      (∫ y, g y) ≤ 16*r * height U (4*r) * d^(-2-α) +
        8 * (8 / α * (L/2)^(-α) +
          8 * ∑ i ∈ s, (2^i*r)^(-1-α) * height U (2 * (2^i*r))) := by
  obtain ⟨s,hidx,hout⟩ := outside_integral (Y := height U) ha hr hL
    (fun _ hz _ => (height_spec h0 (zero_le_one.trans hz)).2.1)
  refine ⟨s, fun i hi => ((hidx i).mp hi).2, ?_⟩
  let S := {y : Point | 4*r ≤ ‖y‖}
  let F : Point → Point := S.indicator (fun y => (g y, 0))
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hF : AEStronglyMeasurable F volume :=
    (hg.aestronglyMeasurable.prodMk aestronglyMeasurable_const).indicator hS
  have hf (y : Point) (hy : y ∈ S) : ‖F y‖ = g y := by
    rw [show F y = (g y,0) by exact indicator_of_mem hy _, Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg _), Real.norm_of_nonneg (hn _)]
  have ho := hout F 8 (by norm_num) hF (by
    intro y hy
    have hyS : y ∈ S := by
      by_contra h
      exact hy (indicator_of_notMem h _)
    have hg' : g y ≠ 0 := by rw [← hf y hyS]; exact norm_ne_zero_iff.mpr hy
    refine ⟨hyS, ?_, ?_⟩
    · rw [hf y hyS]
      exact (hb y).trans (weight_far ha ha' hr hd hx hyS)
    · intro a hya _
      exact (height_spec h0 ((norm_nonneg _).trans hya)).1.1 ⟨y, hs _ hg', hya, rfl⟩)
  let B := rectangle (2*r) (height U (4*r))
  let J := B.indicator (fun _ => d^(-2-α))
  have hB : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hJ : Integrable J := (integrable_indicator_iff hB).mpr
    (integrableOn_const hc.measure_lt_top.ne)
  have hi : (∫ y, J y) = 16*r * height U (4*r) * d^(-2-α) := by
    unfold J B
    rw [integral_indicator_const _ hB, rectangle_mass (by positivity)
      (height_spec h0 (by positivity)).2.1, smul_eq_mul]
    ring
  have hm (y : Point) : g y ≤ J y + ‖F y‖ := by
    have hnJ : 0 ≤ J y := indicator_nonneg (fun _ _ => by positivity) _
    by_cases hy : y ∈ S
    · rw [hf y hy]
      exact le_add_of_nonneg_left hnJ
    refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
    by_cases hy' : g y = 0
    · exact hy' ▸ hnJ
    have hy4 : ‖y‖ ≤ 4*r := le_of_not_ge hy
    have hy1 := (norm_fst_le y).trans hy4
    rw [Real.norm_eq_abs] at hy1
    have hyB : y ∈ B := ⟨abs_le.mp (by linarith),
      abs_le.mp ((height_spec h0 (by positivity : 0 ≤ 4*r)).1.1 ⟨y, hs _ hy', hy4, rfl⟩)⟩
    rw [show J y = d^(-2-α) from indicator_of_mem hyB _]
    exact (hb y).trans (Real.rpow_le_rpow_of_nonpos hd
      (le_add_of_nonneg_right ((norm_nonneg _).trans (Kernel.norm_le_radius _))) (by linarith))
  refine (integral_mono hg (hJ.add ho.1.norm) (fun y => hm y)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hJ ho.1.norm,hi]
  exact add_le_add_right ho.2 _

def integralCost (α : ℝ) : ℝ := 2 * (64 + 128 / α + 128 * geom α)

theorem integralCost_pos (ha : 0 < α) : 0 < integralCost α := by
  have h := geom_pos ha
  unfold integralCost
  positivity

private theorem bound_integral (ha : 0 < α) (ha' : α < 1) (hr : 1 ≤ r)
    (hL : 4*r ≤ L) (hd : 0 < d) (hdr : d ≤ r) (hP : 1 ≤ P)
    (hscale : L^(-α) ≤ r^(-1-α))
    (hY : ∀ z, 1 ≤ z → z ≤ L → height U z ≤ P * profile z (α/4) (L^(-α)))
    {x : Point} (hx : ‖x‖ ≤ 2*r) (h0 : 0 ∈ U)
    {g : Point → ℝ} (hg : Integrable g) (hn : ∀ y, 0 ≤ g y)
    (hb : ∀ y, g y ≤ weight α d (x-y)) (hs : ∀ y, g y ≠ 0 → y ∈ U) :
    (∫ y, g y) ≤ integralCost α * P * (r * d^(-2-α)) * r^(α/4) := by
  have hr0 : 0 < r := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨s, hidx, hi⟩ := split_integral ha ha' hr hL1 hd hx h0 hg hn hb hs
  have hsum := shell_sum ha ha' hr hP hL1 hY s hidx
  have hgeo := geom_pos ha
  have hP0 : 0 ≤ P := by linarith
  let B := profile r (α/4) (L^(-α))
  have hB : 1 ≤ B := profile_ge_one hr (by positivity) (by positivity)
  have hB0 : 0 ≤ B := by linarith
  have hnear : height U (4*r) ≤ P * (4*B) :=
    (hY _ (by linarith) hL).trans (mul_le_mul_of_nonneg_left
      (profile_dilate (by norm_num) hr0.le (by linarith) _) hP0)
  have hweight : r^(-1-α) ≤ r * d^(-2-α) := by
    have he : r^(-1-α) = r * r^(-2-α) := by
      rw [mul_comm, ← Real.rpow_add_one hr0.ne', show -2-α+1 = -1-α by ring]
    exact he.le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hd hdr (by linarith)) hr0.le)
  have htail : (L/2)^(-α) ≤ 2 * (r * d^(-2-α)) * P * B := by
    rw [Real.div_rpow (by positivity) (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    have htwo := Real.rpow_le_self_of_one_le one_le_two ha'.le
    have hm := mul_le_mul htwo (hscale.trans hweight) (by positivity) (by norm_num)
    exact (hm.trans (le_mul_of_one_le_right (by positivity) hP)).trans
      (le_mul_of_one_le_right (by positivity) hB)
  have hB' : B ≤ 2*r^(α/4) := by
    have hsmall : r * L^(-α) ≤ 1 := calc
      _ ≤ r * r^(-1-α) := mul_le_mul_of_nonneg_left hscale hr0.le
      _ = r^(-α) := by
        rw [mul_comm, ← Real.rpow_add_one hr0.ne', show -1-α+1 = -α by ring]
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
    unfold B profile
    linarith [Real.one_le_rpow hr (by positivity : 0 ≤ α/4)]
  refine hi.trans ?_
  calc
    _ ≤ 16*r * (P * (4*B)) * d^(-2-α) +
        8 * (8 / α * (2 * (r * d^(-2-α)) * P * B) +
          8 * (2 * geom α * r^(-1-α) * P * B)) := by
        gcongr
    _ ≤ 16*r * (P * (4*B)) * d^(-2-α) +
        8 * (8 / α * (2 * (r * d^(-2-α)) * P * B) +
          8 * (2 * geom α * (r * d^(-2-α)) * P * B)) := by
        gcongr
    _ = (64 + 128/α + 128*geom α) * P * (r*d^(-2-α)) * B := by ring
    _ ≤ (64 + 128/α + 128*geom α) * P * (r*d^(-2-α)) * (2*r^(α/4)) :=
      mul_le_mul_of_nonneg_left hB' (by positivity)
    _ = _ := by unfold integralCost; ring

/-- The absolute integral used by packet_bound, for the physical strip on
the scaled period cell. No restriction is imposed on copies outside it. -/
theorem mass_bound {X : Type*} [TopologicalSpace X] (N : Rect X) (p : X)
    (ha : 0 < α) (ha' : α < 1) (hr : 1 ≤ r) (hL : 4*r ≤ L)
    (hd : 0 < d) (hdr : d ≤ r) (hP : 1 ≤ P) (hscale : L^(-α) ≤ r^(-1-α))
    (hY : ∀ z, 1 ≤ z → z ≤ L → height U z ≤ P * profile z (α/4) (L^(-α)))
    (h0 : 0 ∈ U) {f : Field} (hf : Continuous f) (hb : ∀ y, ‖f y‖ ≤ 1)
    (hs : ∀ y, N.forward p y ∈ cell → f (N.forward p y) ≠ 0 → y ∈ U)
    {x : Point} (hx : ‖x‖ ≤ 2*r) :
    mass N p cell f α d x ≤ integralCost α * P * (r * d^(-2-α)) * r^(α/4) := by
  have hm : MeasurableSet (N.forward p ⁻¹' cell) := (compact_cell N p).measurableSet
  unfold mass
  rw [← integral_indicator hm]
  refine bound_integral ha ha' hr hL hd hdr hP hscale hY hx h0
    ((integrable_indicator_iff hm).mpr (mass_integrable N p (Subset.refl cell) hf α hd x))
    (fun _ => indicator_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (weight_nonneg _ hd _)) _)
    ?_ ?_
  · intro y
    by_cases hy : y ∈ N.forward p ⁻¹' cell
    · rw [indicator_of_mem hy]
      exact mul_le_of_le_one_left (weight_nonneg _ hd _) (hb _)
    · rw [indicator_of_notMem hy]
      exact weight_nonneg _ hd _
  · intro y hy
    by_cases hz : y ∈ N.forward p ⁻¹' cell
    · apply hs y hz
      intro he
      apply hy
      rw [indicator_of_mem hz, he, norm_zero, zero_mul]
    · exact False.elim (hy (indicator_of_notMem hz _))

/-- Conversion from the integral to the common zeroth and positive order
budget. The normalized length ratios u and v are 100 Q^CM and Q^1000. -/
private theorem budget {A D u v ν I V : ℝ} (ha : 0 < α) (ha' : α < 1)
    (hA : 0 < A) (hD : 0 < D) (hu : 1 ≤ u) (hv : 1 ≤ v) (hP : 1 ≤ P)
    (hd : d = D/u) (hr : r = D*v)
    (hν : 0 ≤ ν) (hν' : ν ≤ 2*V) (hI : 0 ≤ I)
    (hi : I ≤ integralCost α * P * (r * d^(-2-α)) * r^(α/4)) :
    (1 + 8*r*A/d) * (2 * (ν*d*I)) ≤
      ((1+8*A) * 4 * integralCost α) * (P * V * v^3 * u^3) * D^(-3*α/4) := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hd0 : 0 < d := hd ▸ div_pos hD hu0
  have hr0 : 0 < r := hr ▸ mul_pos hD hv0
  have hV : 0 ≤ V := by linarith
  have hcost := integralCost_pos ha
  have he : r/d = v*u := by rw [hd,hr]; field_simp
  have hzero : 1 + 8*r*A/d ≤ (1+8*A)*(v*u) := by
    rw [show 8*r*A/d = 8*A*(r/d) by ring, he]
    linarith only [one_le_mul_of_one_le_of_one_le hv hu]
  have hδ : d^(-α) ≤ D^(-α)*u := by
    rw [hd, Real.div_rpow hD.le hu0.le, Real.rpow_neg hu0.le, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hu ha'.le) (by positivity)
  have hR : r^(α/4) ≤ D^(α/4)*v := by
    rw [hr,Real.mul_rpow hD.le hv0.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hv (by linarith)) (by positivity)
  have hdI : d*I ≤ integralCost α * P * (v*u) * (D^(-α)*u) * (D^(α/4)*v) := by
    refine (mul_le_mul_of_nonneg_left hi hd0.le).trans ?_
    calc
      _ = integralCost α * P * (v*u) * d^(-α) * r^(α/4) := by
        rw [← he, show d^(-2-α) = d^(-α)/d^2 by
          rw [show -2-α = -α-2 by ring,Real.rpow_sub hd0,Real.rpow_two]]
        field_simp
      _ ≤ _ := by gcongr
  rw [mul_assoc ν]
  calc
    _ ≤ (1+8*A)*(v*u) *
        (2*(2*V*(integralCost α * P * (v*u) * (D^(-α)*u) * (D^(α/4)*v)))) := by gcongr
    _ = _ := by
      rw [show D^(-3*α/4) = D^(-α)*D^(α/4) by
        rw [← Real.rpow_add hD, show -α+α/4 = -3*α/4 by ring]]
      ring

def outer (b : ℝ) (n : ℕ) := (Scales.D 10 b n)^(3/4:ℝ)

theorem outer_power (b α : ℝ) (n : ℕ) :
    outer b n ^ α = Scales.D α b n ^ (15/2:ℝ) := by
  rw [outer,Scales.D,Scales.D,← Real.exp_mul,← Real.exp_mul,← Real.exp_mul]
  congr 1
  ring

private theorem scales (ha : 0 < α) (ha' : α < 1) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ,
      let r := Scales.D α b n * Scales.Q b (n+1)^1000
      4*r ≤ outer b n ∧ outer b n ^ (-α) ≤ r ^ (-1-α) := by
  filter_upwards [Scales.Q_le_D ha (by norm_num : (0:ℝ)<1) 1000,
    Scales.transport_scales 4] with b h hq n
  let D := Scales.D α b n
  let q := Scales.Q b (n+1)
  have hp : 1 ≤ q := Scales.one_le_Q _ _
  have h4 : 4 ≤ q := (hq n).2.2.2.trans (Real.rpow_le_self_of_one_le hp (by norm_num))
  have hpow : q^1000 ≤ D := by
    specialize h n
    rw [show (1000:ℝ) = ((1000:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one] at h
    exact h
  have hD : 4 ≤ D := (h4.trans (le_self_pow₀ hp (by norm_num : 1000 ≠ 0))).trans hpow
  have hD1 : 1 ≤ D := by linarith
  have hL : 1 ≤ outer b n := by
    unfold outer Scales.D
    exact Real.one_le_rpow (Real.one_le_exp (by positivity)) (by norm_num)
  have hL' : D^(15/2:ℝ) = outer b n ^ α := (outer_power _ _ _).symm
  have hr : D*q^1000 ≤ D^2 := by rw [pow_two]; gcongr
  constructor
  · calc
      _ ≤ D * D^2 := by gcongr
      _ = D^(3:ℝ) := by norm_num; ring
      _ ≤ D^(15/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      _ ≤ outer b n := hL'.le.trans (Real.rpow_le_self_of_one_le hL ha'.le)
  · rw [show -1-α = -(1+α) by ring, Real.rpow_neg (by positivity),
      Real.rpow_neg (by positivity)]
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    · calc
        _ ≤ (D^2)^(1+α) := Real.rpow_le_rpow (by positivity) hr (by positivity)
        _ ≤ D^(15/2:ℝ) := by
          rw [← Real.rpow_two,← Real.rpow_mul (by positivity : 0 ≤ D)]
          exact Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
        _ = _ := hL'

private theorem factor {q CM Y : ℝ} (hq : 0 < q) :
    q^Y * q^3 * (q^1000)^3 * (100 * q^CM)^3 =
      100^3 * q^(Y+3003+3*CM) := by
  rw [Real.rpow_add hq,Real.rpow_add hq, show 3*CM = CM*(↑(3:ℕ) : ℝ) by norm_num; ring,
    Real.rpow_mul_natCast hq.le]
  rw [show (3003:ℝ) = (↑(3003:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  ring

/-- Any fixed power of Q and positive constant fit in the α/4 margin. -/
private theorem absorb {η K Y : ℝ} (ha : 0 < α) (hη : 0 < η) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ,
      K * Scales.Q b (n+1) ^ Y * Scales.D α b n ^ (-3*α/4) ≤
        η * Scales.D α b n ^ (-α/2) := by
  filter_upwards [Scales.transport_scales (K/η),
    Scales.Q_le_D ha (by positivity : 0 < α/4) (1+Y)]
    with b hs h n
  let q := Scales.Q b (n+1)
  let D := Scales.D α b n
  have hq : 0 < q := Scales.Q_pos _ _
  have hD : 0 < D := Real.exp_pos _
  have hc : K ≤ η*q := by
    have hq' : K/η ≤ q := (hs n).2.2.2.trans (Real.rpow_le_self_of_one_le
      (Scales.one_le_Q _ _) (by norm_num))
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp hq'
  calc
    _ ≤ η*q * q^Y * D ^ (-3*α/4) := by gcongr
    _ = η * q^(1+Y) * D^(-3*α/4) := by rw [Real.rpow_add hq, Real.rpow_one, mul_assoc η]
    _ ≤ η * D^(α/4) * D^(-3*α/4) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h n) hη.le) (by positivity)
    _ = _ := by rw [mul_assoc,← Real.rpow_add hD, show α/4 + -3*α/4 = -α/2 by ring]


private theorem small_cell {δ : ℝ} {b : ℝ} {n : ℕ}
    (hb : 16 ≤ b) (hδ : 0 < δ) (hw : δ ≤ 2 * exp (-√(Scales.L b n)))
    (hR : 4*r ≤ outer b n) (hr : 1 ≤ r) (hd : d ≤ r) :
    δ*d ≤ 1 ∧ 2*δ*(2*r) < π/2 := by
  have hy : 4 ≤ √(Scales.L b n) :=
    (Real.le_sqrt (by norm_num) (by linarith [Scales.initial_le_L (by linarith : 1 ≤ b) n])).mpr
      (by linarith [Scales.initial_le_L (by linarith : 1 ≤ b) n])
  have he : 2 < exp (37/40 * √(Scales.L b n)) := by
    linarith [Real.add_one_le_exp (37/40 * √(Scales.L b n))]
  have htotal : δ*(4*r) < 1 := by
    calc
      _ ≤ 2 * exp (-√(Scales.L b n)) * outer b n := by gcongr
      _ = 2 / exp (37/40 * √(Scales.L b n)) := by
        rw [outer,Scales.D, ← Real.exp_mul, mul_assoc, ← Real.exp_add,
          show -√(Scales.L b n) + 10/100 * √(Scales.L b n) * (3/4) =
            -(37/40 * √(Scales.L b n)) by ring, exp_neg]
        ring
      _ < 1 := (div_lt_one (exp_pos _)).mpr he
  exact ⟨(mul_le_mul_of_nonneg_left (by linarith : d ≤ 4*r) hδ.le).trans htotal.le,
    by linarith [Real.two_le_pi]⟩

/-- The mass inequality of `StripFraction.packet_fraction`, at the actual
scales of ou:par2. The first scale is uniform over all frames, data, times
and indices. Here the set U can be the union of the transported supports
over the time interval, as in `Spread.controlled_spread`. -/
theorem mass_small {A CM η : ℝ} (ha : 0 < α) (ha' : α < 1) (hA : 0 < A)
    (hCM : 0 ≤ CM) (hη : 0 < η) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ,
      let q := Scales.Q b (n+1)
      let D := Scales.D α b n
      let L := outer b n
      let d := D/(100*q^CM)
      let R := D*q^1000
      ∀ {X : Type*} [TopologicalSpace X] (N : Rect X) (p : X) (f : Field) (a : ℝ)
        (U : Set Point), Continuous f → (∀ y, ‖f y‖ ≤ 1) →
        (∀ y, N.forward p y ∈ cell → f (N.forward p y) ≠ 0 → y ∈ U) → 0 ∈ U →
        (∀ z, 1 ≤ z → z ≤ L → height U z ≤ q^(10/α + 8*count α) * (z^(α/4) + z*L^(-α))) →
        |a| * N.δ p ^ (-α) ≤ 2 * Scales.H b (n+1) →
        ∀ x : Point, ‖x‖ ≤ 2*R →
        (1 + 8*R*A/d) * (2 * (|a| * N.δ p^(-α) * d * mass N p cell f α d x)) ≤
          η * D^(-α/2) := by
  let Y := 10/α + 8*count α
  let K := ((1+8*A) * 4 * integralCost α) * 100^3
  filter_upwards [scales ha ha', absorb (K := K) (Y := Y+3003+3*CM) ha hη,
    eventually_gt_atTop 0] with b hs h hb n
  intro q D L d R X _ N p f a U hf hunit hsup h0 hY hν x hx
  have hq : 1 ≤ q := Scales.one_le_Q _ _
  have hD : 1 ≤ D := Real.one_le_exp (by positivity)
  have hD0 := zero_lt_one.trans_le hD
  have hu : 1 ≤ 100*q^CM := one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_rpow hq hCM)
  have hv : 1 ≤ q^1000 := one_le_pow₀ hq
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hD hv
  have hd : 0 < d := div_pos hD0 (zero_lt_one.trans_le hu)
  have hdr : d ≤ R := (div_le_self hD0.le hu).trans (le_mul_of_one_le_right hD0.le hv)
  have hP : 1 ≤ q^Y := Real.one_le_rpow hq (by unfold Y; positivity)
  have hmass := mass_bound N p ha ha' hR (hs n).1 hd hdr hP (hs n).2 hY h0 hf hunit hsup hx
  have hν' : |a| * N.δ p ^ (-α) ≤ 2 * q^3 := by
    refine hν.trans (mul_le_mul_of_nonneg_left ((Scales.H_bound hb _).trans ?_) (by norm_num))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
  have hδ := N.pos p
  refine (budget (u := 100*q^CM) (v := q^1000) ha ha' hA hD0 hu hv hP rfl rfl
    (by positivity) hν' (mass_nonneg N p _ _ _ hd _) hmass).trans ?_
  rw [factor (zero_lt_one.trans_le hq), ← mul_assoc]
  exact h n


open MovingFrame StripGevrey StripFraction

set_option maxRecDepth 12000 in
/-- The self term in ou:Vgoal, simultaneously at every order including zero.
The Gevrey constant is chosen from the kernel before the strip parameters
and the requested fraction. The spreading estimate is proved internally,
from the preceding induction hypotheses of ou:spread. -/
theorem self_at_scales {ρ : ℝ → ℝ} {C : ℝ} (ha : 0 < α) (ha' : α < 1)
    (hc : HeatCutoff.Cutoff ρ C) (hρ : ∀ t, ρ (-t) = ρ t) :
    ∃ A : ℝ, 0 < A ∧ ∀ {CM c CH Aold η : ℝ},
      0 ≤ CM → 0 < c → 0 ≤ CH → 0 ≤ Aold → 0 < η →
      ∀ᶠ b : ℝ in atTop, ∀ {a : StripSpace.Parameters},
        a.α = α → a.c = c → a.L = Scales.L b → StripData.Conclusions a →
        ∀ {v : StripSource.Family a (b^40)} {p : a.space} {M : ℝ → Mat}
          {F : Frame (b^40) M} {n : ℕ},
        SpreadPhysical.Hypotheses v p F n b CH Aold →
        ∀ (t : Icc (0:ℝ) (b^40)) (N : Rect (a.space × Icc 0 (b^40))),
        N.δ (p,t) = F.δ (a.width n) t → N.forward (p,t) = F.A (a.width n) t →
        let q := Scales.Q b (n+1)
        let D := Scales.D α b n
        let d := D/(100*q^CM)
        Fraction η α D A d (D*q^1000) (selfTerm v n N ρ d (p,t)) := by
  obtain ⟨A,hA,hfrac⟩ := packet_fraction ha ha' hc hρ
  refine ⟨A,hA,?_⟩
  intro CM c CH Aold η hCM hc' hCH hAold hη
  obtain ⟨K,_,hspread⟩ := SpreadPhysical.spread_at_scales ha ha' hc' hCH hAold
  filter_upwards [hspread, mass_small ha ha' hA hCM hη, scales ha ha', eventually_ge_atTop 16]
    with b hsp hm hs hb
  intro a heq hca hL hdata v p M F n hin t N hδ hN q D d
  subst α c
  obtain ⟨G,hY⟩ := hsp rfl rfl hL hdata hin
  have hw : N.δ (p,t) ≤ 2 * Real.exp (-√(Scales.L b n)) := by
    have hg := G.growth 0 (left_mem_Icc.mpr (v.solves p).positive.le) t t.property
    rw [F.g_zero] at hg
    rw [hδ, Frame.δ, div_le_iff₀ (F.positive _ t.property),StripSpace.Parameters.width,hL]
    linarith only [mul_le_mul_of_nonneg_left hg (Real.exp_pos (-√(Scales.L b n))).le]
  have hq : 1 ≤ q := Scales.one_le_Q _ _
  have hD : 1 ≤ D := Real.one_le_exp (by positivity)
  have hD0 := zero_lt_one.trans_le hD
  have hu : 1 ≤ 100*q^CM := one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_rpow hq hCM)
  have hv : 1 ≤ q^1000 := one_le_pow₀ hq
  have hR : 1 ≤ D*q^1000 := one_le_mul_of_one_le_of_one_le hD hv
  have hR0 := lt_of_lt_of_le (show (0:ℝ) < 1 by norm_num) hR
  have hd : 0 < d := div_pos hD0 (zero_lt_one.trans_le hu)
  have hdr : d ≤ D*q^1000 :=
    (div_le_self hD0.le hu).trans (le_mul_of_one_le_right hD0.le hv)
  obtain ⟨hsmall,hcell⟩ := small_cell hb (N.pos (p,t)) hw (hs n).1 hR hdr
  have hf := (StripMatrix.strip_smooth v (n+1) (p,t)).1
  rw [self_eq]
  refine hfrac (R := D*q^1000) (D := D) (d := d) (η := η) N (p,t) (Subset.refl cell) measurableSet_Icc StripTrace.cell_even hf
    (v.strip_even ha'.le (n+1) (p,t)) hR0 hD0 hd hη.le hsmall hcell (a.amplitude p (n+1)) ?_
  intro x hx
  refine hm n N (p,t) (v.strip (n+1) (p,t)) (a.amplitude p (n+1))
    (SpreadPhysical.occupied v p F n) hf.continuous ?_
    (fun y _ hy => SpreadPhysical.occupied_mem t N hN y hy)
    (SpreadPhysical.occupied_zero ha') hY ?_ x (mem_closedBall_zero_iff.mp hx)
  · intro y
    have hu := (a.stripBounds p.property).range (n+1) (v.back (p,t) y)
    exact (Real.norm_of_nonneg hu.1).le.trans hu.2
  · rw [abs_of_pos (hdata.amplitudes _ _),hδ]
    exact hin.rate t

end Gsqg.StripSelf
