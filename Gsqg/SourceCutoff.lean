module

public import Gsqg.SlowLinear
public import Gsqg.StripLinearSplit
public import Gsqg.TimeChange
public import Gsqg.Mixed

@[expose] public section

/-!
# Cutoff terms in the source in Lemma 5.8

We split the actual difference of the two graph operators, on the same
closed vertical faces, into a constant jet and a regular operator. The
rank-one part is estimated with its horizontal factor still attached.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Real Gsqg.GraphFront

namespace Gsqg.SourceCutoff

open GraphExistence GraphFront VerticalJet TruncatedFrequency
open Weighted (Front both)
open GraphDuhamel (constant constant_value constant_norm)
open FrozenKernel (G)

variable {α d : ℝ} (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (F : Front)

abbrev J (F : Front) := Jet (both F) 1
abbrev Op (F : Front) := J F →L[ℂ] J F

def full (κ : ℝ) : Op F :=
  SlowSymbol.convolution F 1 ((kernel ha h1 |κ|).restrict Window) -
    prodCLM (both F) 1 (base F 1 ha h1)

def discrepancy (κ : ℝ) : Op F :=
  SlowSymbol.symbol ha h1 hd F 1 κ - full ha h1 F κ

def singular (α d κ : ℝ) := gamma α d κ - G α |κ| 0

def centered (κ : ℝ) : C(Window,ℂ) :=
  SlowSymbol.kernel ha h1 hd κ - (kernel ha h1 |κ|).restrict Window -
    ContinuousMap.const _ (singular α d κ : ℂ)

def remainder (κ : ℝ) : Op F :=
  SlowSymbol.convolution F 1 (centered ha h1 hd κ) -
    prodCLM (both F) 1 (SlowSymbol.drift ha h1 hd F 1 - base F 1 ha h1)

def mean (u : J F) : ℂ :=
  ∫ y in both F, signed F y * Compactness.rep (coord (both F) 1 0 u) y

def rank (κ : ℝ) (u : J F) : ℂ := (singular α d κ : ℂ) * mean F u

theorem scalar_operator (z : ℂ) (u : J F) :
    SlowSymbol.convolution F 1 (ContinuousMap.const _ z) u =
      constant F (z * mean F u) := by
  apply coord_zero_injective _ _ (both_local F) (unique_diff F)
  ext y : 1
  rw [constant_value, SlowSymbol.convolution, coord_convolveJetCLM, coord_zero_prod,
      rep_mul, profile_eq, mean, ← integral_const_mul]
  rfl

theorem split (κ : ℝ) (u : J F) :
    discrepancy ha h1 hd F κ u =
      remainder ha h1 hd F κ u + constant F (rank F κ u (α := α) (d := d)) := by
  rw [rank, ← scalar_operator]
  simp only [discrepancy, SlowSymbol.symbol, full, remainder, centered, ContinuousMap.coe_mk,
    map_sub, sub_apply]
  abel

theorem centered_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℝ, ∀ hd : 8 ≤ d, ∀ κ : ℝ,
      ‖centered ha h1 hd κ‖ ≤ K * d ^ (-1-α) := by
  obtain ⟨K,hK,h⟩ := Gdiff ha h1 0
  refine ⟨K,hK,?_⟩
  intro d hd κ
  have hdp : 0 < d := by linarith
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun v => ?_
  change ‖((finite α d κ v : ℂ) - kernel ha h1 |κ| v) - (singular α d κ : ℂ)‖ ≤ _
  rw [kernel_apply _ _ (abs_nonneg _), ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, singular, ← sub_add]
  simpa only [iteratedDeriv_zero] using h d κ v hd (SlowSymbol.window v)

theorem drift_difference :
    ‖SlowSymbol.drift ha h1 hd F 1 - base F 1 ha h1‖ ≤
      volume.real (both F) * ‖centered ha h1 hd 0‖ * ‖profile F 1‖ := by
  rw [norm_eq_sum, norm_eq_sum _ _ (profile F 1), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [map_sub]
  change ‖smearCLM _ (SlowSymbol.centered ha h1 hd) (coord _ _ i (profile F 1)) -
    smearCLM _ ((kernel ha h1 0).restrict Window) (coord _ _ i (profile F 1))‖ ≤ _
  have he : SlowSymbol.centered ha h1 hd - (kernel ha h1 0).restrict Window =
      centered ha h1 hd 0 := by
    simp only [centered, singular, abs_zero, FrozenKernel.G_origin, sub_zero, SlowSymbol.centered]
    abel
  rw [← sub_apply, ← map_sub, he]
  exact smear_norm _ _

set_option maxHeartbeats 1200000 in
theorem regular :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℝ, ∀ hd : 8 ≤ d, ∀ κ : ℝ,
      ‖remainder ha h1 hd F κ‖ ≤ K * d ^ (-1-α) := by
  obtain ⟨A,hA,h⟩ := centered_bound ha h1
  let P := prodCLM (both F) 1 (profile F 1)
  let V := volume.real (both F)
  let M := V * ‖profile F 1‖
  have hV : 0 ≤ V := by unfold V; positivity
  have hP := P.opNorm_nonneg
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨(V * ‖P‖ + 1 + 3 * M) * A, by positivity, ?_⟩
  intro d hd κ
  have hdp : 0 < d := by linarith
  have hB : ‖SlowSymbol.drift ha h1 hd F 1 - base F 1 ha h1‖ ≤ M * (A*d^(-1-α)) := by
    refine (drift_difference ha h1 hd F).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (h _ hd 0) hM
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have hD : ‖SlowSymbol.convolution F 1 (centered ha h1 hd κ) u‖ ≤
      V * ‖P‖ * ‖centered ha h1 hd κ‖ * ‖u‖ :=
    GraphExistence.norm_convolveJet (both_local F) P (flat_prod (profile_flat F 1)) _ _
  rw [remainder, sub_apply]
  refine (norm_sub_le _ _).trans ?_
  have hprod := norm_prodCLM_le _ 1 (SlowSymbol.drift ha h1 hd F 1 - base F 1 ha h1) u
  rw [show (2:ℝ)^(1+1:ℕ)-1 = 3 by norm_num] at hprod
  refine (add_le_add hD hprod).trans ?_
  calc
    _ ≤ (V * ‖P‖ + 1) * (A*d^(-1-α)) * ‖u‖ + 3 * (M * (A*d^(-1-α))) * ‖u‖ := by
      exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_add_of_nonneg_right zero_le_one)
          (h _ hd κ) (norm_nonneg _) (by positivity)) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (norm_nonneg _))
    _ = _ := by ring

include ha h1 in
theorem weighted_scalar :
    ∃ K : ℝ, 0 < K ∧ ∀ d κ : ℝ, 8 ≤ d →
      |κ| * |singular α d κ| * (1+|κ| *d)^3 ≤ K * d ^ (-α) := by
  obtain ⟨K,hK,h⟩ := gdiff ha h1 4
  refine ⟨K,hK,?_⟩
  intro d κ hd
  have hp : 0 < d := by linarith
  by_cases hk : κ = 0
  · rw [hk, abs_zero,zero_mul,zero_mul]
    positivity
  have hx := abs_pos.mpr hk
  have ht : 0 < 1 + |κ| * d := by positivity
  have hκ : |κ| * |κ| ^ (α-1) = |κ| ^ α := by
    nth_rw 1 [← Real.rpow_one |κ|]
    rw [← Real.rpow_add hx, show (1 : ℝ) + (α-1) = α by ring]
  have hx' : (|κ| *d)^α ≤ 1 + |κ| *d := by
    rcases le_total (|κ| *d) 1 with hh|hh
    · exact (Real.rpow_le_one (by positivity) hh ha.le).trans (by linarith [mul_pos hx hp])
    · exact (Real.rpow_le_self_of_one_le hh h1.le).trans (by linarith)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h d κ hp hk) hx.le) (pow_nonneg ht.le 3)).trans ?_
  rw [← mul_assoc, mul_left_comm |κ| K, hκ]
  have he : |κ|^α ≤ (1+|κ| *d)*d^(-α) := by
    rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      ← Real.mul_rpow hx.le hp.le]
    exact hx'
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hK.le) (by positivity))
    (by positivity)).trans_eq ?_
  field_simp

include ha h1 in
theorem fundamental_scalar :
    ∃ K : ℝ, 0 < K ∧ ∀ d κ : ℝ, 8 ≤ d → √d ≤ |κ| * d →
      |singular α d κ| ≤ K * d ^ (-1-α) := by
  obtain ⟨K,hK,h⟩ := weighted_scalar ha h1
  refine ⟨K,hK,?_⟩
  intro d κ hd hk
  have hp : 0 < d := by linarith
  have hp' : 0 < |κ| * d := (Real.sqrt_pos_of_pos hp).trans_le hk
  have hu : d^2 ≤ (|κ| * d)^4 := by
    convert pow_le_pow_left₀ (Real.sqrt_nonneg d) hk 4 using 1
    rw [show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt hp.le]
  have hv : d ≤ |κ| * (1+|κ| * d)^3 := by
    apply le_of_mul_le_mul_right _ hp
    rw [← sq,mul_right_comm]
    refine hu.trans ?_
    rw [show 4 = 1+3 from rfl, pow_add,pow_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp'.le (by linarith) _) (by positivity)
  apply le_of_mul_le_mul_right _ hp
  refine (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans ?_
  rw [← mul_assoc,mul_comm |singular _ _ _|, mul_assoc K, ← Real.rpow_add_one hp.ne',
    show -1-α+1 = -α by ring]
  exact h d κ hd

theorem mean_eq (u : J F) : constant F (mean F u) =
    SlowSymbol.convolution F 1 (ContinuousMap.const _ 1) u := by
  rw [scalar_operator, one_mul]

theorem mean_bound (u : J F) :
    ‖mean F u‖ ≤ ‖SlowSymbol.convolution F 1 (ContinuousMap.const _ 1)‖ * ‖u‖ := by
  rw [← constant_norm (F := F), mean_eq]
  exact ContinuousLinearMap.le_opNorm _ _

theorem high :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℝ, ∀ hd : 8 ≤ d, ∀ κ : ℝ, √d ≤ |κ| * d →
      ‖SlowSymbol.symbol ha h1 hd F 1 κ - full ha h1 F κ‖ ≤ K * d ^ (-1-α) := by
  obtain ⟨K,hK,hR⟩ := regular ha h1 F
  obtain ⟨A,hA,h⟩ := fundamental_scalar ha h1
  let B := ‖SlowSymbol.convolution F 1 (ContinuousMap.const _ 1)‖
  have hB : 0 ≤ B := ContinuousLinearMap.opNorm_nonneg _
  refine ⟨K+A*B,by positivity,?_⟩
  intro d hd κ hk
  have hp : 0 < d := by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  change ‖discrepancy ha h1 hd F κ u‖ ≤ _
  rw [split,add_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((remainder ha h1 hd F κ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hR _ hd _) (norm_nonneg _))
  · rw [constant_norm,rank,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [mul_right_comm A B,mul_assoc (A * d^(-1-α))]
    exact mul_le_mul (h _ _ hd hk) (mean_bound F _) (norm_nonneg _) (by positivity)

/-- The rank-one term, with exactly the two frequency factors of §5.7. -/
theorem all_frequencies {lo : ℝ} (hlo : 0 < lo) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℝ, ∀ hd : 8 ≤ d, ∀ lam k : ℝ, lo ≤ lam →
      ∀ u : J F, ‖remainder ha h1 hd F (lam*k) u‖ +
        (min 1 |k| + lam * |k|) * ‖rank F (lam*k) u (α := α) (d := d)‖ ≤
        K * d ^ (-α) * ‖u‖ := by
  obtain ⟨A,hA,h⟩ := weighted_scalar ha h1
  obtain ⟨B,hB,hR⟩ := regular ha h1 F
  let C := ‖SlowSymbol.convolution F 1 (ContinuousMap.const _ 1)‖
  have hC : 0 ≤ C := ContinuousLinearMap.opNorm_nonneg _
  refine ⟨B+(1+lo⁻¹)*A*C,by positivity,?_⟩
  intro d hd lam k hlam u
  have hp : 0 < d := by linarith
  have hlamp := hlo.trans_le hlam
  have hh : min 1 |k| + lam * |k| ≤ (1+lo⁻¹)*|lam*k| := by
    rw [abs_mul,abs_of_pos hlamp,add_mul,one_mul,← mul_assoc lo⁻¹]
    have hn := mul_le_mul_of_nonneg_right
      (show 1 ≤ lo⁻¹ * lam by rw [← div_eq_inv_mul,one_le_div hlo]; exact hlam) (abs_nonneg k)
    linarith [min_le_right (1:ℝ) |k|]
  have hsig : |lam*k| * |singular α d (lam*k)| ≤ A*d^(-α) := by
    refine le_trans ?_ (h d (lam*k) hd)
    exact le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  rw [add_mul B,add_mul (B * d^(-α))]
  refine add_le_add (((remainder ha h1 hd F (lam*k)).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right ((hR d hd (lam*k)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by linarith : 1 ≤ d) (by linarith)) hB.le)) (norm_nonneg _))) ?_
  refine (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans ?_
  rw [rank,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ = (1+lo⁻¹) * (|lam*k| * |singular α d (lam*k)|) * ‖mean F u‖ := by ring
    _ ≤ (1+lo⁻¹) * (A*d^(-α)) * (C*‖u‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsig (by positivity)) (mean_bound F _)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

def first (κ B Bhat : ℝ) (u : J F) :=
  discrepancy ha h1 hd F κ u + ((B-Bhat : ℝ) : ℂ) • prodCLM (both F) 1 (axis F 1) u

theorem first_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℝ, ∀ hd : 8 ≤ d, ∀ κ : ℝ, √d ≤ |κ| * d →
    ∀ B Bhat : ℝ, ∀ u : J F,
      ‖first ha h1 hd F κ B Bhat u‖ ≤ K * (d ^ (-1-α) + |Bhat-B|) * ‖u‖ := by
  obtain ⟨A,hA,h⟩ := high ha h1 F
  let Y := prodCLM (both F) 1 (axis F 1)
  refine ⟨A + ‖Y‖,add_pos_of_pos_of_nonneg hA Y.opNorm_nonneg,?_⟩
  intro d hd κ hk B Bhat u
  have hp : 0 < d := by linarith
  rw [first, mul_add (A + ‖Y‖),add_mul ((A+‖Y‖)*d^(-1-α))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ((discrepancy ha h1 hd F _).le_opNorm _).trans ?_
    exact mul_le_mul_of_nonneg_right ((h _ hd _ hk).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right Y.opNorm_nonneg)
        (by positivity))) (norm_nonneg _)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,mul_comm (A+_),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Y.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hA.le) (norm_nonneg _))) (abs_nonneg _)

section Scales

open StripTimes StripLinearLow
variable {lo l M : ℝ}

def length (α M l : ℝ) := Real.exp (α/100 * √l) / (100 * q l ^ M)

lemma length_pos (α M l : ℝ) : 0 < length α M l := by
  unfold length
  have hq := q_pos l
  positivity

theorem tiny_pos (l : ℝ) : 0 < tiny (nextScale l) := Real.exp_pos _

theorem tiny_sq (l : ℝ) : tiny (nextScale l) ^ 2 = epsilon l := by
  simpa only [tiny_eq_sqrt, epsilon] using Real.sq_sqrt (Real.exp_pos (-(nextScale l ^ (1 / 15 : ℝ)))).le

theorem tiny_le (l : ℝ) (hl : 0 ≤ l) : tiny (nextScale l) ≤ 1 := by
  rw [tiny,Real.exp_le_one_iff]
  have hx : 0 ≤ nextScale l := Real.rpow_nonneg (by positivity) _
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg hx _)) (by norm_num)

include ha in
theorem reduction (M : ℝ) :
    ∀ᶠ l : ℝ in atTop, length α M l ^ (-α) ≤ epsilon l ^ 2 := by
  filter_upwards [strip_comparisons ha zero_lt_one 0 M] with l h
  have hm := h.2.1
  rw [Real.rpow_zero,one_mul] at hm
  refine le_trans ?_ hm
  refine (le_add_of_nonneg_left ?_).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  positivity

theorem epsilon_tends : Tendsto epsilon atTop (nhds 0) := by
  unfold epsilon nextScale
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/15)).comp
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/4)))

include ha in
theorem length_tends (M : ℝ) : Tendsto (length α M) atTop atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  let T := max 1 B
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have he : Tendsto (fun l => epsilon l ^ 2) atTop (nhds 0) := by
    simpa using epsilon_tends.pow 2
  filter_upwards [reduction ha M, he.eventually (gt_mem_nhds
    (Real.rpow_pos_of_pos ht (-α)))] with l hr hl
  apply le_trans (show B ≤ T from le_max_right _ _)
  by_contra! h
  exact (not_lt.mpr (Real.rpow_le_rpow_of_nonpos (length_pos α M l) h.le
    (by linarith))) (hr.trans_lt hl)

include ha in
theorem absorb {C : ℝ} (hC : 0 ≤ C) (n : ℕ) (M : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      C * (length α M l ^ (-α) + epsilon l ^ 2) * q l ^ n ≤
        epsilon l * tiny (nextScale l) := by
  filter_upwards [tendsto_q.eventually_ge_atTop (2*C), reduction ha M,
    strip_comparisons ha zero_lt_one (((n+1:ℕ):ℝ) * 2) M] with l hq hr hε
  have hp := q_pos l
  have hδ := tiny_pos l
  have hδ' : q l ^ (n+1) * tiny (nextScale l) ≤ 1 := by
    have hr' := hε.2.2.1
    rw [Real.rpow_neg hp.le, Real.rpow_mul hp.le,Real.rpow_two,Real.rpow_natCast,
      ← one_div,le_div_iff₀ (by positivity)] at hr'
    apply (sq_le_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow, tiny_sq, mul_comm, one_pow]
    exact hr'
  calc
    _ ≤ C * (epsilon l ^ 2 + epsilon l ^ 2) * q l ^ n := by gcongr
    _ = (2*C) * q l ^ n * epsilon l ^ 2 := by ring
    _ ≤ q l * q l ^ n * epsilon l ^ 2 := by gcongr
    _ = epsilon l * tiny (nextScale l) * (q l ^ (n+1) * tiny (nextScale l)) := by
      rw [← tiny_sq l, pow_succ]
      ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le hδ.le) hδ'

include ha in
theorem high_window (M : ℝ) (hlo : 0 < lo) :
    ∀ᶠ l : ℝ in atTop, 8 ≤ length α M l ∧ ∀ κ : ℝ, lo ≤ |κ| →
      √(length α M l) ≤ |κ| * length α M l := by
  filter_upwards [(length_tends ha M).eventually_ge_atTop 8,
    (length_tends ha M).eventually_ge_atTop ((lo⁻¹)^2)] with l hd h
  let d := length α M l
  have hp : 0 < d := length_pos _ _ _
  refine ⟨hd,fun κ hk => ?_⟩
  have hs : 1 ≤ lo * √d := by
    rw [mul_comm, ← inv_le_iff_one_le_mul₀ hlo]
    exact (Real.le_sqrt (by positivity) hp.le).mpr h
  calc
    √d ≤ lo * √d * √d := le_mul_of_one_le_left (Real.sqrt_nonneg _) hs
    _ = lo * d := by rw [mul_assoc, Real.mul_self_sqrt hp.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right hk hp.le

end Scales

end Gsqg.SourceCutoff
