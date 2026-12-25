module

public import Gsqg.Scales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The scalar comparisons of §6, in the notation of `ou:seq` and `ou:par2`.
Here `l` is the *previous* scale, and `g` is the length in the previous
frame at the time of interest. All limits are taken after fixing α.
-/

noncomputable section

open Real Filter
open scoped Topology

namespace Gsqg.Widths

/-- Width at time zero for a strip of index at least two. -/
def w (l : ℝ) := exp (-√l)

/-- The radius in strip coordinates, as a function of the previous scale. -/
def Rb (α l : ℝ) :=
  exp (α / 100 * √l) * exp (log (l ^ (5 / 4 : ℝ)) ^ 2) ^ 1000

theorem w_pos (l : ℝ) : 0 < w l := exp_pos _

/-- ou:widths, lower and upper bounds on δ from (M1). -/
theorem width_bounds {C l g R : ℝ} (hC : 1 ≤ C) (hl : 4 ≤ l)
    (hg : 1 / 2 ≤ g) (hgR : g ≤ 2 * R) (hR : R ≤ exp (C*l)) :
    exp (-2*C*l) ≤ w l / g ∧ w l / g ≤ 2 * exp (-√l) := by
  have hg' : 0 < g := by linarith
  have hl' : 0 ≤ l := by linarith
  constructor
  · apply (le_div_iff₀ hg').mpr
    calc
      exp (-2*C*l) * g ≤ exp (-2*C*l) * (exp 1 * exp (C*l)) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        exact hgR.trans (mul_le_mul (by linarith [add_one_le_exp (1:ℝ)]) hR
          (by linarith) (exp_pos _).le)
      _ ≤ w l := by
        rw [← exp_add, ← exp_add, w, exp_le_exp]
        nlinarith [sq_sqrt hl', sq_nonneg (√l - 1), mul_le_mul_of_nonneg_right hC hl']
  · apply (div_le_iff₀ hg').mpr
    unfold w
    nlinarith [exp_pos (-√l)]

/-- The growth multiplier ν in ou:widths. -/
theorem rate_bounds {α H g R : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hH : 0 < H) (hg : 0 < g) (hgR : g ≤ 2 * R) :
    0 < H * (g / R) ^ α ∧ H * (g / R) ^ α ≤ 2 * H := by
  have hR : 0 < R := by linarith
  constructor
  · positivity
  · rw [mul_comm H]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hR).mpr hgR) hα).trans
        (Real.rpow_le_self_of_one_le (by norm_num) hα')) hH.le

/-- The N₁ in (S₁) costs only a fixed polynomial of the first scale. -/
theorem first_comparison {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ N lam : ℝ, 0 < N → N ≤ l ^ C → b ≤ lam →
      2 * exp (-(√l / 10)) ≤ γ * (lam / N) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop (2*C) (show (0:ℝ) < 1 / 10 by norm_num)).bound
    (show 0 < γ*b/2 by positivity)
  filter_upwards [Real.tendsto_sqrt_atTop.eventually h, eventually_ge_atTop 0] with l hl hl'
  intro N lam hN hN' hb'
  simp only [Real.rpow_mul (Real.sqrt_nonneg l) (2 : ℝ) C, Real.rpow_two, Real.sq_sqrt hl',
    Real.norm_of_nonneg (Real.rpow_nonneg hl' C), Real.norm_of_nonneg (Real.exp_pos _).le] at hl
  rw [exp_neg, ← mul_div_assoc, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (exp_pos _) hN).mpr
  calc
    2 * N ≤ 2 * l ^ C := by gcongr
    _ ≤ γ*b * exp (√l / 10) := by
      rw [show (1:ℝ)/10 * √l = √l / 10 by ring] at hl
      linarith
    _ ≤ _ := by gcongr

/-- For j ≥ 3, √L_{j-2} is l^(2/5), negligible compared to √l. -/
theorem later_comparison {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ l : ℝ in atTop, ∀ p : ℝ, 0 < p → l = p ^ (5 / 4 : ℝ) →
      2 * exp (-(√l / 10)) ≤ γ * w p := by
  filter_upwards [(tendsto_rpow_atTop (show (0:ℝ) < 1 / 10 by norm_num)).eventually_ge_atTop 20,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (20 * log (2/γ))] with l h₁ h₂
  intro p hp he
  have hl : 0 < l := he.symm ▸ Real.rpow_pos_of_pos hp _
  have h₃ : l ^ (2/5 : ℝ) = √p := by
    rw [he, ← Real.rpow_mul hp.le, sqrt_eq_rpow]
    norm_num
  have h₄ : l ^ (1/10 : ℝ) * l ^ (2/5 : ℝ) = √l := by
    rw [← Real.rpow_add hl, sqrt_eq_rpow]
    norm_num
  have h₅ := mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hl.le (2/5))
  rw [h₄, h₃] at h₅
  rw [w, ← div_le_iff₀' hγ, mul_div_right_comm,
    ← exp_log (show 0 < 2 / γ by positivity), ← exp_add, exp_le_exp]
  linarith

/-- One-step width comparison in both cases of ou:widths. The second
disjunct uses precisely the stretch comparison g_{j-2} ≤ 2 g_{j-1}. -/
theorem width_step {γ b : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1) (hb : 0 < b) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ g δprev : ℝ, 1/2 ≤ g →
      ((∃ N lam : ℝ, 0 < N ∧ N ≤ l ^ C ∧ b ≤ lam ∧ δprev = lam / N) ∨
       (∃ p gp : ℝ, 0 < p ∧ l = p ^ (5 / 4 : ℝ) ∧ 0 < gp ∧ gp ≤ 2*g ∧
          δprev = w p / gp)) →
      w l / g ≤ exp (-(9/10)*√l) * (γ * δprev) ∧
      exp (-(9/10)*√l) * (γ * δprev) ≤ δprev := by
  filter_upwards [first_comparison hγ hb C, later_comparison hγ] with l hfirst hlater
  intro g δprev hg hd
  have hg' : 0 < g := by linarith
  have hfactor : w l = exp (-(9/10)*√l) * exp (-(√l/10)) := by
    rw [w, ← exp_add]
    congr 1
    ring
  have h : exp (-(√l/10)) ≤ g * (γ * δprev) := by
    rcases hd with ⟨N, lam, hN, hN', hb', rfl⟩ | ⟨p, gp, hp, he, hgp, hgg, rfl⟩
    · have hlam := hb.trans_le hb'
      nlinarith only [hfirst N lam hN hN' hb',
        mul_le_mul_of_nonneg_right hg (show 0 ≤ γ * (lam / N) by positivity)]
    · rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hgp]
      nlinarith only [mul_le_mul_of_nonneg_left hgg (exp_pos (-(√l/10))).le,
        mul_le_mul_of_nonneg_left (hlater p hp he) (show 0 ≤ g by linarith)]
  have hδ : 0 < δprev := by
    by_contra! hneg
    have hneg' := mul_nonpos_of_nonneg_of_nonpos hg'.le
      (mul_nonpos_of_nonneg_of_nonpos hγ.le hneg)
    linarith [exp_pos (-(√l/10))]
  constructor
  · rw [hfactor, div_le_iff₀ hg', mul_assoc, mul_comm (γ * δprev)]
    exact mul_le_mul_of_nonneg_left h (exp_pos _).le
  · calc
      _ ≤ 1 * (1 * δprev) := by
        apply mul_le_mul _ (mul_le_mul_of_nonneg_right hγ' hδ.le) (by positivity) zero_le_one
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
          (Real.sqrt_nonneg l))
      _ = δprev := by ring

/-- ou:X, before the definition of the compact convex set. The coefficient
`9/10` works even at α = 1 for this scalar estimate alone. -/
theorem support_bound {α : ℝ} (hα : α ≤ 1) :
    ∀ᶠ l : ℝ in atTop, Rb α l * w l ≤ exp (-(9 / 10) * √l) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1 / 2 by norm_num)).bound
    (show (0:ℝ) < 1 / 20000 by norm_num)
  filter_upwards [h, eventually_gt_atTop 0] with l hlog hl
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hlog
  rw [Rb, w, ← exp_natCast_mul, ← exp_add, ← exp_add, exp_le_exp, Real.log_rpow hl]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right hα (Real.sqrt_nonneg l)]

/-- The outer support shrinks to the origin, used in the proof of in:main. -/
theorem tendsto_support {α : ℝ} (hα : α ≤ 1) :
    Tendsto (fun l => Rb α l * w l) atTop (𝓝 0) := by
  have h := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_const_mul_atTop_of_pos (show 0 < (9 : ℝ) / 10 by norm_num)).mpr
      Real.tendsto_sqrt_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun l => by unfold Rb w; positivity
  · simpa only [Function.comp_apply, neg_mul] using support_bound hα

/-- ou:X(ii). For each fixed derivative order, the exponential amplitude
absorbs the derivative loss once l is sufficiently large. -/
theorem derivative_decay (i : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ l : ℝ in atTop, exp (-c*l) / w l ^ i ≤ exp (-(c/2)*l) := by
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop ((i:ℝ)/(c/2)),
    eventually_ge_atTop 0] with l hi hl
  rw [w, ← exp_natCast_mul, ← exp_sub, exp_le_exp]
  have hi' := (div_le_iff₀ (half_pos hc)).mp hi
  have h := mul_le_mul_of_nonneg_right hi' (Real.sqrt_nonneg l)
  rw [mul_right_comm (√l), ← sq, sq_sqrt hl] at h
  linarith

/-- `l n = L_{n+1}` for this zero-based indexing. A fixed order i may have
an arbitrarily long finite prefix with no common derivative constant. -/
theorem summable_weight (i : ℕ) {c : ℝ} (hc : 0 < c) {l : ℕ → ℝ}
    (hl : ∀ n : ℕ, (n : ℝ) ≤ l n) :
    Summable fun n => exp (-c * l n) / w (l n) ^ i := by
  have ht : Tendsto l atTop atTop := tendsto_atTop_mono hl tendsto_natCast_atTop_atTop
  refine (Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos (half_pos hc)) hl
    ).of_norm_bounded_eventually_nat ?_
  filter_upwards [ht.eventually (derivative_decay i hc)] with n h
  rwa [Real.norm_of_nonneg (by have := w_pos (l n); positivity)]

/-- ou:X(ii), with the derivative size `D n` bounding any chosen seminorm
of the n-th profile. Finite exceptional terms require no uniform estimate. -/
theorem summable_amplitude_derivative (i : ℕ) {c C : ℝ} (hc : 0 < c)
    {l a D : ℕ → ℝ} (hl : ∀ n : ℕ, (n : ℝ) ≤ l n)
    (ha : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n ≤ exp (-c * l n))
    (hD : ∀ᶠ n in atTop, 0 ≤ D n ∧ w (l n)^i * D n ≤ C) :
    Summable fun n => a n * D n := by
  refine ((summable_weight i hc hl).mul_right C).of_norm_bounded_eventually_nat ?_
  filter_upwards [ha, hD] with n hn hd
  rw [Real.norm_of_nonneg (mul_nonneg hn.1 hd.1)]
  calc
    _ ≤ exp (-c * l n) * D n := mul_le_mul_of_nonneg_right hn.2 hd.1
    _ = exp (-c * l n) / w (l n)^i * (w (l n)^i * D n) := by
      rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (w_pos _).ne')]
    _ ≤ _ := mul_le_mul_of_nonneg_left hd.2 (by have := w_pos (l n); positivity)


/-- ou:amp. The stretching laws at time t and at T give the same
multiplier in the original and rescaled variables. -/
theorem amplitude_identity {l g R α H : ℝ} (hg : 0 < g) (hR : 0 < R) :
    H * (w l / R) ^ α * (w l / g) ^ (-α) = H * (g / R) ^ α := by
  have hw := w_pos l
  rw [Real.rpow_neg (by positivity), mul_assoc, ← div_eq_mul_inv,
    ← Real.div_rpow (by positivity) (by positivity)]
  congr 2
  field_simp

/-- The image amplitude in ou:map lies in its required closed interval.
The two exponents are exactly C_a = 2 α C_H and c_a = α c_H / 2. -/
theorem image_amplitude {α c C : ℝ} (hα : 0 < α) (hc : 0 < c) (hC : 1 ≤ C) :
    ∀ᶠ l : ℝ in atTop, ∀ H R : ℝ, 1 ≤ H →
      H ≤ exp (log (l ^ (5/4:ℝ)) ^ 2) ^ (3 : ℕ) →
      exp (c*l) ≤ R → R ≤ exp (C*l) →
      exp (-(2*α*C)*l) ≤ H * (w l / R) ^ α ∧
      H * (w l / R) ^ α ≤ exp (-(α*c/2)*l) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1 / 2 by norm_num)).bound
    (show 0 < α/5 by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with l hlog hl
  intro H R hH hH' hR hR'
  have hl' : 0 < l := by linarith
  have hRpos := (exp_pos _).trans_le hR
  have hw := w_pos l
  constructor
  · have hs : √l ≤ C*l := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_self_of_one_le hl (by norm_num)).trans
        (le_mul_of_one_le_left hl'.le hC)
    calc
      _ ≤ (w l / exp (C*l)) ^ α := by
        rw [w, ← exp_sub, ← Real.exp_mul, exp_le_exp]
        nlinarith only [mul_le_mul_of_nonneg_left hs hα.le]
      _ ≤ (w l / R) ^ α := by gcongr
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hH
  · simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hlog
    have hH'' : H ≤ exp (α*√l) := by
      apply hH'.trans
      rw [← Real.exp_natCast_mul, Real.log_rpow hl', exp_le_exp]
      norm_num
      nlinarith [Real.sqrt_nonneg l]
    calc
      _ ≤ exp (α*√l) * (w l / exp (c*l)) ^ α := by gcongr
      _ ≤ _ := by
        rw [w, ← exp_sub, ← Real.exp_mul, ← exp_add, exp_le_exp]
        nlinarith only [show 0 ≤ α*c*l by positivity]

/-- Uniform scale gap for the geometric tail and comparison to its
preceding amplitude. Used both in ou:X(iii) and in the proof of (H4). -/
theorem scale_gap {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, C*l + log 2 ≤ (c/2) * l ^ (5/4:ℝ) := by
  filter_upwards [(tendsto_rpow_atTop (show (0:ℝ) < 1 / 4 by norm_num)
    ).eventually_ge_atTop ((C + log 2)/(c/2)), eventually_ge_atTop 1] with l hl hl'
  have hp : 0 < l := by linarith
  have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ (half_pos hc)).mp hl) hp.le
  rw [show (5/4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hp, Real.rpow_one]
  nlinarith only [h, le_mul_of_one_le_left (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) hl']

/-- ou:X(iii), with `l n = L_{j+n}` and `a n = a_{j+1+n}`.
Only the lower bound on the first scale depends on c. -/
theorem amplitude_tail {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ l a : ℕ → ℝ, l 0 = L →
      (∀ n, l (n+1) = l n ^ (5/4:ℝ)) →
      (∀ n, 0 ≤ a n ∧ a n ≤ exp (-c * l n)) →
      Summable a ∧ ∑' n, a n ≤ 2 * exp (-c * L) := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (scale_gap hc c)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 1] with L hL hone
  intro l a hl hs ha
  have hmono : ∀ n, L ≤ l n := by
    intro n
    induction n with
    | zero => exact hl.ge
    | succ n ih =>
      rw [hs]
      exact ih.trans (Real.self_le_rpow_of_one_le (hone.trans ih) (by norm_num))
  have hbound : ∀ n, exp (-c * l n) ≤ ((1:ℝ)/2)^n * exp (-c * L) := by
    intro n
    induction n with
    | zero => simp [hl]
    | succ n ih =>
      have hgap := hM (l n) (hL.trans (hmono n))
      have hpos : 0 < l n := by linarith [hmono n]
      rw [hs, pow_succ', mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left ih (by norm_num))
      rw [one_div, ← Real.exp_log (show (0:ℝ) < 2 by norm_num), ← Real.exp_neg,
        ← Real.exp_add, exp_le_exp]
      nlinarith only [hgap, show 0 < c * l n ^ (5/4:ℝ) by positivity]
  have hgeom := hasSum_geometric_two.mul_right (exp (-c * L))
  have hle : ∀ n, a n ≤ ((1:ℝ)/2)^n * exp (-c * L) := fun n => (ha n).2.trans (hbound n)
  have has := hgeom.summable.of_nonneg_of_le (fun n => (ha n).1) hle
  exact ⟨has, hgeom.tsum_eq ▸ has.tsum_le_tsum hle hgeom.summable⟩

/-- For j ≥ 2 the tail is exponentially small relative to the actual
amplitude a_j, including the worst possible a_j in the allowed interval. -/
theorem relative_tail {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ a tail : ℝ, exp (-C*l) ≤ a →
      tail ≤ 2 * exp (-c * l ^ (5/4:ℝ)) →
      tail ≤ exp (-(c/2) * l ^ (5/4:ℝ)) * a ∧ tail ≤ a := by
  filter_upwards [scale_gap hc C, eventually_ge_atTop 0] with l hgap hl
  intro a tail ha ht
  have h : tail ≤ exp (-(c/2) * l ^ (5/4:ℝ)) * a := by
    apply ht.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left ha (exp_pos _).le)
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num), ← exp_add, ← exp_add, exp_le_exp, exp_log (by norm_num : (0:ℝ) < 2)]
    linarith
  refine ⟨h, h.trans (mul_le_of_le_one_left ((exp_pos _).le.trans ha) ?_)⟩
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (half_pos hc).le) (by positivity))

/-- Polynomial lower bounds for a₁ suffice for the j = 1 relative estimate.
Take b equal to the first-frequency lower bound raised to α and
D equal to α C_N. -/
theorem first_tail {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ a : ℝ, b / L ^ D ≤ a → 2 * exp (-c*L) ≤ a := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop D hc).bound (half_pos hb)
  filter_upwards [h, eventually_gt_atTop 0] with L hL hp
  intro a ha
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg hp.le D),
    Real.norm_of_nonneg (Real.exp_pos _).le] at hL
  apply le_trans _ ha
  rw [neg_mul, exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (exp_pos _) (Real.rpow_pos_of_pos hp D)]
  linarith

/-- Pointwise bound in (H4) after the change to strip variables. -/
theorem later_source {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ δ tail : ℝ, exp (-2*C*l) ≤ δ →
      tail ≤ 2 * exp (-c * l ^ (5/4:ℝ)) →
      δ ^ (-α) * tail ≤ exp (-(c/2) * l ^ (5/4:ℝ)) := by
  filter_upwards [relative_tail hc (2*C*α)] with l htail
  intro δ tail hδ ht
  have hpos := (exp_pos _).trans_le hδ
  rw [Real.rpow_neg hpos.le, inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hpos α)]
  refine (htail (δ ^ α) tail ?_ ht).1
  rw [show -(2*C*α)*l = (-2*C*l)*α by ring, Real.exp_mul]
  exact Real.rpow_le_rpow (exp_pos _).le hδ hα.le

open Gsqg.Scales

/-- Time-slice widths for all strips. Index zero is the torus strip. -/
def delta (b d₁ : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => d₁
  | n+1 => w (L b n) / g n

/-- Lemma 6.9 (`ou:widths`) on the actual sequence of scales. G ranges
over the frame lengths on one common time interval. The two inequalities
in `hG` are the comparisons from (M1) after using p ≤ 2. -/
theorem widths {α γ d C : ℝ} (hα : 0 < α) (hα' : α < 1)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hd : 0 < d) (hC : 1 ≤ C) (CN : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ N lam : ℝ, 0 < N → N ≤ b ^ CN → d ≤ lam →
      ∀ G : ℕ → ℝ → ℝ,
      (∀ n, G n 0 = 1) →
      (∀ n, G n (b^40) ≤ exp (C * L b n)) →
      (∀ n t, t ∈ Set.Icc (0:ℝ) (b^40) →
        G n 0 ≤ 2 * G n t ∧ G n t ≤ 2 * G n (b^40)) →
      (∀ n t, t ∈ Set.Icc (0:ℝ) (b^40) → G n t / 2 ≤ G (n+1) t) →
      ∀ n t, t ∈ Set.Icc (0:ℝ) (b^40) →
      let δ := delta b (lam / N) (fun j => G j t)
      let ν := H b (n+1) * (G n t / G n (b^40)) ^ α
      exp (-2*C*L b n) ≤ δ (n+1) ∧ δ (n+1) ≤ 2 * w (L b n) ∧
      δ (n+1) ≤ exp (-(9/10)*√(L b n)) * (γ * δ n) ∧
      exp (-(9/10)*√(L b n)) * (γ * δ n) ≤ δ n ∧ 0 < ν ∧ ν ≤ 2 * H b (n+1) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (width_step hγ hγ' hd CN)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 4] with b hb hb'
  intro N lam hN hN' hd' G hzero hR hG hstep n t ht
  have hL := initial_le_L (show 1 ≤ b by linarith) n
  have hg : ∀ j, 1/2 ≤ G j t := by
    intro j
    linarith [(hG j t ht).1, hzero j]
  have hgn : 0 < G n t := by linarith [hg n]
  have hwidth := width_bounds hC (hb'.trans hL) (hg n) (hG n t ht).2 (hR n)
  have hrate := rate_bounds hα.le hα'.le (H_pos b (n+1)) hgn (hG n t ht).2
  have hδ := hM (L b n) (hb.trans hL) (G n t)
    (delta b (lam / N) (fun j => G j t) n) (hg n)
  refine ⟨hwidth.1, hwidth.2, ?_⟩
  suffices hs : w (L b n) / G n t ≤ exp (-(9/10)*√(L b n)) *
      (γ * delta b (lam/N) (fun j => G j t) n) ∧
      exp (-(9/10)*√(L b n)) * (γ * delta b (lam/N) (fun j => G j t) n) ≤
      delta b (lam/N) (fun j => G j t) n from ⟨hs.1, hs.2, hrate⟩
  apply hδ
  cases n with
  | zero => exact Or.inl ⟨N, lam, hN, hN', hd', rfl⟩
  | succ n =>
    exact Or.inr ⟨L b n, G n t, L_pos (by linarith) n, L_succ b n,
      by linarith [hg n], by linarith [hstep n t ht], rfl⟩

/-- Lemma 6.10(iii), including the exceptional first strip. The bound
holds simultaneously for every element of the amplitude box, with
one lower threshold on the initial scale and no dependence on the index. -/
theorem amplitudes {c k : ℝ} (hc : 0 < c) (hk : 0 < k) (C D : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ a : ℕ → ℝ, k / b ^ D ≤ a 0 →
      (∀ j, exp (-C * L b j) ≤ a (j+1) ∧ a (j+1) ≤ exp (-c * L b j)) →
      ∀ j : ℕ, Summable (fun n => a (j+1+n)) ∧
      (∑' n, a (j+1+n)) ≤ 2 * exp (-c * L b j) ∧
      (j ≠ 0 → (∑' n, a (j+1+n)) ≤ exp (-(c/2) * L b j) * a j) ∧
      (∑' n : ℕ, a (j+n)) ≤ 2 * a j := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (amplitude_tail hc)
  obtain ⟨P,hP⟩ := eventually_atTop.1 (relative_tail hc C)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop P, eventually_ge_atTop 1,
    first_tail hk hc D] with b hM' hP' hb hfirst
  intro a ha₀ ha j
  have h := hM (L b j) (hM'.trans (initial_le_L hb j))
    (fun n => L b (j+n)) (fun n => a (j+1+n)) rfl (fun n => L_succ b (j+n)) (by
      intro n
      rw [Nat.add_right_comm j 1 n]
      exact ⟨(exp_pos _).le.trans (ha (j+n)).1, (ha (j+n)).2⟩)
  refine ⟨h.1, h.2, ?_⟩
  have hrel :
      (j ≠ 0 → (∑' n, a (j+1+n)) ≤ exp (-(c/2) * L b j) * a j) ∧
      (∑' n, a (j+1+n)) ≤ a j := by
    cases j with
    | zero => exact ⟨fun hj => (hj rfl).elim, h.2.trans (hfirst _ ha₀)⟩
    | succ j =>
      have hbound := hP (L b j) (hP'.trans (initial_le_L hb j)) _ _ (ha j).1 h.2
      exact ⟨fun _ => hbound.1, hbound.2⟩
  refine ⟨hrel.1, ?_⟩
  have hs : Summable (fun n : ℕ => a (j+n)) := by
    rw [← summable_nat_add_iff 1]
    simpa only [← Nat.add_assoc, Nat.add_right_comm j _ 1] using h.1
  rw [hs.tsum_eq_zero_add]
  simpa only [Nat.add_zero, ← Nat.add_assoc, Nat.add_right_comm j _ 1, two_mul] using
    add_le_add_right hrel.2 (a j)

end Gsqg.Widths
