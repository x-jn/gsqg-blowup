module

public import Gsqg.StripTimes
public import Gsqg.Mixed
public import Gsqg.FirstScale
public import Gsqg.Stretch
public import Gsqg.GraphEnergy
public import Gsqg.GraphSymmetry
public import Gsqg.WaveCoefficients
public import Gsqg.WaveRadius
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# The varying wave and its nonlinear tail (Lemma 5.6)

The strip wave uses the clock of §4. We first verify its quantitative
thresholds uniformly over the interval of admissible final frequencies.
The tail starts at degree two. Index n of its coefficient array denotes
degree n+2, and the second index is an integer Fourier mode. The frozen
estimate at the terminal amplitude supplies a single summable envelope
before any integration over the mixed frequency measure.
-/

noncomputable section
namespace Gsqg.StripWave
open MeasureTheory Set Filter Real FirstScale StripTimes

def mu (L : ℝ) := (L ^ 40)⁻¹
def terminal (L : ℝ) := (L ^ 78)⁻¹
def amplitude (L f s : ℝ) := terminal L * exp (growth f L * s)

theorem amplitude_eq (L f : ℝ) : amplitude L f = Stretch.wave L⁻¹ f := by
  funext s
  simp only [amplitude, terminal, growth, Stretch.wave, inv_pow, div_eq_mul_inv]

theorem amplitude_pos {L : ℝ} (hL : 0 < L) (f s : ℝ) : 0 < amplitude L f s := by
  unfold amplitude terminal
  positivity

theorem amplitude_mono {L f : ℝ} (hL : 0 < L) (hf : 0 < f) :
    Monotone (amplitude L f) := by
  rw [amplitude_eq]
  exact Stretch.wave_mono (inv_pos.mpr hL) hf

@[simp] theorem amplitude_zero (L f : ℝ) : amplitude L f 0 = terminal L := by
  simp [amplitude]

theorem amplitude_le {L f s : ℝ} (hL : 0 < L) (hf : 0 < f) (hs : s ≤ 0) :
    amplitude L f s ≤ terminal L :=
  (amplitude_mono hL hf hs).trans_eq (amplitude_zero L f)

theorem amplitude_at_join {L f : ℝ} (hL : 0 < L) (hf : 0 < f) (c₀ : ℝ) :
    amplitude L f (-duration c₀ f L) = terminal L * exp (-(c₀ * L)) := by
  have hh : 0 < growth f L := div_pos hf (by positivity)
  rw [amplitude, duration, mul_neg, mul_div_cancel₀ _ hh.ne']

theorem amplitude_deriv (L f s : ℝ) :
    HasDerivAt (amplitude L f) (growth f L * amplitude L f s) s := by
  unfold amplitude
  convert (((hasDerivAt_id' s).const_mul (growth f L)).exp.const_mul (terminal L)) using 1
  ring

theorem amplitude_ratio {L : ℝ} (hL : 0 < L) :
    terminal L / mu L = (L ^ 38)⁻¹ ∧ (mu L ^ 2)⁻¹ * terminal L = L ^ 2 := by
  unfold terminal mu
  constructor <;> field_simp

set_option maxRecDepth 4096 in
/-- The admissible radius in `nl:N6c`, uniformly for λ_f in a fixed
compact interval. In particular the domain includes the entire wave. -/
theorem wave_radius {c : ℝ} (hc : 0 < c) (hi : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ f : ℝ, 0 < f → f ≤ hi →
      2 * exp (f/16) * terminal L ≤ c * mu L ∧
      ∀ s ≤ (0 : ℝ), amplitude L f s ≤ c * mu L := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * exp (hi/16) / c)]
    with L hL hb
  intro f hf hf'
  have hL' := zero_lt_one.trans_le hL
  have hmu : 0 < mu L := by unfold mu; positivity
  have hterm : 0 < terminal L := by unfold terminal; positivity
  have he : 2 * exp (f/16) ≤ c * L ^ 38 := by
    rw [← div_le_iff₀' hc]
    refine le_trans ?_ (hb.trans (le_self_pow₀ hL (by norm_num : (38:ℕ) ≠ 0)))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (div_le_div_of_nonneg_right hf' (by norm_num))) (by norm_num)) hc.le
  have hrad : 2 * exp (f/16) * terminal L ≤ c * mu L := by
    apply (div_le_iff₀ hmu).mp
    rw [mul_div_assoc, (amplitude_ratio hL').1, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact he
  refine ⟨hrad, fun s hs => (amplitude_le hL' hf hs).trans (le_trans ?_ hrad)⟩
  exact le_mul_of_one_le_left hterm.le (by linarith [one_le_exp (by positivity : 0 ≤ f / 16)])

theorem duration_absorption {c₀ lo : ℝ} (hc₀ : 0 < c₀) (hlo : 0 < lo)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ l : ℝ in atTop, ∀ f : ℝ, lo ≤ f →
      C * (1 + duration c₀ f (nextScale l)) ^ 2 * q l ^ (-(1/4) : ℝ) ≤
        q l ^ (-(1/5) : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), power_absorbed
    (C * (1 + c₀ / lo) ^ 2) (5/4 * 82) (by norm_num : (0 : ℝ) < 1/20)]
    with l hl h
  intro f hf
  let L := nextScale l
  have hL : 1 ≤ L := Real.one_le_rpow hl (by norm_num)
  have hL' := zero_lt_one.trans_le hL
  have hS := (duration_bounds hL' hc₀ hlo hf le_rfl).2
  have hS' : 0 < duration c₀ f L := by
    have := hlo.trans_le hf
    unfold duration growth
    positivity
  have hcost : C * (1 + duration c₀ f L) ^ 2 ≤ q l ^ (1/20 : ℝ) := by
    have h1 : 1 + duration c₀ f L ≤ (1+c₀/lo) * L ^ 41 := by
      rw [add_mul, one_mul, div_mul_eq_mul_div]
      exact add_le_add (one_le_pow₀ hL) hS
    calc
      _ ≤ C * ((1+c₀/lo) * L ^ 41) ^ 2 := by gcongr
      _ = C * (1+c₀/lo)^2 * l ^ ((5/4 : ℝ)*82) := by
        rw [mul_pow, ← pow_mul, ← mul_assoc, Real.rpow_mul (zero_le_one.trans hl)]
        norm_num [L,nextScale]
      _ ≤ _ := h
  calc
    _ ≤ q l ^ (1/20 : ℝ) * q l ^ (-(1/4) : ℝ) :=
      mul_le_mul_of_nonneg_right hcost (Real.rpow_pos_of_pos (q_pos _) _).le
    _ = _ := by rw [← Real.rpow_add (q_pos _)]; norm_num

set_option maxRecDepth 4096 in
/-- An arbitrarily large fixed power of Q times the joining amplitude is
below any prescribed fixed negative power, uniformly in the strip index. -/
theorem join_small {c₀ : ℝ} (hc₀ : 0 < c₀) (D N : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ f : ℝ, 0 < f →
      q l ^ D * amplitude (nextScale l) f (-duration c₀ f (nextScale l)) ≤
        q l ^ (-N) * terminal (nextScale l) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Gsqg.Scales.Q_subpower (N := D+N) hc₀ (by norm_num : (0 : ℝ) < 5/4)]
    with l hl h
  intro f hf
  have hL : 0 < nextScale l := by unfold nextScale; positivity
  change q l ^ (D + N) ≤ exp (c₀ * nextScale l) at h
  have ht : 0 < terminal (nextScale l) := by unfold terminal; positivity
  rw [amplitude_at_join hL hf, Real.exp_neg, mul_left_comm, ← div_eq_mul_inv,
    mul_comm _ (terminal _)]
  apply mul_le_mul_of_nonneg_left _ ht.le
  rw [div_le_iff₀ (exp_pos _), Real.rpow_neg (q_pos l).le, le_inv_mul_iff₀
    (Real.rpow_pos_of_pos (q_pos l) N)]
  rw [Real.rpow_add (q_pos _), mul_comm] at h
  exact h

section Tail

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {f ρ R L s₀ B : ℝ} {Z : ℕ → ℤ → E}

/-- The horizontal weight for the frozen `(a,m)=(2,2)` estimate.
The norm of E accounts for the two vertical derivatives. -/
def weight (f ρ : ℝ) (k : ℤ) : ℝ :=
  (1 + f * |(k : ℝ)|) ^ 2 * exp (ρ * |(k : ℝ)|)

theorem weight_ge_one (hf : 0 ≤ f) (hρ : 0 ≤ ρ) (k : ℤ) : 1 ≤ weight f ρ k :=
  one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
    (one_le_exp (by positivity))

theorem weight_compare {lo : ℝ} (hlo : 0 < lo) (hl : lo ≤ f) (ρ : ℝ) (k : ℤ) :
    weight 1 ρ k ≤ (1 + lo⁻¹) ^ 2 * weight f ρ k := by
  have hf := hlo.trans_le hl
  have h : 1 + 1 * |(k : ℝ)| ≤ (1 + lo⁻¹) * (1 + f * |(k : ℝ)|) := by
    have h1 : 1 ≤ lo⁻¹ * f := (le_inv_mul_iff₀ hlo).mpr (by simpa)
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (k : ℝ))
    linarith [inv_pos.mpr hlo, mul_nonneg hf.le (abs_nonneg (k : ℝ))]
  unfold weight
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) (exp_pos _).le

/-- `n` starts at zero in this file. The actual wave degree is `n+2`. -/
def cost (f ρ R : ℝ) (Z : ℕ → ℤ → E) (p : ℕ × ℤ) : ℝ :=
  R ^ (p.1 + 2) * (weight f ρ p.2 * ‖Z p.1 p.2‖)

/-- A single evaluation of Proposition 3.18(b) at amplitude R. The two
summability conditions ensure the real sums have their analytic meaning. -/
structure Frozen (f ρ R B : ℝ) (Z : ℕ → ℤ → E) : Prop where
  frequency : ∀ n, Summable (fun k => weight f ρ k * ‖Z n k‖)
  series : Summable (fun n : ℕ => R^(n+2) * ∑' k, weight f ρ k * ‖Z n k‖)
  estimate : (∑' n : ℕ, R^(n+2) * ∑' k, weight f ρ k * ‖Z n k‖) ≤ B

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem Frozen.joint (h : Frozen f ρ R B Z) (hR : 0 ≤ R) :
    Summable (cost f ρ R Z) ∧ (∑' p, cost f ρ R Z p) ≤ B := by
  have hj : Summable (cost f ρ R Z) := by
    apply (summable_prod_of_nonneg (by intro p; unfold cost weight; positivity)).mpr
    exact ⟨fun n => (h.frequency n).mul_left (R^(n+2)), by
      simpa only [cost, tsum_mul_left] using h.series⟩
  refine ⟨hj, ?_⟩
  rw [hj.tsum_prod]
  simpa only [cost, tsum_mul_left] using h.estimate

/-- A fixed majorant for the normalized `n+2` term at a single k. -/
def major (ρ R : ℝ) (Z : ℕ → ℤ → E) (p : ℤ × ℕ) :=
  weight 1 ρ p.1 * (R ^ p.2 * ‖Z p.2 p.1‖)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem Frozen.majorant (h : Frozen f ρ R B Z) {lo : ℝ}
    (hR : 0 < R) (hlo : 0 < lo) (hl : lo ≤ f) :
    Summable (major ρ R Z) ∧
      (∑' k, ∑' n, major ρ R Z (k,n)) ≤ (1+lo⁻¹)^2 * (R^2)⁻¹ * B := by
  obtain ⟨hc,hb⟩ := h.joint hR.le
  let C := (1+lo⁻¹)^2 * (R^2)⁻¹
  have hC : 0 ≤ C := by unfold C; positivity
  let e : ℤ × ℕ ≃ ℕ × ℤ := Equiv.prodComm _ _
  have hc' : Summable (fun p => C * cost f ρ R Z (e p)) :=
    (hc.comp_injective e.injective).mul_left C
  have hle (p : ℤ × ℕ) : major ρ R Z p ≤ C * cost f ρ R Z (e p) := by
    rcases p with ⟨k,n⟩
    change weight 1 ρ k * (R^n * ‖Z n k‖) ≤
      C * (R^(n+2) * (weight f ρ k * ‖Z n k‖))
    apply le_trans (mul_le_mul_of_nonneg_right (weight_compare hlo hl ρ k) (by positivity))
    rw [pow_add]
    unfold C
    exact le_of_eq (by field_simp)
  have hs : Summable (major ρ R Z) := .of_nonneg_of_le
    (fun p => by unfold major weight; positivity) hle hc'
  refine ⟨hs, ?_⟩
  rw [← hs.tsum_prod]
  apply (hs.tsum_le_tsum hle hc').trans
  rw [tsum_mul_left, e.tsum_eq (cost f ρ R Z)]
  exact mul_le_mul_of_nonneg_left hb hC

def tail (r : ℝ) (Z : ℕ → ℤ → E) (k : ℤ) : E := ∑' n : ℕ, r^(n+2) • Z n k

omit [CompleteSpace E] in
/-- Valid for every s before taking the time supremum. -/
theorem single_mode (hR : 0 < R) (hρ : 0 ≤ ρ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ R)
    (hs : Summable (major ρ R Z)) (k : ℤ) :
    Summable (fun n : ℕ => ‖r^(n+2) • Z n k‖) ∧
      weight 1 ρ k * ((r^2)⁻¹ * ‖tail r Z k‖) ≤ ∑' n, major ρ R Z (k,n) := by
  have hw := weight_ge_one (f := 1) zero_le_one hρ k
  have hm (n : ℕ) : ‖r^(n+2) • Z n k‖ ≤ r^2 * (R^n * ‖Z n k‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hr _), pow_add, mul_comm (r^n),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hr' n) (norm_nonneg _)) (sq_nonneg _)
  have ha : Summable (fun n : ℕ => ‖r^(n+2) • Z n k‖) :=
    .of_nonneg_of_le (fun n => norm_nonneg _) (fun n => (hm n).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hw) (sq_nonneg _)))
      ((hs.prod_factor k).mul_left (r^2))
  refine ⟨ha, ?_⟩
  have hw' := zero_le_one.trans hw
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ha) (by positivity)) hw')
  rw [← tsum_mul_left, ← tsum_mul_left]
  apply Summable.tsum_le_tsum _ ((ha.mul_left _).mul_left _) (hs.prod_factor k)
  intro n
  apply mul_le_mul_of_nonneg_left _ hw'
  rw [inv_mul_le_iff₀ (by positivity)]
  exact hm n

/-- Mixed density of the wave. Its continuous part is identically zero. -/
def waveMode (Z : ℕ → ℤ → E) (r k : ℝ) : E :=
  Mixed.assemble 0 (tail r Z) k

omit [CompleteSpace E] in
theorem zero_mode (hz : ∀ n, Z n 0 = 0) (r : ℝ) : waveMode Z r 0 = 0 := by
  simpa only [waveMode, Int.cast_zero, tail, hz, smul_zero, tsum_zero] using
    Mixed.assemble_int (0 : ℝ → E) (tail r Z) 0

/-- The quantity integrated in `st:wave` (ii). The supremum is taken
with the amplitude at that same time. -/
def envelope (ρ : ℝ) (Z : ℕ → ℤ → E) (r : ℝ → ℝ) (s₀ k : ℝ) :=
  (1+|k|)^2 * exp (ρ*|k|) * ⨆ s : Icc s₀ 0, (r s ^ 2)⁻¹ * ‖waveMode Z (r s) k‖

omit [CompleteSpace E] in
theorem envelope_atomic (ρ : ℝ) (Z : ℕ → ℤ → E) (r : ℝ → ℝ) (s₀ : ℝ) :
    envelope ρ Z r s₀ = Mixed.assemble 0 (fun k => envelope ρ Z r s₀ k) := by
  funext k
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨n, rfl⟩ := hk
    simp only [Mixed.integers_apply, Mixed.assemble_int]
  · simp [envelope, waveMode, Mixed.assemble, hk]

omit [CompleteSpace E] in
theorem envelope_at_mode {r : ℝ → ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hs₀ : s₀ ≤ 0) (hr : ∀ s ∈ Icc s₀ 0, 0 < r s ∧ r s ≤ R)
    (hs : Summable (major ρ R Z)) (k : ℤ) :
    0 ≤ envelope ρ Z r s₀ k ∧
      envelope ρ Z r s₀ k ≤ ∑' n, major ρ R Z (k,n) := by
  let : Nonempty (Icc s₀ (0:ℝ)) := ⟨⟨0, hs₀, le_rfl⟩⟩
  have hw : 0 < weight 1 ρ k := zero_lt_one.trans_le (weight_ge_one zero_le_one hρ k)
  let F := fun s : Icc s₀ (0:ℝ) => (r s ^ 2)⁻¹ * ‖tail (r s) Z k‖
  have hF (s : Icc s₀ (0:ℝ)) : F s ≤ (∑' n, major ρ R Z (k,n)) / weight 1 ρ k :=
    (le_div_iff₀' hw).mpr
      (single_mode hR hρ (hr s s.property).1 (hr s s.property).2 hs k).2
  have he : envelope ρ Z r s₀ k = weight 1 ρ k * ⨆ s, F s := by
    simp only [envelope, waveMode, Mixed.assemble_int, weight, one_mul, F]
  rw [he]
  constructor
  · apply mul_nonneg hw.le
    have hb : BddAbove (range F) := ⟨_, forall_mem_range.mpr hF⟩
    exact (show 0 ≤ F ⟨0,hs₀,le_rfl⟩ by unfold F; positivity).trans (le_ciSup hb _)
  · exact (le_div_iff₀' hw).mp (ciSup_le hF)

omit [CompleteSpace E] in
theorem Frozen.mixed_bound (h : Frozen f ρ R B Z) {lo : ℝ} {r : ℝ → ℝ}
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hlo : 0 < lo) (hl : lo ≤ f) (hs₀ : s₀ ≤ 0)
    (hr : ∀ s ∈ Icc s₀ 0, 0 < r s ∧ r s ≤ R) :
    Integrable (envelope ρ Z r s₀) Mixed.mixed ∧
    (∫ k, envelope ρ Z r s₀ k ∂Mixed.mixed) ≤ (1+lo⁻¹)^2 * (R^2)⁻¹ * B := by
  obtain ⟨hs,hb⟩ := h.majorant hR hlo hl
  have hk := envelope_at_mode hR hρ hs₀ hr hs
  have hae : Summable (fun k : ℤ => envelope ρ Z r s₀ k) :=
    .of_nonneg_of_le (fun k => (hk k).1) (fun k => (hk k).2) hs.prod
  have he := envelope_atomic ρ Z r s₀
  have hn := hae.norm
  have hz : Integrable (0 : ℝ → ℝ) volume := integrable_zero _ _ _
  constructor
  · rw [he, Mixed.integrable_assemble_iff]
    exact ⟨hz, hn⟩
  · rw [he, Mixed.integral_assemble hz hn]
    simpa only [Pi.zero_apply, integral_zero, zero_add] using
      (hae.tsum_le_tsum (fun k => (hk k).2) hs.prod).trans hb

/-- Prop. 3.18(b) only needs to be used once with λ_f and ρ₀.
The constant below has no dependence on λ_f within [lo,hi]. -/
def frozenBound (C L f : ℝ) :=
  C * (exp (2*(f/16)) * terminal L ^ 2 +
    exp (3*(f/16)) * (mu L ^ 2)⁻¹ * terminal L ^ 3)

def tailConstant (lo hi C : ℝ) :=
  (1+lo⁻¹)^2 * C * (exp (2*(hi/16)) + exp (3*(hi/16)))

set_option maxRecDepth 4096 in
theorem scale_cost {C lo hi : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L) (hu : f ≤ hi) :
    (1+lo⁻¹)^2 * (terminal L ^ 2)⁻¹ * frozenBound C L f ≤
      tailConstant lo hi C * L^2 := by
  have hL' := zero_lt_one.trans_le hL
  have ht : 0 < terminal L := by unfold terminal; positivity
  calc
    _ = (1+lo⁻¹)^2 * C * (exp (2*(f/16)) + exp (3*(f/16)) * ((mu L ^ 2)⁻¹ * terminal L)) := by
      unfold frozenBound
      field_simp
    _ ≤ _ := by
      rw [(amplitude_ratio hL').2, tailConstant, mul_assoc _ (_ + _) _, add_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · exact (exp_le_exp.mpr (show 2*(f/16) ≤ 2*(hi/16) by linarith)).trans
          (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ hL))
      · exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (sq_nonneg _)

set_option maxRecDepth 4096 in
theorem tail_estimate {C lo hi : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hlo : 0 < lo) (hl : lo ≤ f) (hu : f ≤ hi) (hs₀ : s₀ ≤ 0)
    (h : Frozen f (f/16) (terminal L) (frozenBound C L f) Z) :
    (∀ s ∈ Icc s₀ 0, ∀ k, Summable (fun n : ℕ => amplitude L f s ^ (n+2) • Z n k)) ∧
      Integrable (envelope (f/16) Z (amplitude L f) s₀) Mixed.mixed ∧
      (∫ k, envelope (f/16) Z (amplitude L f) s₀ k ∂Mixed.mixed) ≤
        tailConstant lo hi C * L^2 := by
  have hL' := zero_lt_one.trans_le hL
  have hf := hlo.trans_le hl
  have ht : 0 < terminal L := by unfold terminal; positivity
  have hρ : 0 ≤ f/16 := by positivity
  obtain ⟨ha,hb⟩ := h.mixed_bound (r := amplitude L f) ht hρ hlo hl hs₀
    (fun s hs => ⟨amplitude_pos hL' f s, amplitude_le hL' hf hs.2⟩)
  refine ⟨fun s hs k => ?_, ha, hb.trans (scale_cost hC hL hu)⟩
  exact (single_mode ht hρ (amplitude_pos hL' f s)
    (amplitude_le hL' hf hs.2) (h.majorant ht hlo hl).1 k).1.of_norm

end Tail

section Dynamic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L f s : ℝ} {J : Set ℝ}

/-- At each mode, subtract the differentiated first-degree term from
the nonlinear solution supplied by Proposition 3.18(c). The symbol A
includes λ_f ∂ₓ, and F denotes the full nonlinear source at that mode. -/
theorem tail_deriv (A : E →ₗ[ℝ] E) (F v : E) (z : ℝ → E)
    (hv : A v = growth f L • v)
    (h : HasDerivWithinAt (fun u => amplitude L f u • v + z u)
          (A (amplitude L f s • v + z s) + F) J s) :
    HasDerivWithinAt z (A (z s) + F) J s := by
  have hd := h.sub ((amplitude_deriv L f s).smul_const v).hasDerivWithinAt
  rw [map_add, map_smul, hv, smul_smul, mul_comm (amplitude L f s)] at hd
  have hu : (fun u => amplitude L f u • v + z u) - (fun u => amplitude L f u • v) = z := by
    funext u
    simp
  rw [hu, add_assoc, add_sub_cancel_left] at hd
  exact hd

/-- Equation for g = ℓ + r e₊ on the late interval. The correction
has the difference of frozen and moving operators in this order. -/
theorem graph_error_deriv (A A₀ : E →ₗ[ℝ] E) (v : E) (ℓ : ℝ → E)
    (hv : A₀ v = growth f L • v)
    (h : HasDerivWithinAt ℓ (A (ℓ s)) J s) :
    HasDerivWithinAt (fun t => ℓ t + amplitude L f t • v)
      (A (ℓ s + amplitude L f s • v) + amplitude L f s • (A₀ v - A v)) J s := by
  have h' := h.add ((amplitude_deriv L f s).smul_const v).hasDerivWithinAt
  rw [map_add, map_smul, smul_sub, add_assoc, add_comm (_ • A v), sub_add_cancel, hv, smul_smul, mul_comm]
  exact h'

set_option maxRecDepth 4096 in
/-- A local Lipschitz bound for the kernel applied to one smooth vector
suffices. No operator norm for the generator on all frequencies is needed. -/
theorem source_bound {κ B C Q : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hnear : |κ-f| + B ≤ Q ^ (-(1/2) : ℝ)) (x y : E)
    (hlip : ‖x-y‖ ≤ C * (|κ-f| + B)) :
    ‖amplitude L f s • (x-y)‖ ≤ C * Q ^ (-(1/2) : ℝ) * amplitude L f s := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (amplitude_pos hL f s),
    mul_comm (amplitude L f s)]
  exact mul_le_mul_of_nonneg_right
    (hlip.trans (mul_le_mul_of_nonneg_left hnear hC)) (amplitude_pos hL f s).le

end Dynamic

section Reflection

/-- The pair of opposite first modes is real. -/
def pair (a : ℝ → ℂ) (x y : ℝ) :=
  a y * Complex.exp (Complex.I * x) + (starRingEnd ℂ) (a y) * Complex.exp (-Complex.I * x)

theorem pair_real (a : ℝ → ℂ) (x y : ℝ) : (starRingEnd ℂ) (pair a x y) = pair a x y := by
  simp only [pair, map_add, map_mul, ← Complex.exp_conj, Complex.conj_I, map_neg, neg_neg,
    Complex.conj_ofReal]
  rw [starRingEnd_apply, starRingEnd_apply, star_star]
  exact add_comm _ _

theorem pair_odd_at (a : ℝ → ℂ) (x y : ℝ) (ha : a (-y) = -(starRingEnd ℂ) (a y)) :
    pair a (-x) (-y) = -pair a x y := by
  simp only [pair, ha, map_neg, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg,
    starRingEnd_apply, star_star, neg_add]
  exact add_comm _ _

theorem pair_odd (a : ℝ → ℂ) (ha : ∀ y, a (-y) = -(starRingEnd ℂ) (a y))
    (x y : ℝ) : pair a (-x) (-y) = -pair a x y := pair_odd_at a x y (ha y)

/-- Oddness of the wave tail after summation, in physical coordinates. -/
theorem tail_odd {F : ℕ → ℝ → ℝ → ℝ} (h : ∀ n x y, F n (-x) (-y) = -F n x y)
    (r x y : ℝ) :
    (∑' n : ℕ, r^(n+2) * F n (-x) (-y)) = -(∑' n : ℕ, r^(n+2) * F n x y) := by
  simp only [h, mul_neg, tsum_neg]

end Reflection

section Propagation

/-- The two successive bounds `ev:g0` and `ev:g1` in Lemma 4.7.
U and V stand for the supremum norms of a graph and its derivative.
`energy` is the weighted L² norm. N bounds the already scaled source
in both orders, so it includes the factor κ. -/
structure GraphBounds (α C a b : ℝ) (κ B energy N U V : ℝ → ℝ) : Prop where
  nonneg : ∀ t ∈ Icc a b, 0 ≤ U t ∧ 0 ≤ V t ∧ 0 ≤ energy t
  integrable₀ : IntervalIntegrable (fun u => C * κ u ^ α * energy u + N u) volume a b
  integrable₁ : IntervalIntegrable (fun u => C * κ u * (1+B u) * U u + N u) volume a b
  low : ∀ t ∈ Icc a b, U t ≤ U a + ∫ u in a..t, C * κ u ^ α * energy u + N u
  high : ∀ t ∈ Icc a b, V t ≤ V a + ∫ u in a..t, C * κ u * (1+B u) * U u + N u

variable {α C a b K M S : ℝ} {κ B energy N U V : ℝ → ℝ}

private theorem interval_bound {A : ℝ} {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume a b) (hab : a ≤ b) (hb : b-a ≤ S)
    (hA : 0 ≤ A) (h : ∀ u ∈ Icc a b, F u ≤ A) {t : ℝ} (ht : t ∈ Icc a b) :
    (∫ u in a..t, F u) ≤ S * A := by
  have hi : IntervalIntegrable F volume a t :=
    hF.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
  apply le_trans (intervalIntegral.integral_mono_on ht.1 hi
    (intervalIntegrable_const (c := A)) (fun u hu => h u ⟨hu.1, hu.2.trans ht.2⟩))
  rw [intervalIntegral.integral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((sub_le_sub_right ht.2 a).trans hb) hA

/-- No Gronwall exponential occurs. First control U using the energy,
then integrate only that bound in the equation for V. -/
theorem GraphBounds.two_steps (g : GraphBounds α C a b κ B energy N U V)
    (hab : a ≤ b) (hb : b-a ≤ S) (hK : 1 ≤ K) (hM : 0 ≤ M)
    (h : ∀ t ∈ Icc a b, C * κ t ^ α ≤ K ∧ C * κ t * (1+B t) ≤ K ∧
      energy t ≤ M ∧ N t ≤ K * M) :
    U b + V b ≤ 5 * K^2 * (1+S)^2 * (U a + V a + M) := by
  have hK' : 0 ≤ K := zero_le_one.trans hK
  have hS : 0 ≤ S := (sub_nonneg.mpr hab).trans hb
  have h0 (u) (hu : u ∈ Icc a b) : C * κ u ^ α * energy u + N u ≤ 2 * K * M := by
    obtain ⟨hl,_,he,hn⟩ := h u hu
    calc
      _ ≤ K*M + K*M := add_le_add (mul_le_mul hl he (g.nonneg u hu).2.2 hK') hn
      _ = _ := by ring
  have low (t) (ht : t ∈ Icc a b) : U t ≤ U a + S * (2*K*M) :=
    (g.low t ht).trans (add_le_add le_rfl
      (interval_bound g.integrable₀ hab hb (by positivity) h0 ht))
  obtain ⟨hu,hv,_⟩ := g.nonneg a (left_mem_Icc.mpr hab)
  have h1 (u) (hs : u ∈ Icc a b) :
      C * κ u * (1+B u) * U u + N u ≤ K*(U a + S*(2*K*M)) + K*M :=
    add_le_add (mul_le_mul (h u hs).2.1 (low u hs) (g.nonneg u hs).1 hK') (h u hs).2.2.2
  have high := (g.high b (right_mem_Icc.mpr hab)).trans
    (add_le_add (le_refl (V a)) (interval_bound g.integrable₁ hab hb (by positivity) h1
      (right_mem_Icc.mpr hab)))
  refine (add_le_add (low b (right_mem_Icc.mpr hab)) high).trans ?_
  let D := K^2 * (1+S)^2
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hK) (one_le_pow₀ (le_add_of_nonneg_right hS))
  have hDS : K*S ≤ D := by
    unfold D
    exact mul_le_mul (le_self_pow₀ hK (by decide : 2 ≠ 0))
      (le_trans (le_add_of_nonneg_left zero_le_one)
        (le_self_pow₀ (le_add_of_nonneg_right hS) (by decide : 2 ≠ 0))) hS (sq_nonneg _)
  have hDS' : K^2*S^2 ≤ D := by unfold D; gcongr; linarith
  have hU := mul_le_mul_of_nonneg_right hDS hu
  have hV := mul_le_mul_of_nonneg_right hD hv
  have hU' := mul_le_mul_of_nonneg_right hD hu
  have hM' := mul_le_mul_of_nonneg_right hDS hM
  have hM'' := mul_le_mul_of_nonneg_right hDS' hM
  change _ ≤ 5 * K^2 * (1+S)^2 * (U a + V a + M)
  rw [mul_assoc 5, show K ^ 2 * (1+S)^2 = D from rfl]
  linarith only [hU,hU',hV,hM',hM'',hu,hv]

/-- On the early interval all graph costs are polynomial in Q. This
form keeps the exponent D independent of the data and of the strip. -/
theorem GraphBounds.early (g : GraphBounds α C a b κ B energy N U V)
    {Q A D r : ℝ} (hab : a ≤ b) (hb : b-a ≤ Q^2) (hQ : 40 ≤ Q)
    (hA : 0 ≤ A) (hD : 2+2*A ≤ D) (_hC : 0 ≤ C) (hC' : C ≤ Q)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hr : 0 ≤ r)
    (hi : U a + V a ≤ Q^D * r)
    (h : ∀ t ∈ Icc a b, 0 ≤ κ t ∧ 0 ≤ B t ∧ κ t + B t ≤ Q^A ∧
      energy t ≤ Q^D * r ∧ N t = 0) :
    U b + V b ≤ Q^(6*D) * r := by
  let K := Q ^ D
  have hQ' : 1 ≤ Q := by linarith
  have hq := zero_lt_one.trans_le hQ'
  have hA' := Real.one_le_rpow hQ' hA
  have hK : 40 ≤ K := hQ.trans (Real.self_le_rpow_of_one_le hQ' (by linarith))
  have hK' : 1 ≤ K := by linarith
  have hlen : b-a ≤ K := hb.trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hQ' (by push_cast; linarith))
  have hbound (t) (ht : t ∈ Icc a b) : C*κ t ^ α ≤ K ∧
      C*κ t*(1+B t) ≤ K ∧ energy t ≤ K*r ∧ N t ≤ K*(K*r) := by
    obtain ⟨hk,hb',hm,he,hn⟩ := h t ht
    have hm' : κ t ≤ Q^A := (le_add_of_nonneg_right hb').trans hm
    have hpow := (Real.rpow_le_rpow hk hm' ha).trans
      ((Real.rpow_le_rpow_of_exponent_le hA' ha').trans_eq (Real.rpow_one _))
    have hm'' : 1+B t ≤ Q * Q^A := by
      have : B t ≤ Q^A := (le_add_of_nonneg_left hk).trans hm
      linarith [mul_le_mul_of_nonneg_right hQ (zero_le_one.trans hA')]
    refine ⟨?_, ?_, he, hn.le.trans (by have := zero_le_one.trans hK'; positivity)⟩
    · apply (mul_le_mul hC' hpow (Real.rpow_nonneg hk _) hq.le).trans
      calc
        _ = Q^(1+A) := by rw [Real.rpow_add hq, Real.rpow_one]
        _ ≤ K := Real.rpow_le_rpow_of_exponent_le hQ' (by linarith)
    · apply (mul_le_mul (mul_le_mul hC' hm' hk hq.le) hm'' (by positivity)
        (by positivity)).trans
      calc
        _ = Q^(2+2*A) := by
          rw [show (2:ℝ)+2*A = (1+A)+(1+A) by ring, Real.rpow_add hq,
            Real.rpow_add hq, Real.rpow_one]
        _ ≤ K := Real.rpow_le_rpow_of_exponent_le hQ' hD
  have hk' := zero_le_one.trans hK'
  apply (g.two_steps hab hlen hK' (by positivity) hbound).trans
  calc
    _ ≤ 5 * K^2 * (2*K)^2 * (K*r + K*r) := by
      obtain ⟨hU,hV,_⟩ := g.nonneg a (left_mem_Icc.mpr hab)
      have hh : 1+K ≤ 2*K := by linarith
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) (by positivity))
        (add_le_add hi le_rfl) (by positivity) (by positivity)
    _ = 40 * (K^5 * r) := by ring
    _ ≤ K * (K^5 * r) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = Q^(6*D) * r := by
      rw [← mul_assoc, ← pow_succ', show (6:ℝ)*D = D*((6:ℕ):ℝ) by push_cast; ring,
        Real.rpow_mul hq.le, Real.rpow_natCast]

/-- The two components of the error at the joining time. The additional
eigenfunction term uses only its fixed, scale-independent C¹ bound. -/
theorem join_error {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (v w x y : X) {r K : ℝ} (hr : 0 ≤ r)
    (h : ‖v‖ + ‖w‖ ≤ K*r) (he : ‖x‖ + ‖y‖ ≤ K) :
    ‖v + r • x‖ + ‖w + r • y‖ ≤ 2*K*r := by
  apply (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  linarith [mul_le_mul_of_nonneg_left he hr]

/-- The late coefficients are bounded independently of the early
polynomial loss. The energy gain Q^(-1/4) is from `ev:ell`. -/
theorem GraphBounds.late (g : GraphBounds α C a b κ B energy N U V)
    {Q D r : ℝ} {R : ℝ → ℝ} (hab : a ≤ b) (hb : b-a ≤ S)
    (hQ : 1 ≤ Q) (hK : 1 ≤ K) (hr : 0 ≤ r)
    (hR : ∀ t ∈ Icc a b, 0 ≤ R t ∧ R t ≤ R b)
    (hi : U a + V a ≤ 2 * Q ^ D * r)
    (h : ∀ t ∈ Icc a b, C * κ t ^ α ≤ K ∧ C * κ t * (1+B t) ≤ K ∧
      energy t ≤ 2 * Q ^ (-(1/4) : ℝ) * R t ∧ N t ≤ K * Q ^ (-(1/2) : ℝ) * R t)
    (habs : 10 * K^2 * (1+S)^2 * Q ^ (-(1/4) : ℝ) ≤ Q ^ (-(1/5) : ℝ)) :
    U b + V b ≤ Q ^ (-(1/5) : ℝ) * R b + Q ^ (D + 1/20) * r := by
  have hq := zero_lt_one.trans_le hQ
  have hRb := (hR b (right_mem_Icc.mpr hab)).1
  have hk' := zero_le_one.trans hK
  let M := 2 * Q ^ (-(1/4) : ℝ) * R b
  have hM : 0 ≤ M := by unfold M; positivity
  have hbound (t) (ht : t ∈ Icc a b) : C * κ t ^ α ≤ K ∧ C * κ t * (1+B t) ≤ K ∧
      energy t ≤ M ∧ N t ≤ K * M := by
    obtain ⟨h₀,h₁,he,hn⟩ := h t ht
    obtain ⟨hRt,htb⟩ := hR t ht
    refine ⟨h₀,h₁,he.trans (mul_le_mul_of_nonneg_left htb (by positivity)),hn.trans ?_⟩
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hk'
    apply mul_le_mul _ htb hRt (by positivity)
    apply (Real.rpow_le_rpow_of_exponent_le hQ (by norm_num :
      (-(1/2) : ℝ) ≤ -(1/4))).trans
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hscale : 10 * K^2 * (1+S)^2 ≤ Q ^ (1/20 : ℝ) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hq (-(1/4) : ℝ))
    rw [← Real.rpow_add hq, show (1/20:ℝ) + -(1/4) = -(1/5) by norm_num]
    exact habs
  apply (g.two_steps hab hb hK hM hbound).trans
  calc
    _ ≤ 5 * K^2 * (1+S)^2 * (2 * Q^D * r + M) :=
      mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (by positivity)
    _ = (10 * K^2 * (1+S)^2 * Q ^ (-(1/4) : ℝ)) * R b +
        Q^D * (10 * K^2 * (1+S)^2) * r := by unfold M; ring
    _ ≤ _ := by
      rw [Real.rpow_add hq D]
      exact add_le_add (mul_le_mul_of_nonneg_right habs hRb)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by positivity)) hr)

end Propagation

section Actual
open Gsqg.Weighted (Front both)
open Gsqg.GraphFront Gsqg.VerticalJet Gsqg.GraphEnergy
open Gsqg.GraphBounds (size size_ge size_eq_norm weightedNorm weighted_continuousOn)
variable {F : Front} {α C a b s : ℝ} {hα : 0 < α} {h1 : α < 1}
    {κ B : ℝ → ℝ} {N z : ℝ → Jet (both F) 1} {x : Jet (both F) 1}

theorem sum_norm (u : Jet (both F) 1) :
    ‖coord (both F) 1 0 u‖ + ‖component (both F) 1 1 u‖ = ‖u‖ := by
  rw [← size_eq_norm, size, Finset.sum_range_succ, Finset.sum_range_one,
    component_eq _ _ (Nat.zero_le 1)]
  rfl

/-- Obtain the input to the two-step estimate from the actual graph
equation. Both orders use the same source majorant κ ‖N‖. -/
theorem actual_graph_bounds
    (hf : Solution F 1 hα h1 κ B N a b s x z)
    (hab : a ≤ b) (hk : ∀ t ∈ Icc a b, 0 < κ t) (hc : ContinuousOn κ (Icc a b))
    (hB : ∀ t ∈ Icc a b, 0 ≤ B t) (hBc : ContinuousOn B (Icc a b))
    (hN : IntervalIntegrable N volume a b)
    (hc₀ : FrozenKernel.g α * √2 ≤ C) (hc₁ : GraphFront.cost F 1 hα h1 1 ≤ C) :
    GraphBounds α C a b κ B (fun t => weightedNorm (phi F) (z t))
      (fun t => κ t * ‖N t‖) (fun t => ‖coord (both F) 1 0 (z t)‖)
      (fun t => ‖component (both F) 1 1 (z t)‖) := by
  have hfc := hf.continuousOn
  have hw := weighted_continuousOn (phi_mem F) hfc
  have hκ := hc.rpow_const (p := α) (fun t ht => Or.inl (hk t ht).ne')
  have hkn : IntervalIntegrable (fun t => κ t * ‖N t‖) volume a b :=
    hN.norm.continuousOn_mul (by rwa [uIcc_of_le hab])
  have h0 (D : ℝ) : IntervalIntegrable
      (fun t => D * κ t ^ α * weightedNorm (phi F) (z t)) volume a b :=
    (((continuousOn_const.mul hκ).mul hw).mono
      (by rw [uIcc_of_le hab])).intervalIntegrable
  have h1' (D : ℝ) : IntervalIntegrable
      (fun t => D * κ t * (1+B t) * ‖coord (both F) 1 0 (z t)‖) volume a b :=
    ((((continuousOn_const.mul hc).mul (continuousOn_const.add hBc)).mul
      (((coord (both F) 1 0).continuous.comp_continuousOn hfc).norm)).mono
        (by rw [uIcc_of_le hab])).intervalIntegrable
  have hlo := (h0 C).add hkn
  have hhi := (h1' C).add hkn
  have hn (i : ℕ) := Gsqg.GraphBounds.integrable_source_norm i hN
    (show ContinuousOn κ (uIcc a b) by rwa [uIcc_of_le hab])
  have hw' (t : ℝ) : 0 ≤ weightedNorm (phi F) (z t) := Real.sqrt_nonneg _
  refine ⟨fun t _ => ⟨norm_nonneg _,norm_nonneg _,hw' t⟩, hlo, hhi, ?_, ?_⟩
  · intro t ht
    have hm := hf.zero_order hk hc hB hBc hN (left_mem_Icc.mpr hab) ht ht.1
    have hn' := hn 0
    rw [component_eq _ _ (Nat.zero_le 1)] at hn'
    have hsub := uIcc_subset_uIcc (Icc_subset_uIcc (left_mem_Icc.mpr hab)) (Icc_subset_uIcc ht)
    apply (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp hm).1).trans
    apply add_le_add le_rfl
    apply intervalIntegral.integral_mono_on ht.1
      (((h0 _).add hn').mono_set hsub) (hlo.mono_set hsub)
    intro u hu
    have hk' := (hk u ⟨hu.1,hu.2.trans ht.2⟩).le
    have hle : ‖coord (both F) 1 0 (N u)‖ ≤ ‖N u‖ := by
      rw [← sum_norm (N u)]; exact le_add_of_nonneg_right (norm_nonneg _)
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc₀ (Real.rpow_nonneg hk' _)) (hw' u))
        (mul_le_mul_of_nonneg_left hle hk')
  · intro t ht
    have hm := hf.first_order hk hc hB hBc hN (left_mem_Icc.mpr hab) ht ht.1 le_rfl
    simp only [← mul_assoc] at hm
    have hsub := uIcc_subset_uIcc (Icc_subset_uIcc (left_mem_Icc.mpr hab)) (Icc_subset_uIcc ht)
    apply (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp hm).1).trans
    apply add_le_add le_rfl
    apply intervalIntegral.integral_mono_on ht.1
      (((h1' _).add (hn 1)).mono_set hsub) (hhi.mono_set hsub)
    intro u hu
    have hk' := (hk u ⟨hu.1,hu.2.trans ht.2⟩).le
    have hb := hB u ⟨hu.1,hu.2.trans ht.2⟩
    have hle : ‖component (both F) 1 1 (N u)‖ ≤ ‖N u‖ := by
      rw [← sum_norm (N u)]; exact le_add_of_nonneg_left (norm_nonneg _)
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc₁ hk') (by positivity)) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hle hk')

open Gsqg.GraphExistence
open scoped NNReal

private theorem smooth_smul {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
    {f : X → ℂ} {g : X → Y} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun t => f t • g t) := hf.smul hg

/-- Uniform frequency dependence on a compact interval away from zero.
The C¹ operator is controlled using the restriction of the kernel to
the difference window. Derivatives in y act on the profile times the
graph, as in `ev:graph`, not on the singularity of the kernel. -/
theorem graph_lipschitz (F : Front) (hα : 0 < α) (h1 : α < 1) {lo hi : ℝ}
    (hlo : 0 < lo) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f ∈ Icc lo hi, ∀ k ∈ Icc lo hi, ∀ d ∈ Icc (0:ℝ) 1,
      ∀ v : Jet (both F) 1, ‖graphOperator F hα h1 1 f 0 v - graphOperator F hα h1 1 k d v‖
        ≤ K * (|k-f| + d) * ‖v‖ := by
  let W := fun k => (kernel hα h1 k).restrict Window
  have hc : ContDiffOn ℝ 1 (fun k : ℝ => FrozenKernel.g α * k ^ (α-1)) (Icc lo hi) :=
    contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun _ hk => (hlo.trans_le hk.1).ne')
  obtain ⟨A,hA⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hw : LipschitzOnWith A W (Icc lo hi) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_
    rw [dist_eq_norm]
    apply (kernel_norm hα h1 (hlo.trans_le hx.1) (hlo.trans_le hy.1)).trans
    simpa only [Real.dist_eq] using hA.dist_le_mul x hx y hy
  let U := (Icc lo hi ×ˢ Icc (0:ℝ) 1) ×ˢ (W '' Icc lo hi)
  have hu : IsCompact U :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.image_of_continuousOn hw.continuousOn)
  let P := convolveJetCLM (both_local F) (prodCLM (both F) 1 (profile F 1))
    (flat_prod (profile_flat F 1))
  let T := fun p : (ℝ × ℝ) × C(Window,ℂ) =>
    (Complex.I * (p.1.1 : ℂ)) • (P p.2 - prodCLM (both F) 1 (field F 1 hα h1 p.1.2))
  have ht : ContDiff ℝ 1 T := by
    have hP : ContDiff ℝ 1 P := by
      apply ContDiff.restrict_scalars ℝ (𝕜' := ℂ)
      exact ContinuousLinearMap.contDiff (𝕜 := ℂ) (E := C(Window,ℂ))
        (F := Jet (both F) 1 →L[ℂ] Jet (both F) 1) P
    have hV : ContDiff ℝ 1 (prodCLM (both F) 1) := by
      apply ContDiff.restrict_scalars ℝ (𝕜' := ℂ)
      exact ContinuousLinearMap.contDiff (𝕜 := ℂ) (E := Jet (both F) 1)
        (F := Jet (both F) 1 →L[ℂ] Jet (both F) 1) (prodCLM (both F) 1)
    have hfield : ContDiff ℝ 1 (field F 1 hα h1) :=
      contDiff_const.add (Complex.ofRealCLM.contDiff.smul contDiff_const)
    have hs : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × C(Window,ℂ) => Complex.I * (p.1.1 : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst))
    have ht' : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × C(Window,ℂ) =>
        P p.2 - prodCLM (both F) 1 (field F 1 hα h1 p.1.2)) :=
      (hP.comp contDiff_snd).sub (hV.comp (hfield.comp (contDiff_snd.comp contDiff_fst)))
    exact smooth_smul hs ht'
  obtain ⟨M,hM⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hu
    (ht.locallyLipschitz.locallyLipschitzOn)
  refine ⟨(M:ℝ) * (1 + (A:ℝ)), by positivity, ?_⟩
  intro f hf k hk d hd v
  let p := ((f,(0:ℝ)),W f)
  let r := ((k,d),W k)
  have hp : p ∈ U := ⟨⟨hf,by simp [p]⟩, mem_image_of_mem _ hf⟩
  have hr : r ∈ U := ⟨⟨hk,hd⟩,mem_image_of_mem _ hk⟩
  have hpq : dist p r ≤ (1+(A:ℝ)) * (|k-f| + d) := by
    change dist ((f, (0:ℝ)), W f) ((k,d), W k) ≤ _
    rw [Prod.dist_eq, Prod.dist_eq]
    have hdist := hw.dist_le_mul f hf k hk
    rw [Real.dist_eq, abs_sub_comm] at hdist
    rw [Real.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hd.1, abs_sub_comm]
    have h1' := mul_nonneg A.coe_nonneg (abs_nonneg (k-f))
    have h2' := mul_nonneg A.coe_nonneg hd.1
    exact max_le (max_le (by linarith [hd.1]) (by linarith [abs_nonneg (k-f)]))
      (by linarith [hd.1,abs_nonneg (k-f)])
  change ‖(T p - T r) v‖ ≤ _
  apply ((T p - T r).le_opNorm v).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mul_assoc]
  have hdist := (hM.dist_le_mul p hp r hr).trans (mul_le_mul_of_nonneg_left hpq M.coe_nonneg)
  rw [dist_eq_norm] at hdist
  exact hdist

variable {L f Q : ℝ} {v : Jet (both F) 1}

set_option maxRecDepth 4096 in
/-- Transfer the moving homogeneous solution to the inhomogeneous
equation of its difference from the frozen eigenmode. -/
theorem error_solution
    (hz : Solution F 1 hα h1 κ B (fun _ => 0) a b s x z)
    (hab : a ≤ b) (hk : ∀ t ∈ Icc a b, 0 < κ t) (hc : ContinuousOn κ (Icc a b))
    (hBc : ContinuousOn B (Icc a b))
    (hv : graphOperator F hα h1 1 f 0 v = growth f L • v) :
    ∃ N : ℝ → Jet (both F) 1, IntervalIntegrable N volume a b ∧
      Solution F 1 hα h1 κ B N a b a (z a + amplitude L f a • v)
        (fun u => z u + amplitude L f u • v) ∧
      ∀ t ∈ Icc a b, (Complex.I * (κ t : ℂ)) • N t = amplitude L f t •
        (graphOperator F hα h1 1 f 0 v - graphOperator F hα h1 1 (κ t) (B t) v) := by
  let A := fun t => graphOperator F hα h1 1 (κ t) (B t)
  let A₀ := graphOperator F hα h1 1 f 0
  let δ := fun t => amplitude L f t • (A₀ v - A t v)
  let R := fun t => (Complex.I * (κ t : ℂ))
  let N := fun t => (R t)⁻¹ • δ t
  have hA : ContinuousOn A (Icc a b) :=
    generator_continuousOn (both_local F)
      (prodCLM (both F) 1 (profile F 1)) (flat_prod (profile_flat F 1)) hc
      (kernel_continuousOn hα h1 hk hc)
      ((prodCLM (both F) 1).continuous.comp_continuousOn
        ((field_continuous F 1 hα h1).comp_continuousOn hBc))
  have hR (t) (ht : t ∈ Icc a b) : R t ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hk _ ht).ne')
  have hcd : ContDiff ℝ 1 (amplitude L f) :=
    contDiff_const.mul (contDiff_const.mul contDiff_id).exp
  have hN : ContinuousOn N (Icc a b) :=
    ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hc)).inv₀ hR).smul
      (hcd.continuous.continuousOn.smul
        (continuousOn_const.sub (hA.clm_apply continuousOn_const)))
  have he (t) (ht : t ∈ Icc a b) : R t • N t = δ t := smul_inv_smul₀ (hR _ ht) _
  refine ⟨N,hN.intervalIntegrable_of_Icc hab,?_,he⟩
  change GraphExistence.Solves A (fun t => R t • N t) a b a _ _
  change GraphExistence.Solves A (fun t => R t • (0 : Jet (both F) 1)) a b s x z at hz
  have hcd' : ContDiff ℝ 1 (fun u => amplitude L f u • v) := hcd.smul contDiff_const
  refine ⟨hz.1.add hcd'.contDiffOn.absolutelyContinuousOnInterval,rfl,?_⟩
  filter_upwards [hz.2.2] with t ht ht'
  have hzt := ht ht'
  rw [smul_zero, add_zero] at hzt
  rw [he t ht']
  have hv' : A₀ v = growth f L • v := hv
  have hdiff := hzt.add ((amplitude_deriv L f t).smul_const v)
  unfold δ
  rw [map_add, map_smul, smul_sub, add_assoc, add_comm (_ • A t v), sub_add_cancel,
    hv', smul_smul, mul_comm]
  exact hdiff

/-- The energy bound on I from Proposition 4.6 and the C¹ norm at
the initial time control the entire C¹ jet with a polynomial loss. -/
theorem actual_early {A D d r : ℝ}
    (hz : Solution F 1 hα h1 κ B (fun _ => 0) a b s x z)
    (hab : a ≤ b) (hk : ∀ t ∈ Icc a b, 0 < κ t) (hc : ContinuousOn κ (Icc a b))
    (hB : ∀ t ∈ Icc a b, 0 ≤ B t) (hBc : ContinuousOn B (Icc a b))
    (hb : b-a ≤ Q^2) (hQ : 40 ≤ Q) (hA : 0 ≤ A) (hD : 2+2*A ≤ D) (hd : d+1 ≤ D)
    (hC : 0 ≤ C) (hC' : C ≤ Q)
    (hc₀ : FrozenKernel.g α * √2 ≤ C) (hc₁ : GraphFront.cost F 1 hα h1 1 ≤ C)
    (hr : 0 ≤ r) (hi : ‖z a‖ ≤ Q^D * r)
    (h : ∀ t ∈ Icc a b, κ t + B t ≤ Q^A ∧ ‖iota F 1 (z t)‖ ≤ Q^d * r) :
    ‖z b‖ ≤ Q^(6*D) * r := by
  have g := actual_graph_bounds hz hab hk hc hB hBc intervalIntegrable_const hc₀ hc₁
  have hq : 1 ≤ Q := by linarith
  have hq' := zero_lt_one.trans_le hq
  rw [← sum_norm] at hi ⊢
  apply g.early hab hb hQ hA hD hC hC' hα.le h1.le hr hi
  intro t ht
  refine ⟨(hk t ht).le,hB t ht,(h t ht).1,?_,by simp⟩
  rw [iota_norm]
  have hq2 : √2 ≤ Q := (by norm_num [Real.sqrt_le_iff] : √(2:ℝ) ≤ 2).trans (by linarith)
  calc
    _ ≤ Q * (Q^d * r) := mul_le_mul hq2 (h t ht).2 (norm_nonneg _) hq'.le
    _ = Q^(d+1) * r := by rw [Real.rpow_add hq', Real.rpow_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq hd) hr

/-- Freeze the constants on J before choosing the strip scale. In
particular neither the growing duration nor Q enters K. -/
theorem late_constant (F : Front) (hα : 0 < α) (h1 : α < 1) {lo hi V : ℝ}
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (hC : 0 ≤ C) (hV : 0 ≤ V) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ f ∈ Icc lo hi,
      ∀ k : ℝ, f ≤ k → ∀ d : ℝ, 0 ≤ d → |k-f|+d ≤ Q^(-(1/2):ℝ) →
      ∀ v : Jet (both F) 1, ‖v‖ ≤ V →
        C * k ^ α ≤ K ∧ C * k * (1+d) ≤ K ∧
        ‖graphOperator F hα h1 1 f 0 v - graphOperator F hα h1 1 k d v‖ ≤
          K * Q ^ (-(1/2) : ℝ) := by
  obtain ⟨M,hM,h⟩ := graph_lipschitz F hα h1 (hi := hi+1) hlo
  let K := 1 + 2 * C * (hi+1) + M * V
  have hp := mul_nonneg hM hV
  have hcost := mul_nonneg hC (by positivity : 0 ≤ hi+1)
  refine ⟨K, by unfold K; linarith, ?_⟩
  intro Q hQ f hf k hk d hd hn v hv
  have hq := zero_lt_one.trans_le hQ
  have hq' : Q^(-(1/2):ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hQ (by norm_num)
  have hd' : d ≤ 1 := by linarith [abs_nonneg (k-f)]
  have hk' : k ≤ hi+1 := by linarith [le_abs_self (k-f),hf.2]
  have hk0 := (hlo.trans_le (hf.1.trans hk)).le
  have hcost' : C * (hi+1) * 2 ≤ K := by unfold K; linarith
  refine ⟨?_, ?_, ?_⟩
  · have hkα := (Real.rpow_le_rpow hk0 hk' hα.le).trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ hi+1) h1.le).trans_eq
        (Real.rpow_one _))
    exact (mul_le_mul_of_nonneg_left hkα hC).trans (by linarith)
  · apply le_trans _ hcost'
    gcongr
    linarith
  · apply (h f ⟨hf.1,by linarith [hf.2]⟩ k ⟨hf.1.trans hk,hk'⟩ d ⟨hd,hd'⟩ v).trans
    calc
      _ ≤ M * Q^(-(1/2):ℝ) * V :=
        mul_le_mul (mul_le_mul_of_nonneg_left hn hM) hv (norm_nonneg _) (by positivity)
      _ = M * V * Q^(-(1/2):ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold K; linarith) (by positivity)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
/-- The error on J with the joining value specified only for ℓ.
Use `late_constant` to choose K and `duration_absorption` for the
polynomial loss in the length S of J. -/
theorem actual_late {K D S : ℝ}
    (hz : Solution F 1 hα h1 κ B (fun _ => 0) a b s x z)
    (hab : a ≤ b) (hk : ∀ t ∈ Icc a b, 0 < κ t) (hc : ContinuousOn κ (Icc a b))
    (hB : ∀ t ∈ Icc a b, 0 ≤ B t) (hBc : ContinuousOn B (Icc a b))
    (hb : b-a ≤ S) (hQ : 1 ≤ Q) (hK : 1 ≤ K) (hL : 0 < L) (hf : 0 < f)
    (hc₀ : FrozenKernel.g α * √2 ≤ C) (hc₁ : GraphFront.cost F 1 hα h1 1 ≤ C)
    (hv : graphOperator F hα h1 1 f 0 v = growth f L • v)
    (hv' : ‖v‖ ≤ Q^D) (hi : ‖z a‖ ≤ Q^D * amplitude L f a)
    (h : ∀ t ∈ Icc a b, C * κ t ^ α ≤ K ∧ C * κ t * (1+B t) ≤ K ∧
      ‖graphOperator F hα h1 1 f 0 v - graphOperator F hα h1 1 (κ t) (B t) v‖ ≤
        K * Q ^ (-(1/2) : ℝ))
    (he : ∀ t ∈ Icc a b, ‖iota F 1 (z t + amplitude L f t • v)‖ ≤
      Q ^ (-(1/4) : ℝ) * amplitude L f t)
    (habs : 10 * K^2 * (1+S)^2 * Q ^ (-(1/4) : ℝ) ≤ Q ^ (-(1/5) : ℝ)) :
    ‖z b + amplitude L f b • v‖ ≤ Q ^ (-(1/5) : ℝ) * amplitude L f b +
      Q ^ (D + 1/20) * amplitude L f a := by
  obtain ⟨N,hN,hg,hsrc⟩ := error_solution hz hab hk hc hBc hv
  have g := actual_graph_bounds hg hab hk hc hB hBc hN hc₀ hc₁
  have hr := amplitude_pos hL f
  have hj : ‖z a + amplitude L f a • v‖ ≤ 2 * Q^D * amplitude L f a := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hr a)]
    linarith [mul_le_mul_of_nonneg_left hv' (hr a).le]
  rw [← sum_norm] at hj ⊢
  apply g.late hab hb hQ hK (hr a).le
    (fun t ht => ⟨(hr t).le,amplitude_mono hL hf ht.2⟩) hj _ habs
  intro t ht
  obtain ⟨h₀,h₁,hδ⟩ := h t ht
  refine ⟨h₀,h₁,?_,?_⟩
  · rw [iota_norm,mul_assoc]
    exact mul_le_mul (by norm_num [Real.sqrt_le_iff]) (he _ ht) (norm_nonneg _) (by norm_num)
  · have hn : κ t * ‖N t‖ = ‖(Complex.I * (κ t : ℂ)) • N t‖ := by
      rw [norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (hk t ht)]
    rw [hn, hsrc t ht, norm_smul, Real.norm_eq_abs, abs_of_pos (hr t), mul_comm]
    exact mul_le_mul_of_nonneg_right hδ (hr t).le

/-- Restrict to [a',b'] with the actual trace at a' as new initial
value, in particular at the early/late interface. -/
theorem subinterval {a' b' : ℝ} (hz : Solution F 1 hα h1 κ B N a b s x z)
    (ha : a ≤ a') (hb : b' ≤ b) (hle : a' ≤ b') :
    Solution F 1 hα h1 κ B N a' b' a' (z a') z := by
  refine ⟨hz.1.mono ?_,rfl,?_⟩
  · rw [uIcc_of_le hle,uIcc_of_le (ha.trans (hle.trans hb))]
    exact Icc_subset_Icc ha hb
  · filter_upwards [hz.2.2] with t ht ht'
    exact ht (Icc_subset_Icc ha hb ht')

open Gsqg.Weighted (Pair)

/-- Exact inputs from (Λ1), (Λ2), Proposition 4.6 and the initial
trace estimate in Lemma 4.7(ii). The solution `X` lives in the
energy space. Only the initial graph and the eigenfunction are given
as jets. The sign convention is X₁ = -ι(v). -/
structure Evolution (F : Front) {α : ℝ} (hα : 0 < α) (h1 : α < 1)
    (A d d₀ V lo hi Q L S s₀ f : ℝ) (κ B : ℝ → ℝ)
    (x v : Jet (both F) 1) (X : ℝ → Pair F) : Prop where
  start : s₀ ≤ -S
  len : -s₀ ≤ Q^2
  freq : f ∈ Icc lo hi
  lower : ∀ t ∈ Icc s₀ 0, f ≤ κ t
  nonneg : ∀ t ∈ Icc s₀ 0, 0 ≤ B t
  cont : ContinuousOn κ (Icc s₀ 0)
  contB : ContinuousOn B (Icc s₀ 0)
  poly : ∀ t ∈ Icc s₀ (-S), κ t + B t ≤ Q^A
  near : ∀ t ∈ Icc (-S) 0, |κ t-f| + B t ≤ Q ^ (-(1/2) : ℝ)
  eigen : GraphEnergy.generator F hα h1 f 0 (iota F 1 v) =
    growth f L • iota F 1 v
  smooth : ‖v‖ ≤ V
  trace : ‖x‖ ≤ Q^d₀ * ‖X s₀‖
  solution : GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
    (fun _ => 0) s₀ 0 s₀ (iota F 1 x) X
  early : ∀ t ∈ Icc s₀ (-S), ‖X t‖ ≤ Q^d * amplitude L f (-S)
  late : ∀ t ∈ Icc (-S) 0, ‖X t - amplitude L f t • (-iota F 1 v)‖ ≤
    Q ^ (-(1/4) : ℝ) * amplitude L f t

/-- Passage from the energy eigenvector relation to the C¹ graph
identity, by injectivity of the weighted embedding. -/
theorem eigen_jet (hf : 0 < f)
    (h : GraphEnergy.generator F hα h1 f 0 (iota F 1 v) =
      growth f L • iota F 1 v) :
    graphOperator F hα h1 1 f 0 v = growth f L • v := by
  let r : WeightedBlock.Regime := ⟨α,f,0,hα,h1,hf,le_rfl⟩
  apply iota_injective F 1
  rw [generator_apply F hα h1 hf le_rfl] at h
  exact (iota_generator F 1 r v).trans
    (h.trans (((iota F 1).restrictScalars ℝ).map_smul _ _).symm)

/-- Continuous coefficients turn the almost-everywhere evolution
into the graph equation at every time, with one-sided derivatives at
the endpoints. -/
theorem homogeneous_derivative
    (hz : Solution F 1 hα h1 κ B (fun _ => 0) a b s x z)
    (hs : s ∈ Icc a b) (hk : ∀ t ∈ Icc a b, 0 < κ t) (hc : ContinuousOn κ (Icc a b))
    (hBc : ContinuousOn B (Icc a b)) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt z (graphOperator F hα h1 1 (κ t) (B t) (z t)) (Icc a b) t := by
  let A := fun u => graphOperator F hα h1 1 (κ u) (B u)
  have hA : ContinuousOn A (Icc a b) :=
    GraphExistence.generator_continuousOn (both_local F)
      (prodCLM (both F) 1 (profile F 1)) (flat_prod (profile_flat F 1)) hc
      (kernel_continuousOn hα h1 hk hc)
      ((prodCLM (both F) 1).continuous.comp_continuousOn
        ((field_continuous F 1 hα h1).comp_continuousOn hBc))
  have hzero : GraphExistence.Solves A (fun _ => 0) a b s x z := by
    change GraphExistence.Solves A (fun u => (Complex.I * (κ u : ℂ)) •
      (0 : Jet (both F) 1)) a b s x z at hz
    simpa only [smul_zero] using hz
  have hm := (solves_iff_mild hA (intervalIntegrable_const (c := 0)) hs).mp hzero
  have h := hA.clm_apply hm.1
  have hi := (h.mono (uIcc_subset_Icc hs ht)).intervalIntegrable (μ := volume)
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  let : SecondCountableTopologyEither ℝ (Jet (both F) 1) := ⟨Or.inl inferInstance⟩
  have hd : HasDerivWithinAt (fun v => x + ∫ u in s..v, A u (z u))
      (A t (z t)) (Icc a b) t :=
    (intervalIntegral.integral_hasDerivWithinAt_right hi
      (h.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (h t ht)).const_add _
  exact hd.congr_of_mem (fun u hu => by simpa using hm.2 u hu) ht

/-- Output of Lemma 5.6(i), including the energy identification
at *every* time and the graph equation in the vertical jet space. -/
def Varying (F : Front) {α : ℝ} (hα : 0 < α) (h1 : α < 1)
    (C₅ Q L S s₀ f : ℝ) (κ B : ℝ → ℝ)
    (x v : Jet (both F) 1) (X : ℝ → Pair F) : Prop :=
  ∃ z, Solution F 1 hα h1 κ B (fun _ => 0) s₀ 0 s₀ x z ∧
    ContinuousOn z (Icc s₀ 0) ∧
    (∀ t ∈ Icc s₀ 0, HasDerivWithinAt z
      (graphOperator F hα h1 1 (κ t) (B t) (z t)) (Icc s₀ 0) t) ∧
    (∀ t ∈ Icc s₀ 0, iota F 1 (z t) = X t) ∧
    (∀ t ∈ Icc s₀ (-S), ‖z t‖ ≤ Q^C₅ * amplitude L f (-S)) ∧
    (∀ t ∈ Icc (-S) 0, ‖z t + amplitude L f t • v‖ ≤
      Q ^ (-(1/5) : ℝ) * amplitude L f t + Q^C₅ * amplitude L f (-S))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Combine the early and late estimates without losing uniformity in
the final frequency. The fixed coefficient costs are chosen before Q. -/
theorem Evolution.varying {A d d₀ D V lo hi S s₀ K : ℝ} {X : ℝ → Pair F}
    (H : Evolution F hα h1 A d d₀ V lo hi Q L S s₀ f κ B x v X)
    (hlo : 0 < lo) (hL : 0 < L) (hS : 0 ≤ S) (hQ : 40 ≤ Q)
    (hA : 0 ≤ A) (hD : 2+2*A ≤ D) (hd : d+1 ≤ D) (hd₀ : d₀+d ≤ D)
    (hC : 0 ≤ C) (hC' : C ≤ Q) (hV : V ≤ Q)
    (hc₀ : FrozenKernel.g α * √2 ≤ C) (hc₁ : GraphFront.cost F 1 hα h1 1 ≤ C)
    (hK : 1 ≤ K)
    (h : ∀ k : ℝ, f ≤ k → ∀ b : ℝ, 0 ≤ b → |k-f|+b ≤ Q^(-(1/2):ℝ) →
      C*k^α ≤ K ∧ C*k*(1+b) ≤ K ∧
      ‖graphOperator F hα h1 1 f 0 v - graphOperator F hα h1 1 k b v‖ ≤
        K * Q ^ (-(1/2) : ℝ))
    (habs : 10 * K^2 * (1+S)^2 * Q ^ (-(1/4) : ℝ) ≤ Q ^ (-(1/5) : ℝ)) :
    Varying F hα h1 (6*D + 1/20) Q L S s₀ f κ B x v X := by
  have hq : 1 ≤ Q := by linarith
  have hq' := zero_lt_one.trans_le hq
  have hf := hlo.trans_le H.freq.1
  have hk (t) (ht : t ∈ Icc s₀ 0) := hf.trans_le (H.lower t ht)
  have hS' := neg_nonpos.mpr hS
  have hs : s₀ ∈ Icc s₀ 0 := left_mem_Icc.mpr (H.start.trans hS')
  have hX : GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      (source F 1 κ (fun _ => 0)) s₀ 0 s₀ (iota F 1 x) X := by
    have zero_src : GraphEnergy.source F 1 κ (fun _ => 0) = fun _ => 0 := by
      funext t
      simp [GraphEnergy.source]
    rw [zero_src]
    exact H.solution
  obtain ⟨z,hz,hzc,hzX⟩ := graph_of_energy hk H.cont H.nonneg H.contB
    intervalIntegrable_const hs hX
  have hr := (amplitude_pos hL f (-S)).le
  have hi : ‖z s₀‖ ≤ Q^D * amplitude L f (-S) := by
    rw [hz.2.1]
    apply H.trace.trans
    calc
      _ ≤ Q^d₀ * (Q^d * amplitude L f (-S)) :=
        mul_le_mul_of_nonneg_left (H.early _ (left_mem_Icc.mpr H.start)) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, ← Real.rpow_add hq']
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq hd₀) hr
  have early (t) (ht : t ∈ Icc s₀ (-S)) : ‖z t‖ ≤ Q^(6*D) * amplitude L f (-S) := by
    have hsub : Icc s₀ t ⊆ Icc s₀ 0 := Icc_subset_Icc le_rfl (ht.2.trans hS')
    apply actual_early (subinterval hz le_rfl (ht.2.trans hS') ht.1) ht.1
      (fun u hu => hk u (hsub hu)) (H.cont.mono hsub)
      (fun u hu => H.nonneg u (hsub hu)) (H.contB.mono hsub)
      (by linarith [H.len,ht.2]) hQ hA hD hd hC hC' hc₀ hc₁ hr hi
    intro u hu
    have hu' : u ∈ Icc s₀ (-S) := ⟨hu.1,hu.2.trans ht.2⟩
    rw [(hzX u (hsub hu)).1]
    exact ⟨H.poly u hu',H.early u hu'⟩
  refine ⟨z,hz,hzc,homogeneous_derivative hz hs hk H.cont H.contB,
    fun t ht => (hzX t ht).1,?_,?_⟩
  · intro t ht
    exact (early t ht).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hq (by linarith)) hr)
  intro t ht
  have hsub : Icc (-S) t ⊆ Icc s₀ 0 := Icc_subset_Icc H.start ht.2
  apply actual_late (subinterval hz H.start ht.2 ht.1) ht.1
    (fun u hu => hk u (hsub hu)) (H.cont.mono hsub)
    (fun u hu => H.nonneg u (hsub hu)) (H.contB.mono hsub)
    (by linarith [ht.2] : t - -S ≤ S) hq hK hL hf hc₀ hc₁ (eigen_jet hf H.eigen)
    (H.smooth.trans (hV.trans (Real.self_le_rpow_of_one_le hq (by linarith))))
    (early _ (right_mem_Icc.mpr H.start)) _ _ habs
  · intro u hu
    exact h _ (H.lower u (hsub hu)) _ (H.nonneg u (hsub hu))
      (H.near u ⟨hu.1,hu.2.trans ht.2⟩)
  · intro u hu
    have he := H.late u ⟨hu.1,hu.2.trans ht.2⟩
    have hm : iota F 1 (amplitude L f u • v) = amplitude L f u • iota F 1 v :=
      ((iota F 1).restrictScalars ℝ).map_smul _ _
    rw [map_add,(hzX u (hsub hu)).1,hm]
    rwa [smul_neg,sub_neg_eq_add] at he

set_option maxRecDepth 4096 in
/-- Uniform estimate in Lemma 5.6(i), conditional only on the indicated
results about the energy solution, its trace, and the scale parameters.
Q and S are the actual functions of the old strip scale and λ_f. -/
theorem varying_estimate (F : Front) (hα : 0 < α) (h1 : α < 1)
    {A V lo hi c₀ : ℝ} (d d₀ : ℝ)
    (hA : 0 ≤ A) (hV : 0 ≤ V) (hlo : 0 < lo) (hhi : 0 ≤ hi) (hc₀ : 0 < c₀) :
    ∃ C₅ : ℝ, ∀ᶠ l : ℝ in atTop, ∀ (s₀ f : ℝ) (κ B : ℝ → ℝ)
      (x v : Jet (both F) 1) (X : ℝ → Pair F),
      Evolution F hα h1 A d d₀ V lo hi (q l) (nextScale l)
        (duration c₀ f (nextScale l)) s₀ f κ B x v X →
      Varying F hα h1 C₅ (q l) (nextScale l)
        (duration c₀ f (nextScale l)) s₀ f κ B x v X := by
  let C := max 0 (max (FrozenKernel.g α * √2) (GraphFront.cost F 1 hα h1 1))
  have hC : 0 ≤ C := le_max_left _ _
  obtain ⟨K,hK,h⟩ := late_constant F hα h1 hlo hhi hC hV
  let D := max (2+2*A) (max (d+1) (d₀+d))
  refine ⟨6*D+1/20, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_q.eventually_ge_atTop 40,
    tendsto_q.eventually_ge_atTop C, tendsto_q.eventually_ge_atTop V,
    duration_absorption hc₀ hlo (by positivity : 0 ≤ 10*K^2)] with l hl hq hC' hV' hcost
  intro s₀ f κ B x v X H
  have hL : 0 < nextScale l := by unfold nextScale; positivity
  have hf := hlo.trans_le H.freq.1
  have hS : 0 ≤ duration c₀ f (nextScale l) := by unfold duration growth; positivity
  apply H.varying hlo hL hS hq hA (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) hC hC' hV'
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) hK _ (hcost f H.freq.1)
  intro k hk b hb hn
  exact h _ (by linarith) f H.freq k hk b hb hn v H.smooth

end Actual

section Analytic
variable {E : Type*} [NormedAddCommGroup E]
variable {Z : ℕ → ℤ → E} {f a ρ R C K hi μ : ℝ}

/-- The support input from Proposition 3.18(a). The parity is only
needed in the estimate for the resonant projection. -/
def Modes (Z : ℕ → ℤ → E) : Prop :=
  ∀ n k, Z n k ≠ 0 → 1 ≤ |k| ∧ |k| ≤ ((n+2:ℕ) : ℤ)

theorem Modes.finite (h : Modes Z) (n : ℕ) (g : ℤ → ℝ)
    (hg : ∀ k, Z n k = 0 → g k = 0) : Summable g := by
  apply summable_of_ne_finset_zero (s := Finset.Icc (-((n+2:ℕ) : ℤ)) ((n+2:ℕ) : ℤ))
  intro k hk
  apply hg
  by_contra hn
  exact hk (Finset.mem_Icc.mpr (abs_le.mp (h n k hn).2))

/-- The two sequences A and B in the input to (nl:N6b), starting at
degree two, without the time-dependent amplitude. -/
def projected (test : ℤ → Prop) [DecidablePred test] (f : ℝ) (Z : ℕ → ℤ → E)
    (n : ℕ) (k : ℤ) : ℝ :=
  if test k then (1+f*|(k:ℝ)|) * ‖Z n k‖ else 0

def resonant (f : ℝ) (Z : ℕ → ℤ → E) (n : ℕ) :=
  ∑' k, projected (fun k => |k| = 1) f Z n k

def outer (f : ℝ) (Z : ℕ → ℤ → E) (n : ℕ) :=
  ∑' k, projected (fun k => 2 ≤ |k|) f Z n k

def analyticMode (f a ρ : ℝ) (Z : ℕ → ℤ → E) (n : ℕ) (k : ℤ) : ℝ :=
  ((1+f*|(k:ℝ)|)^a * exp (ρ*|(k:ℝ)|)) * ‖Z n k‖

def analyticCost (f a ρ R : ℝ) (Z : ℕ → ℤ → E) (n : ℕ) :=
  R^(n+2) * ∑' k, analyticMode f a ρ Z n k

/-- One constant suffices for all allowed frequencies and degrees.
The factor 2^m pays for the full real power a. -/
def AnalyticFactor (hi a K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ f ∈ Icc (0:ℝ) hi, ∀ m : ℕ, 1 ≤ m → ∀ x ∈ Icc (0:ℝ) m,
    (1+f*x)^a ≤ K * 2^m

theorem analytic_factor (hhi : 0 ≤ hi) (ha : 0 ≤ a) :
    ∃ K, AnalyticFactor hi a K := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a (log 2)
    (Real.log_pos (by norm_num))).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := ht.bddAbove_range
  refine ⟨(1+hi)^a * max M 0, by positivity, ?_⟩
  intro f hf m hm x hx
  have hb : (m:ℝ)^a * exp (-log 2 * m) ≤ max M 0 :=
    (hM (mem_range_self m)).trans (le_max_left _ _)
  rw [neg_mul,mul_comm (log 2),Real.exp_neg,Real.exp_natCast_mul,
    Real.exp_log (by norm_num), ← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hb
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hx' := mul_le_mul hf.2 hx.2 hx.1 hhi
  have hp : 0 ≤ 1+f*x := add_nonneg zero_le_one (mul_nonneg hf.1 hx.1)
  calc
    _ ≤ ((1+hi)*m)^a := Real.rpow_le_rpow hp (by linarith) ha
    _ = (1+hi)^a * (m:ℝ)^a := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem Modes.projection (h : Modes Z) (n : ℕ) :
    Summable (fun k : ℤ => (1+f*|(k:ℝ)|) * ‖Z n k‖) ∧
    (∑' k : ℤ, (1+f*|(k:ℝ)|) * ‖Z n k‖) = resonant f Z n + outer f Z n := by
  refine ⟨h.finite n _ (by intro k hk; simp [hk]), ?_⟩
  have hp (p : ℤ → Prop) [DecidablePred p] : Summable (projected p f Z n) :=
    h.finite n _ (by intro k hk; simp [projected,hk])
  unfold resonant outer
  rw [← (hp (fun k => |k| = 1)).tsum_add (hp (fun k => 2 ≤ |k|))]
  apply tsum_congr
  intro k
  by_cases hn : Z n k = 0
  · simp [projected,hn]
  have hh := (h n k hn).1
  by_cases hk : |k| = 1
  · simp [projected,hk]
  · have hh' : 2 ≤ |k| := by omega
    simp [projected,hk,hh']

theorem Modes.degree (h : Modes Z) (hf : f ∈ Icc (0:ℝ) hi) (hρ : 0 ≤ ρ)
    (hR : 0 ≤ R) (hK : AnalyticFactor hi a K) (n : ℕ) :
    analyticCost f a ρ R Z n ≤ K * ((2 * exp ρ * R)^(n+2) * resonant f Z n +
      (2 * exp ρ * R)^(n+2) * outer f Z n) := by
  let M := K * 2^(n+2) * exp ρ ^ (n+2)
  have hM : 0 ≤ M := by have := hK.1; unfold M; positivity
  have hf₀ := hf.1
  have hmode (k : ℤ) :
      analyticMode f a ρ Z n k ≤ M * ((1+f*|(k:ℝ)|) * ‖Z n k‖) := by
    by_cases hn : Z n k = 0
    · simp [analyticMode,hn]
    have hk : |(k:ℝ)| ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast (h n k hn).2
    have hp := hK.2 _ hf (n+2) (by omega) _ ⟨abs_nonneg _,hk⟩
    have he : exp (ρ*|(k:ℝ)|) ≤ exp ρ ^ (n+2) := by
      rw [← Real.exp_natCast_mul,mul_comm _ ρ]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk hρ)
    have hm : (1+f*|(k:ℝ)|)^a * exp (ρ*|(k:ℝ)|) ≤ M :=
      mul_le_mul hp he (exp_pos _).le (by have := hK.1; positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hm.trans (le_mul_of_one_le_right hM
      (le_add_of_nonneg_right (by positivity)))) (norm_nonneg _)
  have hs := h.finite n (analyticMode f a ρ Z n) (by intro k hk; simp [analyticMode,hk])
  obtain ⟨h₁,h₂⟩ := h.projection (f := f) n
  have hu := hs.tsum_le_tsum hmode (h₁.mul_left M)
  rw [tsum_mul_left,h₂] at hu
  apply (mul_le_mul_of_nonneg_left hu (pow_nonneg hR (n+2))).trans
  unfold M
  rw [mul_pow,mul_pow]
  exact le_of_eq (by ring)

/-- The projection estimates in (nl:N6b) imply (nl:N6c), for any real
horizontal order a. Both inputs are taken at the larger radius. -/
theorem analytic_estimate (h : Modes Z) (hf : f ∈ Icc (0:ℝ) hi) (hρ : 0 ≤ ρ)
    (hR : 0 ≤ R) (hK : AnalyticFactor hi a K) (hC : 0 ≤ C)
    (hres : Summable (fun n : ℕ => (2 * exp ρ * R)^(n+2) * resonant f Z n) ∧
      (∑' n : ℕ, (2 * exp ρ * R)^(n+2) * resonant f Z n) ≤
        C * (μ^2)⁻¹ * (2 * exp ρ * R)^3)
    (hout : Summable (fun n : ℕ => (2 * exp ρ * R)^(n+2) * outer f Z n) ∧
      (∑' n : ℕ, (2 * exp ρ * R)^(n+2) * outer f Z n) ≤ C * (2 * exp ρ * R)^2) :
    Summable (analyticCost f a ρ R Z) ∧
    (∑' n, analyticCost f a ρ R Z n) ≤
      8*K*C * (exp (2*ρ)*R^2 + exp (3*ρ)*(μ^2)⁻¹*R^3) := by
  have hn (n) : 0 ≤ analyticCost f a ρ R Z n := by
    have hf' := hf.1
    apply mul_nonneg (by positivity)
    exact tsum_nonneg (fun k => by unfold analyticMode; positivity)
  have hs := (hres.1.add hout.1).mul_left K
  have hu := h.degree hf hρ hR hK
  have hs' : Summable (analyticCost f a ρ R Z) := .of_nonneg_of_le hn hu hs
  refine ⟨hs', (hs'.tsum_le_tsum hu hs).trans ?_⟩
  rw [tsum_mul_left,hres.1.tsum_add hout.1]
  apply (mul_le_mul_of_nonneg_left (add_le_add hres.2 hout.2) hK.1).trans
  have h₂ : exp (2*ρ) = exp ρ ^ 2 := by simpa using Real.exp_natCast_mul 2 ρ
  have h₃ : exp (3*ρ) = exp ρ ^ 3 := by simpa using Real.exp_natCast_mul 3 ρ
  rw [h₂,h₃]
  have := hK.1
  linarith only [show 0 ≤ K*C*exp ρ^2*R^2 by positivity]

/-- Reindex the recursion in Proposition 3.18(a) starting at degree two. -/
theorem formal_modes [NormedSpace ℂ E] [NormedSpace ℝ E]
    {U : WaveCoefficients.Coeff E} {e ebar : E} {S : WaveCoefficients.Pencil E}
    {D : WaveCoefficients.Forms E}
    (h : WaveCoefficients.Formal f S D (WaveCoefficients.seed e ebar) U)
    (hs : WaveCoefficients.InvertibleTail S) (hd : WaveCoefficients.AddsModes D) :
    Modes (fun n => U (n+2)) := by
  intro n k hk
  obtain ⟨hl,hu,_⟩ := h.frequency hs hd (n+2) k hk
  exact ⟨hl,hu⟩

/-- Identification with the two finite sums appearing in the degree
recursion. P₂ may use the entire complement of |k| = 1 inside the
frequency window, since the zero mode vanishes. -/
theorem Modes.finite_projections (h : Modes Z) (f : ℝ) (n : ℕ) :
    let W := Finset.Icc (-((n+2:ℕ) : ℤ)) ((n+2:ℕ) : ℤ)
    resonant f Z n = ∑ k ∈ W.filter (fun k => |k| = 1), (1+f*|(k:ℝ)|) * ‖Z n k‖ ∧
    outer f Z n = ∑ k ∈ W.filter (fun k => ¬ |k| = 1), (1+f*|(k:ℝ)|) * ‖Z n k‖ := by
  let W := Finset.Icc (-((n+2:ℕ) : ℤ)) ((n+2:ℕ) : ℤ)
  have hz (p : ℤ → Prop) [DecidablePred p] (k : ℤ) (hk : k ∉ W) :
      projected p f Z n k = 0 := by
    have ho : Z n k = 0 := by
      by_contra hn
      exact hk (Finset.mem_Icc.mpr (abs_le.mp (h n k hn).2))
    simp [projected,ho]
  constructor
  · unfold resonant
    rw [tsum_eq_sum (hz (fun k => |k| = 1)),Finset.sum_filter]
    rfl
  · unfold outer
    rw [tsum_eq_sum (hz (fun k => 2 ≤ |k|)),Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hn : Z n k = 0
    · simp [projected,hn]
    have h₁ := (h n k hn).1
    have he : 2 ≤ |k| ↔ ¬ |k| = 1 := by omega
    simp only [projected,he]

end Analytic

section Split
variable {E : Type*} [NormedAddCommGroup E] {Z : ℕ → ℤ → E}
variable {C K L f hi : ℝ}

set_option maxRecDepth 4096 in
/-- Specialization at the terminal amplitude, formerly the only input
from the analytic estimate to the mixed-measure tail bound. -/
theorem frozen_of_projections (h : Modes Z) (hf : f ∈ Icc (0:ℝ) hi)
    (hL : 0 < L) (hC : 0 ≤ C) (hK : AnalyticFactor hi 2 K)
    (hres : Summable (fun n : ℕ => (2 * exp (f/16) * terminal L)^(n+2) * resonant f Z n) ∧
      (∑' n : ℕ, (2 * exp (f/16) * terminal L)^(n+2) * resonant f Z n) ≤
        C * (mu L^2)⁻¹ * (2 * exp (f/16) * terminal L)^3)
    (hout : Summable (fun n : ℕ => (2 * exp (f/16) * terminal L)^(n+2) * outer f Z n) ∧
      (∑' n : ℕ, (2 * exp (f/16) * terminal L)^(n+2) * outer f Z n) ≤
        C * (2 * exp (f/16) * terminal L)^2) :
    Frozen f (f/16) (terminal L) (frozenBound (8*K*C) L f) Z := by
  have hρ : 0 ≤ f/16 := div_nonneg hf.1 (by norm_num)
  have hr : 0 ≤ terminal L := by unfold terminal; positivity
  have hs := analytic_estimate h hf hρ hr hK hC hres hout
  have he : analyticCost f 2 (f/16) (terminal L) Z =
      fun n : ℕ => terminal L^(n+2) * ∑' k, weight f (f/16) k * ‖Z n k‖ := by
    funext n
    simp only [analyticCost,analyticMode,weight,Real.rpow_two]
  rw [he] at hs
  exact ⟨fun n => h.finite n _ (by intro k hk; simp [hk]),hs.1,hs.2⟩

end Split

section Uniform
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxRecDepth 4096 in
/-- The actual radius 2 exp(ρ₀) r₀ falls in the domain of (nl:N6b)
for all sufficiently large strip scales. The two series below are exactly
its resonant and outer projections. -/
theorem uniform_tail {C lo hi c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hlo : 0 < lo) (hhi : 0 ≤ hi) :
    ∃ C₂ : ℝ, ∀ᶠ l : ℝ in atTop, ∀ f ∈ Icc lo hi, ∀ s₀ ≤ (0:ℝ),
      ∀ Z : ℕ → ℤ → E, Modes Z →
      (∀ r ∈ Icc (0:ℝ) (c * mu (nextScale l)),
        Summable (fun n : ℕ => r^(n+2) * resonant f Z n) ∧
        (∑' n : ℕ, r^(n+2) * resonant f Z n) ≤ C * (mu (nextScale l)^2)⁻¹ * r^3) →
      (∀ r ∈ Icc (0:ℝ) (c * mu (nextScale l)),
        Summable (fun n : ℕ => r^(n+2) * outer f Z n) ∧
        (∑' n : ℕ, r^(n+2) * outer f Z n) ≤ C * r^2) →
      (∀ s ∈ Icc s₀ 0, ∀ k, Summable
        (fun n : ℕ => amplitude (nextScale l) f s ^ (n+2) • Z n k)) ∧
      Integrable (envelope (f/16) Z (amplitude (nextScale l) f) s₀) Mixed.mixed ∧
      (∫ k, envelope (f/16) Z (amplitude (nextScale l) f) s₀ k ∂Mixed.mixed)
        ≤ C₂ * (nextScale l)^2 := by
  obtain ⟨K,hK⟩ := analytic_factor hhi (by norm_num : (0:ℝ) ≤ 2)
  have hL : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  refine ⟨tailConstant lo hi (8*K*C),?_⟩
  filter_upwards [hL.eventually_ge_atTop 1,hL.eventually (wave_radius hc hi)] with l hl hr
  intro f hf s₀ hs₀ Z h hres hout
  have hf' := hlo.trans_le hf.1
  have hl' := zero_lt_one.trans_le hl
  have hr' : 2 * exp (f/16) * terminal (nextScale l) ∈ Icc (0:ℝ) (c * mu (nextScale l)) :=
    ⟨by unfold terminal; positivity,(hr f hf' hf.2).1⟩
  have hfrozen := frozen_of_projections h ⟨hf'.le,hf.2⟩ hl' hC hK (hres _ hr') (hout _ hr')
  exact tail_estimate (by have := hK.1; positivity) hl hlo hf.1 hf.2 hs₀ hfrozen

end Uniform

section Physical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {f ρ R B r : ℝ} {Z : ℕ → ℤ → E}

/-- Physical sum of a purely atomic density. A continuous real-linear
evaluation j at y allows the coefficient space to be a vertical jet. -/
def synthesize (j : ℝ → E →L[ℝ] ℂ) (U : ℤ → E) (x y : ℝ) : ℂ :=
  ∑' k : ℤ, Complex.exp (((k:ℝ)*x : ℝ) * Complex.I) * j y (U k)

omit [CompleteSpace E] in
theorem Frozen.term_bound (h : Frozen f ρ R B Z)
    (hf : 0 ≤ f) (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hr' : r ≤ R) :
    Summable (fun p : ℕ × ℤ => ‖r^(p.1+2) • Z p.1 p.2‖) := by
  obtain ⟨hs,_⟩ := h.joint (hr.trans hr')
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro p
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr _)]
  exact mul_le_mul (pow_le_pow_left₀ hr hr' _)
    (le_mul_of_one_le_left (norm_nonneg _) (weight_ge_one hf hρ _))
    (norm_nonneg _) (pow_nonneg (hr.trans hr') _)

/-- Exchange the degree and Fourier series by absolute convergence.
The value of the frequency-space tail is then the physical sum of the
given functions, with no convention about a divergent series. -/
theorem Frozen.synthesize_tail (h : Frozen f ρ R B Z)
    (hf : 0 ≤ f) (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hr' : r ≤ R)
    (j : ℝ → E →L[ℝ] ℂ) (x y : ℝ) :
    Summable (fun n : ℕ => ((r^(n+2):ℝ):ℂ) * synthesize j (Z n) x y) ∧
    synthesize j (tail r Z) x y =
      ∑' n : ℕ, ((r^(n+2):ℝ):ℂ) * synthesize j (Z n) x y := by
  have hs := h.term_bound hf hρ hr hr'
  let u (n : ℕ) (k : ℤ) := Complex.exp (((k:ℝ)*x : ℝ) * Complex.I) *
    j y (r^(n+2) • Z n k)
  have hu : Summable (Function.uncurry u) := by
    apply Summable.of_norm_bounded (hs.mul_left ‖j y‖)
    intro p
    simp only [Function.uncurry,u,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact (j y).le_opNorm _
  have he (n : ℕ) : (∑' k, u n k) = ((r^(n+2):ℝ):ℂ) * synthesize j (Z n) x y := by
    rw [synthesize,← tsum_mul_left]
    apply tsum_congr
    intro k
    unfold u
    rw [map_smul,Complex.real_smul,mul_left_comm]
  refine ⟨hu.prod.congr (fun n => he n), ?_⟩
  calc
    _ = ∑' k, ∑' n, u n k := by
      apply tsum_congr
      intro k
      have hk : Summable (fun n : ℕ => r^(n+2) • Z n k) :=
        (hs.prod_symm.prod_factor k).of_norm
      rw [tail,(j y).map_tsum hk,← tsum_mul_left]
    _ = ∑' n, ∑' k, u n k := hu.tsum_comm
    _ = _ := tsum_congr he

/-- From the real, odd functions of Proposition 3.18(a), recover these
symmetries for the Fourier tail itself on the full vertical domain. -/
theorem Frozen.physical_symmetry (h : Frozen f ρ R B Z)
    (hf : 0 ≤ f) (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hr' : r ≤ R)
    (j : ℝ → E →L[ℝ] ℂ) (x y : ℝ)
    (hreal : ∀ n, (starRingEnd ℂ) (synthesize j (Z n) x y) = synthesize j (Z n) x y)
    (hodd : ∀ n, synthesize j (Z n) (-x) (-y) = -synthesize j (Z n) x y) :
    (starRingEnd ℂ) (synthesize j (tail r Z) x y) = synthesize j (tail r Z) x y ∧
      synthesize j (tail r Z) (-x) (-y) = -synthesize j (tail r Z) x y := by
  rw [(h.synthesize_tail hf hρ hr hr' j x y).2,
    (h.synthesize_tail hf hρ hr hr' j (-x) (-y)).2]
  constructor
  · simp only [Complex.conj_tsum,map_mul,Complex.conj_ofReal,hreal]
  · simp only [hodd,mul_neg,tsum_neg]

end Physical

open Gsqg.Weighted (Front both)
open Gsqg.VerticalJet Gsqg.GraphFront

/-- Evaluation of the vertical jet as used in the physical wave. As
with the energy identification it is set to zero outside the faces. -/
def evalJet (F : Front) (m : ℕ) (y : ℝ) : Jet (both F) m →L[ℝ] ℂ := by
  classical
  exact if hy : y ∈ both F then
    (coordCLM (both F) m 0 ⟨y,hy⟩).restrictScalars ℝ else 0

theorem evalJet_apply (F : Front) (m : ℕ) (y : ℝ) (u : Jet (both F) m) :
    evalJet F m y u = GraphEnergy.toFun F m u y := by
  unfold evalJet GraphEnergy.toFun
  split
  next hy => exact (Compactness.rep_of_mem _ hy).symm
  next hy => exact (GraphExistence.rep_out _ hy).symm

/-- Acting on the single positive mode, the linearized potential is
G_κ * (p u) − (U + B y)u. Here `toFun` extends the graph by zero. -/
def linearSymbol (F : Front) (α k B : ℝ) (u : Jet (both F) 1) (y : ℝ) : ℂ :=
  (∫ w in both F, (FrozenKernel.G α k (y-w) : ℂ) *
    (signed F w * GraphEnergy.toFun F 1 u w)) -
    (((∫ v, FrozenKernel.G α 0 v * Weighted.p F (y-v)) + B*y : ℝ) : ℂ) *
      GraphEnergy.toFun F 1 u y

theorem symbol_eval {F : Front} {α k : ℝ} (hα : 0 < α) (h1 : α < 1)
    (hk : 0 ≤ k) (B : ℝ) (u : Jet (both F) 1) {y : ℝ} (hy : y ∈ both F) :
    evalJet F 1 y (graphOperator F hα h1 1 k B u) =
      Complex.I * (k:ℂ) * linearSymbol F α k B u y := by
  rw [evalJet_apply,GraphEnergy.toFun,Compactness.rep_of_mem _ hy,
    graphOperator_zero,linearSymbol]
  apply congrArg (fun w : ℂ => Complex.I * (k:ℂ) * w)
  apply congrArg₂ (· - ·)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (both_compact F).measurableSet] with w hw
    rw [GraphExistence.extend_diff (both_small F) _ hy hw,kernel_apply hα h1 hk]
    rfl
  · rw [GraphEnergy.toFun,Compactness.rep_of_mem _ hy]

/-- The two Fourier modes satisfy exactly ∂ₜℓ = κ ∂ₓD. -/
theorem pair_equation {J : Set ℝ} {k t : ℝ} {u : ℝ → ℝ → ℂ}
    (D : ℝ → ℂ) (x y : ℝ)
    (h : HasDerivWithinAt (fun s => u s y) (Complex.I * (k : ℂ) * D y) J t) :
    HasDerivWithinAt (fun s => pair (u s) x y)
      ((k:ℂ) * deriv (fun z => pair D z y) x) J t := by
  let c := starRingEnd ℂ
  have hc : HasDerivWithinAt (fun s => c (u s y))
      (c (Complex.I * (k : ℂ) * D y)) J t :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivWithinAt t h
  have hd := (h.mul_const (Complex.exp (Complex.I * x))).add
    (hc.mul_const (Complex.exp (-Complex.I * x)))
  have hx := ((hasDerivAt_id' x).ofReal_comp.const_mul Complex.I).cexp
  have hx' := ((hasDerivAt_id' x).ofReal_comp.const_mul (-Complex.I)).cexp
  have hxD := (hx.const_mul (D y)).add (hx'.const_mul (c (D y)))
  have hxder : deriv (fun z => pair D z y) x = _ := hxD.deriv
  rw [hxder]
  apply hd.congr_deriv
  simp only [c,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_one]
  ring

theorem varying_equation {F : Front} {α a b s : ℝ} {hα : 0 < α} {h1 : α < 1}
    {κ B : ℝ → ℝ} {z : ℝ → Jet (both F) 1} {v : Jet (both F) 1}
    (hz : Solution F 1 hα h1 κ B (fun _ => 0) a b s v z)
    (hs : s ∈ Icc a b) (hk : ∀ t ∈ Icc a b, 0 < κ t) (hc : ContinuousOn κ (Icc a b))
    (hBc : ContinuousOn B (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b)
    (x : ℝ) {y : ℝ} (hy : y ∈ both F) :
    HasDerivWithinAt (fun u => pair (GraphEnergy.toFun F 1 (z u)) x y)
      ((κ t:ℂ) * deriv (fun u => pair (linearSymbol F α (κ t) (B t) (z t)) u y) x)
      (Icc a b) t := by
  have h := homogeneous_derivative hz hs hk hc hBc t ht
  have hd := (evalJet F 1 y).hasFDerivAt.comp_hasDerivWithinAt t h
  rw [symbol_eval hα h1 (hk _ ht).le _ _ hy] at hd
  apply pair_equation (u := fun u => GraphEnergy.toFun F 1 (z u))
  simpa only [Function.comp_def,evalJet_apply] using hd

/-- The reality hypothesis occurs in Proposition 4.6 in energy space.
Transport it to the two physical first modes, including the endpoints
of the vertical faces. -/
theorem varying_symmetry {F : Front} (u : Jet (both F) 1)
    (hr : GraphSymmetry.RealForm F (GraphEnergy.iota F 1 u))
    (x : ℝ) {y : ℝ} (hy : y ∈ both F) :
    (starRingEnd ℂ) (pair (GraphEnergy.toFun F 1 u) x y) =
      pair (GraphEnergy.toFun F 1 u) x y ∧
    pair (GraphEnergy.toFun F 1 u) (-x) (-y) = -pair (GraphEnergy.toFun F 1 u) x y :=
  ⟨pair_real _ _ _,pair_odd_at _ _ _ ((GraphSymmetry.graph_iff F 1 u).mp hr y hy)⟩

theorem pair_differentiable (D : ℝ → ℂ) (x y : ℝ) :
    DifferentiableAt ℝ (fun z => pair D z y) x := by
  have hx := ((hasDerivAt_id' x).ofReal_comp.const_mul Complex.I).cexp
  have hx' := ((hasDerivAt_id' x).ofReal_comp.const_mul (-Complex.I)).cexp
  exact ((hx.const_mul (D y)).add (hx'.const_mul ((starRingEnd ℂ) (D y)))).differentiableAt

/-- Remove the negative first pair in physical variables. P denotes
the remaining potential D'(0)ζ₂ + Q(rZ₁+ζ₂) at the chosen y and time
s. The space derivative of the full potential is taken before the
leading pair is removed. -/
theorem physical_tail_equation {F : Front} {α L f s : ℝ} {hα : 0 < α} {h1 : α < 1}
    {J : Set ℝ} {v : Jet (both F) 1}
    (hf : 0 < f) (hv : graphOperator F hα h1 1 f 0 v = growth f L • v)
    (x : ℝ) {y : ℝ} (hy : y ∈ both F) (P ζ : ℝ → ℂ)
    (hP : DifferentiableAt ℝ P x)
    (h : HasDerivWithinAt
      (fun t => ζ t - pair (fun w => amplitude L f t • GraphEnergy.toFun F 1 v w) x y)
      ((f:ℂ) * deriv (P - fun z =>
        pair (fun w => amplitude L f s • linearSymbol F α f 0 v w) z y) x) J s) :
    HasDerivWithinAt ζ ((f:ℂ) * deriv P x) J s := by
  have he := symbol_eval hα h1 hf.le 0 v hy
  rw [hv,map_smul,evalJet_apply] at he
  have ht : HasDerivWithinAt
      (fun t => amplitude L f t • GraphEnergy.toFun F 1 v y)
      (Complex.I * (f:ℂ) * (amplitude L f s • linearSymbol F α f 0 v y)) J s := by
    have hd := ((amplitude_deriv L f s).smul_const (GraphEnergy.toFun F 1 v y)).hasDerivWithinAt
      (s := J)
    apply hd.congr_deriv
    rw [mul_comm (growth f L),←smul_smul,he,Complex.real_smul,Complex.real_smul]
    ring
  have hl := pair_equation
    (u := fun t w => amplitude L f t • GraphEnergy.toFun F 1 v w)
    (fun w => amplitude L f s • linearSymbol F α f 0 v w) x y ht
  have hd := h.add hl
  rw [deriv_sub hP (pair_differentiable _ _ _),← mul_add,sub_add_cancel] at hd
  have heq : (fun t => ζ t - pair (fun w => amplitude L f t • GraphEnergy.toFun F 1 v w) x y) +
      (fun t => pair (fun w => amplitude L f t • GraphEnergy.toFun F 1 v w) x y) = ζ := by
    funext t
    simp
  rwa [heq] at hd

section Direct
variable {E : Type*} [NormedAddCommGroup E]
variable {a hi D : ℝ} {C : ℕ → ℝ → ℝ}

/-- (nl:N6c) from the finite-section estimates used for (nl:N6b).
Index m is the index in WaveRadius, so m = 0 is the C¹ estimate.
The constants are chosen before the wave and all of its parameters. -/
theorem nl_N6c (hD : 0 ≤ D) (hc : ∀ m k, 0 ≤ k → 0 ≤ C m k)
    (hhi : 0 ≤ hi) (ha : 0 ≤ a) :
    WaveRadius.radius D ∈ Ioc (0:ℝ) 1 ∧ ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ (Z : ℕ → ℤ → E) (f ρ r μ : ℝ) (u : ℕ → ℝ) (A B P Q : ℕ → ℕ → ℝ),
        Modes Z → f ∈ Icc (0:ℝ) hi → 0 ≤ ρ → 0 ≤ r → μ ∈ Ioc (0:ℝ) 1 →
        2*exp ρ*r ≤ WaveRadius.radius D * μ →
        A m = resonant f Z → B m = outer f Z →
        WaveRadius.Estimates u A B P Q μ (2*exp ρ*r) D C →
        Summable (analyticCost f a ρ r Z) ∧
        (∑' n, analyticCost f a ρ r Z n) ≤ K*(exp (2*ρ)*r^2 + exp (3*ρ)*(μ^2)⁻¹*r^3) := by
  obtain ⟨hc₀,h⟩ := WaveRadius.nl_N6b hD hc
  obtain ⟨M,hM⟩ := analytic_factor hhi ha
  refine ⟨hc₀,?_⟩
  intro m
  obtain ⟨K,hK,hb⟩ := h m
  refine ⟨8*M*K,by have := hM.1; positivity,?_⟩
  intro Z f ρ r μ u A B P Q hm hf hρ hr hμ hr' hA hB he
  have ht := hb he hμ ⟨by positivity,hr'⟩
  rw [hA,hB] at ht
  exact analytic_estimate hm hf hρ hr hM hK ht.resonant ht.outer

variable [NormedSpace ℝ E] [CompleteSpace E]

set_option maxRecDepth 4096 in
/-- The h = λ_f μ wave, directly from the finite-section projection
and resolvent estimates at the one radius needed in Lemma 5.6(ii).
The vertical norm of E is now at order two (index 1). -/
theorem st_wave_tail {lo : ℝ} (hD : 0 ≤ D) (hc : ∀ m k, 0 ≤ k → 0 ≤ C m k)
    (hlo : 0 < lo) (hhi : 0 ≤ hi) :
    ∃ C₂ : ℝ, ∀ᶠ l : ℝ in atTop, ∀ f ∈ Icc lo hi, ∀ s₀ ≤ (0:ℝ),
      ∀ (Z : ℕ → ℤ → E) (u : ℕ → ℝ) (A B P Q : ℕ → ℕ → ℝ),
        Modes Z → A 1 = resonant f Z → B 1 = outer f Z →
        WaveRadius.Estimates u A B P Q (mu (nextScale l))
          (2 * exp (f/16) * terminal (nextScale l)) D C →
        (∀ s ∈ Icc s₀ 0, ∀ k, Summable
          (fun n : ℕ => amplitude (nextScale l) f s ^ (n+2) • Z n k)) ∧
        Integrable (envelope (f/16) Z (amplitude (nextScale l) f) s₀) Mixed.mixed ∧
        (∫ k, envelope (f/16) Z (amplitude (nextScale l) f) s₀ k ∂Mixed.mixed)
          ≤ C₂ * (nextScale l)^2 := by
  obtain ⟨hR,h⟩ := WaveRadius.nl_N6b hD hc
  obtain ⟨K,hK,hb⟩ := h 1
  obtain ⟨M,hM⟩ := analytic_factor hhi (by norm_num : (0:ℝ) ≤ 2)
  have hL : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  refine ⟨tailConstant lo hi (8*M*K),?_⟩
  filter_upwards [hL.eventually_ge_atTop 1,hL.eventually (wave_radius hR.1 hi)] with l hl hr
  intro f hf s₀ hs₀ Z u A B P Q hm hA hB he
  have hf' := hlo.trans_le hf.1
  have hl' := zero_lt_one.trans_le hl
  have hμ : mu (nextScale l) ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold mu; positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hl)⟩
  have ht := hb he hμ ⟨by unfold terminal; positivity,(hr f hf' hf.2).1⟩
  rw [hA,hB] at ht
  have hfrozen := frozen_of_projections hm ⟨hf'.le,hf.2⟩ hl' hK hM ht.resonant ht.outer
  exact tail_estimate (by have := hM.1; positivity) hl hlo hf.1 hf.2 hs₀ hfrozen

end Direct

section Expansion
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
variable {e ebar : E} {f ρ R B r : ℝ}

omit [NormedSpace ℂ E] in
/-- The two signs in the prescribed seed reconstruct the negative
first pair with no normalization factors in front of either atom. -/
theorem synthesize_seed (j : ℝ → E →L[ℝ] ℂ) (x y : ℝ)
    (hc : j y ebar = (starRingEnd ℂ) (j y e)) :
    synthesize j (WaveCoefficients.seed e ebar) x y =
      -pair (fun w => j w e) x y := by
  unfold synthesize
  rw [tsum_eq_sum (s := ({1,-1} : Finset ℤ))]
  · have hp : (((((1:ℤ):ℝ)*x):ℝ):ℂ) * Complex.I = Complex.I * (x:ℂ) := by
      push_cast
      ring
    have hn : (((((-1:ℤ):ℝ)*x):ℝ):ℂ) * Complex.I = -Complex.I * (x:ℂ) := by
      push_cast
      ring
    rw [Finset.sum_insert (by simp),Finset.sum_singleton,hp,hn]
    simp [WaveCoefficients.seed,hc,pair]
    ring
  · intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    simp [WaveCoefficients.seed,hk.1,hk.2]

variable [CompleteSpace E]

theorem pair_smul (r : ℝ) (a : ℝ → ℂ) (x y : ℝ) :
    pair (fun w => r • a w) x y = (r:ℂ) * pair a x y := by
  simp only [pair,Complex.real_smul,map_mul,Complex.conj_ofReal]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Identify the full physical series in Proposition 3.18(c) with the
tail minus the first pair. The degree zero row vanishes and every
summation is justified by the same terminal envelope. -/
theorem physical_series {Z : WaveCoefficients.Coeff E} {S : WaveCoefficients.Pencil E}
    {D : WaveCoefficients.Forms E}
    (hz : WaveCoefficients.Formal f S D (WaveCoefficients.seed e ebar) Z)
    (h : Frozen f ρ R B (fun n => Z (n+2)))
    (hf : 0 ≤ f) (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (hr' : r ≤ R)
    (j : ℝ → E →L[ℝ] ℂ) (x y : ℝ)
    (hc : j y ebar = (starRingEnd ℂ) (j y e)) :
    Summable (fun n : ℕ => ((r^n:ℝ):ℂ) * synthesize j (Z n) x y) ∧
    (∑' n : ℕ, ((r^n:ℝ):ℂ) * synthesize j (Z n) x y) =
      synthesize j (tail r (fun n => Z (n+2))) x y -
        pair (fun w => r • j w e) x y := by
  obtain ⟨hs,he⟩ := h.synthesize_tail hf hρ hr hr' j x y
  have ht : Summable (fun n : ℕ => ((r^n:ℝ):ℂ) * synthesize j (Z n) x y) := by
    rw [← summable_nat_add_iff 2]
    exact hs
  refine ⟨ht,?_⟩
  have h₀ : synthesize j (Z 0) x y = 0 := by simp [hz.start,synthesize]
  rw [← ht.sum_add_tsum_nat_add 2,he,Finset.sum_range_succ,Finset.sum_range_one,
    h₀,hz.first,synthesize_seed j x y hc]
  rw [pair_smul r (fun w => j w e),mul_zero,zero_add,pow_one,mul_neg,sub_eq_add_neg,add_comm]
end Expansion

end Gsqg.StripWave
