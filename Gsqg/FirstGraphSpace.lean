module

public import Gsqg.FirstNonlinearOperator
public import Gsqg.FirstWaveGrid
public import Gsqg.FirstWaveInitial

@[expose] public section

/-!
# Actual graph representatives on the first lattice

Proposition 5.13, Steps 3 and 4. We use strong measurability on the
whole frequency line, with the wave zero off the integers and the
remainder zero off the first lattice. The mass estimates take the
supremum of the weighted coefficient at the same time before summing.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.FirstGraphSpace

set_option maxRecDepth 4000

open Weighted (Front both)
open GraphLinear (Data)
open FirstNonlinear (Coeff jets)
open FirstMass (Family Admissible)
open FirstSourceControl (Times R)
open FirstWaveGrid (extend)
open VerticalJet (Jet)
open Mixed (first)
open StripWave (amplitude terminal mu)

variable {F : Front} {N : ℕ} {L l : ℝ}

theorem radius (hL : 1 ≤ L) (hl : 0 < l) (t : Times L) :
    R L l t ∈ Icc (0:ℝ) (l/16) := by
  obtain ⟨h,h'⟩ := FirstAnalytic.bounds hl
    (by positivity : 0 < L^40) t.property
  exact ⟨(by positivity : 0 ≤ l/16/2).trans h,h'⟩

/-- A finite lattice norm controls the physical horizontal derivative
also when the scale in the kernel is different from one. -/
def pack {I : Type*} {r : I → ℝ} (P : Data (both F)) (hN : 0 < N)
    (X : I → ℝ → Jet (both F) 1) (hm : ∀ t, StronglyMeasurable (X t))
    (hr : ∀ t, 0 ≤ r t) (h : jets N r X < ⊤) (t : I) : Coeff hN P := by
  have hc := FirstNonlinear.jets_plain (r := r) (N := N) P.scale (le_max_left 1 P.L)
    (le_max_right _ _) X
  have hf := (FirstNonlinear.actual_size hN hr X t P.L).trans hc
  exact GraphLinearJet.ofGraph le_rfl P.scale
    ⟨(hm t).aestronglyMeasurable,hf.trans_lt (ENNReal.mul_lt_top (by finiteness) h)⟩ (hm t)

section Remainder

/-- Zero extension from frequencies j/N. -/
def raw (N : ℕ) (x : Family F) (t : Times L) (k : ℝ) :=
  extend (fun j => x j t) (k*N)

theorem raw_strong (N : ℕ) (x : Family F) (t : Times L) :
    StronglyMeasurable (raw N x t) :=
  (FirstWaveGrid.strong _).comp_measurable (measurable_id.mul_const _)

theorem raw_grid (hN : 0 < N) (x : Family F) (t : Times L) (j : ℤ) :
    raw N x t ((j:ℝ)/N) = x j t := by
  rw [raw,div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0),FirstWaveGrid.extend_int]

theorem raw_jets (hN : 0 < N) (hL : 1 ≤ L) {x : Family F}
    (hx : Admissible L l N x) :
    jets N (R L l) (raw N x) ≤ ENNReal.ofReal (L^128)⁻¹ :=
  FirstNonlinear.input_small hL hx (raw_grid hN x)

variable (P : Data (both F)) (hN : 0 < N) (hL : 1 ≤ L) (hl : 0 < l)

/-- A total function for the source map. Only the admissible ball
enters the fixed point estimates. -/
def u (x : Family F) : Times L → Coeff hN P := by
  classical
  exact if hx : Admissible L l N x then
    pack P hN (raw N x) (raw_strong N x) (fun t => (radius hL hl t).1)
      ((raw_jets hN hL hx).trans_lt ENNReal.ofReal_lt_top) else 0

theorem u_val {x : Family F} (hx : Admissible L l N x) (t : Times L) :
    (u P hN hL hl x t).val = raw N x t := by
  rw [u,dite_eq_left hx]
  rfl

theorem u_grid {x : Family F} (hx : Admissible L l N x) (t : Times L) (j : ℤ) :
    (u P hN hL hl x t).val ((j:ℝ)/N) = x j t := by
  rw [u_val P hN hL hl hx,raw_grid hN]

@[simp] theorem u_zero : u P hN hL hl 0 = 0 := by
  funext t
  apply Subtype.ext
  rw [u_val P hN hL hl (FirstSourceControl.zero_mem L l N)]
  funext k
  change raw N (0 : Family F) t k = 0
  by_cases hk : k*N ∈ range Mixed.integers
  · obtain ⟨j,hj⟩ := hk
    rw [raw,← hj,Mixed.integers_apply,FirstWaveGrid.extend_int]
    rfl
  exact FirstWaveGrid.extend_out _ hk

theorem u_input {x : Family F} (hx : Admissible L l N x) :
    FirstParity.Input hN (fun t => (u P hN hL hl x t).val) :=
  FirstParity.admissible hN hx (u_grid P hN hL hl hx)

theorem u_jets {x : Family F} (hx : Admissible L l N x) :
    jets N (R L l) (fun t => (u P hN hL hl x t).val) ≤ ENNReal.ofReal (L^128)⁻¹ :=
  FirstNonlinear.input_small hL hx (u_grid P hN hL hl hx)

end Remainder


section Wave

open WaveBootstrap (weight shift)
open WaveCoefficients (window)
open WaveSummation (series joint)
open WaveResolvent (Space Bounds costAll)

variable {hi α C D : ℝ} {ha : 0 < α} {h1 : α < 1} {M : ℕ → ℝ}
  {he : F.ε ≤ 1/10} {hl₀ : 0 ≤ l} {e : Space F 0}

def factor (hi : ℝ) := 2 * Real.exp (hi/16)

/-- Uniform in the first scale and in the lattice denominator. -/
def budget (F : Front) (ha : 0 < α) (h1 : α < 1) (hi D : ℝ) :=
  factor hi * (2*(1+hi)*costAll F ha h1 2) + D * factor hi ^ 3 + D * factor hi ^ 2

theorem budget_nonneg (F : Front) (ha : 0 < α) (h1 : α < 1)
    (hh : 0 ≤ hi) (hD : 0 ≤ D) : 0 ≤ budget F ha h1 hi D := by
  have := WaveResolvent.costAll_pos F ha h1 2
  unfold budget factor
  positivity

theorem margin (hL : 1 ≤ L) (hl : 0 < l) (t : Times L)
    {k : ℤ} {n : ℕ} (hk : k ∈ window n) :
    Real.exp (R L l t * |(k:ℝ)|) * (1+|(k:ℝ)|) * (amplitude L l t)^n ≤
      (factor l * terminal L)^n := by
  have hk' : |(k:ℝ)| ≤ n := by exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp hk)
  have hpow : 1+|(k:ℝ)| ≤ (2:ℝ)^n := by
    rw [add_comm]
    exact (add_le_add_left hk' _).trans (by exact_mod_cast n.lt_two_pow_self.succ_le)
  have he : Real.exp (R L l t * |(k:ℝ)|) ≤ Real.exp (l/16)^n := by
    rw [← Real.exp_natCast_mul,mul_comm (n:ℝ),Real.exp_le_exp]
    exact mul_le_mul (radius hL hl t).2 hk' (abs_nonneg _) (by positivity)
  have hp := zero_lt_one.trans_le hL
  rw [factor,mul_pow,mul_pow,mul_comm ((2:ℝ)^n)]
  exact mul_le_mul (mul_le_mul he hpow (by positivity) (by positivity))
    (pow_le_pow_left₀ (StripWave.amplitude_pos hp _ _).le
      (StripWave.amplitude_le hp hl t.property.2) n)
    (pow_nonneg (StripWave.amplitude_pos hp l t).le n) (by positivity)

theorem radial_le (hL : 1 ≤ L) (hl : 0 < l) (t : Times L) :
    amplitude L l t ≤ factor l * terminal L := by
  have hp := zero_lt_one.trans_le hL
  refine (StripWave.amplitude_le hp hl t.property.2).trans ?_
  exact le_mul_of_one_le_left (by unfold terminal; positivity)
    (by unfold factor; linarith [Real.one_le_exp (by positivity : 0 ≤ l/16)])

theorem estimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : WaveCoefficients.Coeff E} (hL : 1 ≤ L) (hl : 0 < l)
    (hs : ∀ n, Function.support (Z n) ⊆ ↑(window n))
    (h : Summable (joint (weight l) Z (factor l * terminal L)))
    (t : Times L) (k : ℤ) :
    Real.exp (R L l t * |(k:ℝ)|) * (1+|(k:ℝ)|) * ‖series Z (amplitude L l t) k‖ ≤
      ∑' n, joint (weight l) Z (factor l * terminal L) (n,k) := by
  have hp := (StripWave.amplitude_pos (zero_lt_one.trans_le hL) l t).le
  have hu := FirstWaveInitial.radial hl.le hp (radial_le hL hl t) h k
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hu)
    (by positivity : 0 ≤ Real.exp (R L l t * |(k:ℝ)|) * (1+|(k:ℝ)|))).trans ?_
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (hu.mul_left _) (h.prod_symm.prod_factor k)
  intro n
  by_cases hn : Z n k = 0
  · simp [joint,hn]
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hp _),← mul_assoc]
  exact mul_le_mul (margin hL hl t (hs n hn))
    (le_mul_of_one_le_left (norm_nonneg _) (WaveSummation.weight_one hl.le k))
    (norm_nonneg _) (pow_nonneg (hp.trans (radial_le hL hl t)) _)

private theorem prices (hL : 1 ≤ L) (hh : l ≤ hi) (hD : 0 ≤ D) :
    let q := factor l * terminal L
    D * (mu L ^ 2)⁻¹ * q^3 ≤ D * factor hi ^ 3 * terminal L ∧
    D * q^2 ≤ D * factor hi ^ 2 * terminal L := by
  intro q
  have ht : 0 < terminal L := by unfold terminal; positivity
  have hm : 0 < mu L := by unfold mu; positivity
  have hb : terminal L ≤ mu L := inv_anti₀ (by positivity)
    (pow_le_pow_right₀ hL (by norm_num : 40 ≤ 78))
  have hmu : mu L ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have he : 0 < factor hi := by unfold factor; positivity
  have hq : 0 ≤ q := by unfold q factor; positivity
  have hq' : q ≤ factor hi * terminal L := by
    unfold q factor
    gcongr
  constructor
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hq' 3)
      (by positivity : 0 ≤ D * (mu L ^ 2)⁻¹)).trans ?_
    rw [show D * (mu L ^ 2)⁻¹ * (factor hi * terminal L)^3 =
      D * factor hi ^ 3 * (terminal L * (terminal L ^ 2) / mu L ^ 2) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hb _) ht.le
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hq' 2) hD).trans ?_
    rw [mul_pow,← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sq]
    exact mul_le_of_le_one_left ht.le (hb.trans hmu)


variable (hL : 1 ≤ L) (hl : 0 < l) (hh : l ≤ hi) (hD : 0 ≤ D)
    (s : WaveHigh.Series F he ha h1 l (mu L) hl₀ e)
    (hb : Bounds F ha h1 l (mu L) C M)
    (bound : WaveRadius.Bound (shift (s.A 1)) (shift (s.B 1)) (mu L)
      (2 * Real.exp (l/16) * terminal L) D)

include hL hh hD hb bound in
/-- The two terms in (nl:N6b) have different powers of the amplitude.
The estimate on the cubic term uses terminal L ≤ μ. -/
theorem joint_bound :
    let J := joint (weight l) (s.Z 1) (factor l * terminal L)
    Summable J ∧ (∑' p, J p) ≤ budget F ha h1 hi D * terminal L := by
  let q := factor l * terminal L
  intro J
  have ht : 0 < terminal L := by unfold terminal; positivity
  have hq : 0 ≤ q := by unfold q factor; positivity
  have hj : Summable J := FirstWaveInitial.absolute hl₀ hq (s.support hb 1) bound
  have hrow (n : ℕ) (k : ℤ) (hk : k ∉ window n) : J (n,k) = 0 := by
    have hz : s.Z 1 n k = 0 := by by_contra h; exact hk (s.support hb 1 n h)
    simp [J,joint,hz]
  have heq (n : ℕ) : (∑' k, J (n,k)) = q^n * (s.A 1 n + s.B 1 n) := by
    rw [tsum_eq_sum (hrow n)]
    simp only [J,joint,← Finset.mul_sum]
    exact congrArg (q^n * ·) (WaveCoefficients.split_mass ..)
  have hz : s.A 1 0 + s.B 1 0 = 0 := by
    change WaveCoefficients.A _ _ _ + WaveCoefficients.B _ _ _ = _
    rw [← WaveCoefficients.split_mass]
    simp [WaveCoefficients.X,WaveCoefficients.mass,(s.formal 1).start]
  have hsum : (∑' n : ℕ, ∑' k, J (n+2,k)) =
      (∑' n : ℕ, q^(n+2) * shift (s.A 1) n) + ∑' n : ℕ, q^(n+2) * shift (s.B 1) n := by
    change _ = (∑' n : ℕ, (2 * Real.exp (l/16) * terminal L)^(n+2) * shift (s.A 1) n) +
      ∑' n : ℕ, (2 * Real.exp (l/16) * terminal L)^(n+2) * shift (s.B 1) n
    rw [← bound.resonant.1.tsum_add bound.outer.1]
    apply tsum_congr
    intro n
    rw [heq,mul_add]
    rfl
  have hseed : q * s.A 1 1 ≤ factor hi * (2*(1+hi)*costAll F ha h1 2) * terminal L := by
    rw [mul_right_comm (factor hi)]
    refine mul_le_mul ?_ (s.seed_limits hh 1).2 (zero_le_one.trans (s.seed_limits hh 1).1)
      (by unfold factor; positivity)
    unfold q factor
    gcongr
  refine ⟨hj,?_⟩
  rw [hj.tsum_prod,hj.prod.tsum_eq_zero_add,
    ((summable_nat_add_iff 1).mpr hj.prod).tsum_eq_zero_add,heq,heq,hz,mul_zero,zero_add,
    pow_one,s.first_outer,add_zero,hsum,budget,add_mul,add_mul,add_assoc]
  have hp := prices hL hh hD
  exact add_le_add hseed (add_le_add (bound.resonant.2.trans hp.1) (bound.outer.2.trans hp.2))

def full (t : Times L) := extend (series (s.Z 0) (amplitude L l t))

include hL hl hh hD hb bound in
/-- Quantitative analytic bound for the actual full wave, projected
from the compatible second vertical jet. -/
theorem full_jets (hN : 0 < N) :
    jets N (R L l) (full s) ≤ ENNReal.ofReal (budget F ha h1 hi D * terminal L) := by
  obtain ⟨hj,hb'⟩ := joint_bound hL hh hD s hb bound
  let J := joint (weight l) (s.Z 1) (factor l * terminal L)
  have hq : 0 ≤ factor l * terminal L := by unfold factor terminal; positivity
  have hn (k : ℤ) : 0 ≤ ∑' n, J (n,k) := tsum_nonneg fun n =>
    WaveSummation.joint_nonneg (s.Z 1) (WaveSummation.weight_one hl.le) hq _
  have hconv : (∑' k, ∑' n, J (n,k)) ≤ budget F ha h1 hi D * terminal L :=
    (hj.prod_symm.tsum_prod.symm.trans ((Equiv.prodComm ℤ ℕ).tsum_eq _)).trans_le hb'
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hconv)
  rw [ENNReal.ofReal_tsum_of_nonneg hn hj.prod_symm.prod]
  unfold jets full
  rw [FirstWaveGrid.size_extend hN]
  refine tsum_le_tsum fun k => iSup_le fun t => ?_
  have ha' := (StripWave.amplitude_pos (zero_lt_one.trans_le hL) l t).le
  have hlow : ‖series (s.Z 0) (amplitude L l t) k‖ ≤ ‖series (s.Z 1) (amplitude L l t) k‖ := by
    rw [← FirstWaveInitial.compatibility s hb 1 hj ha' (radial_le hL hl t)]
    exact (GraphInitial.lower_norm (by omega) _).trans_le (GraphInitial.size_le (by omega) _)
  simp only [Wiener.joint,Wiener.analytic,Wiener.horizontal,one_mul,pow_one,← ofReal_norm]
  rw [show 1 + ENNReal.ofReal |(k:ℝ)| = ENNReal.ofReal (1+|(k:ℝ)|) by
        rw [ENNReal.ofReal_add zero_le_one (abs_nonneg _),ENNReal.ofReal_one],
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hlow (by positivity)).trans
    (estimate hL hl (s.support hb 1) hj t k))


include hL hh hD hb bound in
theorem low_summable : Summable (joint (weight l) (s.Z 0) (factor l * terminal L)) := by
  have hq : 0 ≤ factor l * terminal L := by unfold factor terminal; positivity
  refine Summable.of_nonneg_of_le (WaveSummation.joint_nonneg _ (WaveSummation.weight_one hl₀)
    hq) ?_ (joint_bound hL hh hD s hb bound).1
  rintro ⟨n,k⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((s.lower_norm hb (show 0 ≤ (1:ℕ) by omega) n k).symm.trans_le
      (GraphInitial.size_le (by omega) _)) (WaveBootstrap.weight_nonneg hl₀ _)) (pow_nonneg hq _)

include hL hl hh hD hb bound in
theorem full_continuous (k : ℝ) : Continuous (fun t => full s t k) := by
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hk
    simp only [full,Mixed.integers_apply,FirstWaveGrid.extend_int,series]
    have hj := low_summable hL hh hD s hb bound
    have hq : 0 ≤ factor l * terminal L := by unfold factor terminal; positivity
    refine continuous_tsum ?_ (FirstWaveInitial.radial hl.le hq le_rfl hj j) ?_
    · intro n
      unfold amplitude
      fun_prop
    intro n t
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (pow_nonneg hq _),
      Real.norm_of_nonneg (pow_nonneg (StripWave.amplitude_pos (zero_lt_one.trans_le hL) l t).le _)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (StripWave.amplitude_pos (zero_lt_one.trans_le hL) l t).le
        (radial_le hL hl t) _) (norm_nonneg _)
  simp only [full,FirstWaveGrid.extend_out _ hk]
  exact continuous_const

include hL hl hh hD hb bound in
theorem full_real (t : Times L) (k : ℝ) :
    full s t (-k) = GraphNegative.jet (both F) 1 (full s t k) := by
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hk
    have hu := (FirstWaveInitial.radial hl.le
      (StripWave.amplitude_pos (zero_lt_one.trans_le hL) l t).le (radial_le hL hl t)
      (low_summable hL hh hD s hb bound) j).of_norm
    simp only [full,Mixed.integers_apply,← Int.cast_neg,FirstWaveGrid.extend_int,series]
    rw [(GraphNegative.jet (both F) 1).map_tsum hu]
    refine tsum_congr fun n => ?_
    have he' := WaveSymmetry.reality F 1 ha h1 he l hl₀ le_rfl hb (s.formal 0) hl n (-j)
    rw [neg_neg] at he'
    rw [map_smul,he']
  have hk' : -k ∉ range Mixed.integers := by
    rintro ⟨j,hj⟩
    exact hk ⟨-j,by simp only [Mixed.integers_apply,Int.cast_neg] at hj ⊢; rw [hj,neg_neg]⟩
  simp only [full,FirstWaveGrid.extend_out _ hk,FirstWaveGrid.extend_out _ hk',map_zero]

open scoped ComplexConjugate in
include hL hl hh hD hb bound in
theorem full_odd (hs : WavePhase.Symmetric F e) (t : Times L) (k y : ℝ) :
    GraphEnergy.toFun F 1 (full s t k) (-y) = -conj (GraphEnergy.toFun F 1 (full s t k) y) := by
  by_cases hk : k ∈ range Mixed.integers
  · rw [← GraphNegative.toFun_jet,← full_real hL hl hh hD s hb bound t k]
    obtain ⟨j,rfl⟩ := hk
    have hu (i : ℤ) := (FirstWaveInitial.radial hl.le
      (StripWave.amplitude_pos (zero_lt_one.trans_le hL) l t).le (radial_le hL hl t)
      (low_summable hL hh hD s hb bound) i).of_norm
    let A (z : ℝ) := (FirstParity.sensor F z).restrictScalars ℝ
    have heq (z : ℝ) (v : Space F 1) : A z v = GraphEnergy.toFun F 1 v z :=
      FirstParity.sensor_apply v z
    simp only [full,Mixed.integers_apply,← Int.cast_neg,FirstWaveGrid.extend_int,series,← heq]
    rw [(A (-y)).map_tsum (hu j),(A y).map_tsum (hu (-j)),← tsum_neg]
    refine tsum_congr fun n => ?_
    have he' := WaveSymmetry.central F 1 ha h1 he l hl₀ le_rfl hb (s.formal 0) hl
      (WavePhase.lift_symmetry F (s.lift 0) hs) n (-j)
    rw [neg_neg] at he'
    have hsig := WaveSymmetry.sigma_apply F 1 (s.Z 0 n j) y
    rw [he'] at hsig
    rw [map_smul,map_smul,← smul_neg,heq,heq]
    exact congrArg (fun z : ℂ => (amplitude L l t)^n • z) (neg_eq_iff_eq_neg.mp hsig.symm)
  simp only [full,FirstWaveGrid.extend_out _ hk,← FirstParity.sensor_apply,map_zero,neg_zero]

include hL hl hh hD hb bound in
theorem full_input (hN : 0 < N) (hs : WavePhase.Symmetric F e) :
    FirstParity.Input hN (full s) where
  measurable j := (full_continuous hL hl hh hD s hb bound _).stronglyMeasurable
  zero t := FirstWaveGrid.extend_zero (by simp [series,(s.formal 0).mean])
  real j _ t := by
    rw [Mixed.firstGrid_apply,Mixed.firstGrid_apply,Int.cast_neg,neg_div]
    exact full_real hL hl hh hD s hb bound t _
  odd _ _ t y _ := full_odd hL hl hh hD s hb bound hs t _ y

end Wave

section Representatives
open WaveResolvent (Bounds Space)
open WaveBootstrap (shift)
variable {hi α C D : ℝ} {ha : 0 < α} {h1 : α < 1} {M : ℕ → ℝ}
  {he : F.ε ≤ 1/10} {e : Space F 0}
  (P : Data (both F)) (hN : 0 < N) (hL : 1 ≤ L)
  (hl : 0 < P.L) (hh : P.L ≤ hi) (hD : 0 ≤ D) {hl₀ : 0 ≤ P.L}
  (s : WaveHigh.Series F he ha h1 P.L (mu L) hl₀ e)
  (hb : Bounds F ha h1 P.L (mu L) C M)
  (bound : WaveRadius.Bound (shift (s.A 1)) (shift (s.B 1)) (mu L)
    (2 * Real.exp (P.L/16) * terminal L) D)

/-- The wave uses the integer sublattice, with no factor of N. -/
def w : Times L → Coeff hN P :=
  pack P hN (full s) (fun _ => FirstWaveGrid.strong _)
    (fun t => (radius hL hl t).1)
    ((full_jets hL hl hh hD s hb bound hN).trans_lt ENNReal.ofReal_lt_top)

theorem w_val (t : Times L) :
    (w P hN hL hl hh hD s hb bound t).val =
      extend (WaveSummation.series (s.Z 0) (amplitude L P.L t)) := rfl

theorem w_jets :
    jets N (R L P.L) (fun t => (w P hN hL hl hh hD s hb bound t).val) ≤
      ENNReal.ofReal (budget F ha h1 hi D * (L^78)⁻¹) :=
  full_jets hL hl hh hD s hb bound hN

theorem w_grid {x : Family F} (hx : Admissible L P.L N x) (t : Times L) (j : ℤ) :
    ((w P hN hL hl hh hD s hb bound + u P hN hL hl x) t).val ((j:ℝ)/N) =
      full s t ((j:ℝ)/N) + x j t := by
  change full s t ((j:ℝ)/N) + (u P hN hL hl x t).val ((j:ℝ)/N) = _
  rw [u_grid P hN hL hl hx]

include hL hl hh hD hb bound in
/-- The actual sum is an element of the common graph domain at every
time with direct access to the two physical sublattices. -/
theorem graph {x : Family F} (hx : Admissible L P.L N x) (t : Times L) :
    AnalyticGraph.IsGraph (first N hN) 1 0 P.L (full s t + raw N x t) := by
  have h := GraphLinearJet.space_graph P.scale
    ((w P hN hL hl hh hD s hb bound + u P hN hL hl x) t)
  change AnalyticGraph.IsGraph (first N hN) 1 0 P.L
    (full s t + (u P hN hL hl x t).val) at h
  rwa [u_val P hN hL hl hx] at h


theorem w_input (hs : WavePhase.Symmetric F e) :
    FirstParity.Input hN (FirstNonlinear.values (w P hN hL hl hh hD s hb bound)) :=
  full_input hL hl hh hD s hb bound hN hs

theorem w_continuous (j : ℤ) :
    Continuous (fun t => (w P hN hL hl hh hD s hb bound t).val ((j:ℝ)/N)) :=
  full_continuous hL hl hh hD s hb bound _

/-- On the large-scale range the honest wave and correction give
the system used by the first-strip source operator. -/
def system {H : ℝ} (hp : P.p = Weighted.p F)
    (hlarge : 32 * H * (budget F ha h1 hi D + 2) ≤ L) (hscale : 2 ≤ L)
    (hu : P.L ≤ H) (hd : 1 ≤ H * P.L) (hone : 1 ≤ H) :
    FirstNonlinear.System hN P L P.L H (budget F ha h1 hi D) where
  w := w P hN hL hl hh hD s hb bound
  u := u P hN hL hl
  zero := u_zero P hN hL hl
  grid := fun _ hx => u_grid P hN hL hl hx
  wave := w_jets P hN hL hl hh hD s hb bound
  profile := hp
  ref := rfl
  large := hlarge
  scale := hscale
  positive := hl
  radius := fun t => (radius hL hl t).1
  upper := hu
  lower := hd
  one := hone
  nonneg := budget_nonneg F ha h1 (hl.le.trans hh) hD

end Representatives
end Gsqg.FirstGraphSpace
