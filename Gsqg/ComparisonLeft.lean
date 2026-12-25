module

public import Gsqg.ComparisonAssignedWindows

@[expose] public section

/-!
# The complete early-window estimate in Proposition 5.9

The outer comparison needs the value on the first window. Here we keep
the horizontal derivative as well. Rescale both terms by Q^Λ, use the
uniform spectral bound with unit frequency, then pay the extra Q^Λ at
the exponential joining amplitude. The endpoint is included.
-/

noncomputable section
open Set Filter
namespace Gsqg.ComparisonLeft

open StripTimes (q q_pos nextScale epsilon)
open StripWave (amplitude amplitude_pos amplitude_le amplitude_mono terminal)
open ComparisonWindows (sumCost cap small Budget Cost small_join budgets)
open ComparisonLateOn (Λ)

set_option maxRecDepth 16000
set_option maxHeartbeats 850000

variable {N c₀ z E lam x : ℝ}

theorem scale {u : ℝ → ℝ} (h : Cost lam E u x) (hz : 1 ≤ z) :
    Cost (z * lam) (z * E) u x := by
  have hz' := zero_le_one.trans hz
  refine ⟨h.diff,?_⟩
  rw [mul_assoc,abs_mul z,abs_of_nonneg hz']
  apply le_trans _ (mul_le_mul_of_nonneg_left h.pay hz')
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left (abs_nonneg _) hz) le_rfl

theorem discount {u : ℝ → ℝ} (h : Cost lam E u x) (hz : 1 ≤ z) :
    Cost (lam/z) E u x := by
  refine ⟨h.diff,le_trans ?_ h.pay⟩
  rw [div_mul_eq_mul_div,abs_div,abs_of_nonneg (zero_le_one.trans hz)]
  exact add_le_add le_rfl (div_le_self (abs_nonneg _) hz)

def Small (l c₀ Λ D N : ℝ) (n₆ n₇ : ℕ) : Prop :=
  Budget l c₀ 1 D N n₆ n₇ ∧
    ∀ f > (0:ℝ), ∀ r : ℝ, 0 ≤ r → r ≤ ComparisonWindows.join l c₀ f →
      r ≤ terminal (nextScale l) → q l ^ Λ * sumCost l c₀ f 1 D N n₆ n₇ r ≤ epsilon l ^ 2

theorem uniform (hc : 0 < c₀) (hN : 0 ≤ N) (Λ D : ℝ) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop, Small l c₀ Λ D N n₆ n₇ := by
  filter_upwards [budgets hc zero_le_one hN D n₆ n₇,
    StripTimes.strip_comparisons zero_lt_one zero_lt_one (Λ+1) 0,
    StripTimes.tendsto_q.eventually_ge_atTop 8,
    small_join hc (by norm_num : (0:ℝ)<4) Λ,
    small_join hc (by norm_num : (0:ℝ)<16) (Λ+D),
    small_join hc (by norm_num : (0:ℝ)<24) (Λ+((n₇+n₆:ℕ):ℝ))]
    with l h he hq h₀ h₁ h₂
  refine ⟨h,?_⟩
  intro f hf r hr hj ht
  have hp := q_pos l
  have hx := he.2.2.1
  rw [Real.rpow_neg hp.le,Real.rpow_add hp,Real.rpow_one,← one_div,
    le_div_iff₀ (by positivity)] at hx
  have hε : 8 * q l ^ Λ * epsilon l ≤ 1 := by
    have hε : 0 < epsilon l := Real.exp_pos _
    linarith only [hx,mul_le_mul_of_nonneg_right hq
      (show 0 ≤ q l ^ Λ * epsilon l by positivity)]
  specialize h₀ f hf
  specialize h₁ f hf
  specialize h₂ f hf
  rw [Real.rpow_add hp] at h₁
  rw [Real.rpow_add hp,Real.rpow_natCast] at h₂
  have hb : sumCost l c₀ f 1 D N n₆ n₇ r ≤ 2 * epsilon l ^ 3 +
      ComparisonWindows.join l c₀ f +
      4 * q l ^ D * ComparisonWindows.join l c₀ f +
      6 * q l ^ (n₇+n₆) * ComparisonWindows.join l c₀ f := by
    have hs : small l ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h.large)
    have hs' := (mul_le_of_le_one_left hr hs).trans hj
    have he' := mul_le_mul_of_nonneg_left ht
      (show 0 ≤ 4 * (1+(1:ℝ)) * N * nextScale l ^ 2 * r by positivity)
    unfold sumCost cap
    linarith only [hs',hr,hj,he',mul_le_mul_of_nonneg_right h.lead hr,
      mul_le_mul_of_nonneg_right h.tail hr,mul_le_mul_of_nonneg_right h.correction hr]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ q l ^ Λ)).trans ?_
  linarith only [h₀,h₁,h₂,mul_le_mul_of_nonneg_right hε (sq_nonneg (epsilon l))]

section Physical

open StripSpace StripSource Outer FirstStretch Scales
open ComparisonWaves (Waves)
open ComparisonLateOn (Correction graph)
open TimeChange (freq clock)
open EarlyUniform (rate)
open Weighted (Front)
open FirstScale (duration)
open ComparisonAssignedWindows (data radius)
open ComparisonWindows (assembled slow)
open EarlyModes (strip)
open LevelGraph (bands)

variable {a : Parameters} {c C τ lo hi f U D V N γ CV Cw K : ℝ} {n m n₆ n₇ : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {P : Front} {he : P.ε ≤ 1/10} {hf : CriticalBand.Thin a.α P}
  {b : ComparisonClock.Clock s c₀ lo hi f}
  {w : Waves P he b U D V N}
  {R Z₀ C' A lo' B : ℝ}
  {r : LateParameters.Prepared ha hu hf R (L (a.L 0) n) f Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇}
  {Y : a.enlarge.space → LevelGraph.Point → ℝ}

theorem assigned (h : Small (L (a.L 0) n) c₀ (Λ a.α) D N n₆ n₇)
    (hY : ∀ i, ComparisonSlow.Selection P m K I b i (Y i))
    (z₀ : Correction r w)
    (hv : ∀ i, ‖z₀ i‖ ≤ LateContraction.ball (Q (a.L 0) (n+1)))
    (i : a.enlarge.space) (t : ℝ) (ht : t ∈ Icc (b.joining i) (time (a.L 0)))
    (hs : clock (time (a.L 0)) (rate s i) t ∈ Icc (ComparisonTerminalAssembly.start b i)
        (-duration c₀ f (L (a.L 0) (n+1)))) (x : ℝ) {y : ℝ} (hy : y ∈ bands P.ε) :
    Cost (freq f (time (a.L 0)) (s.frame i).g t) (epsilon (L (a.L 0) n) ^ 2)
      (fun u => graph w Y z₀ i ((t,u),y)) x := by
  let j := strip b w.large w.coeff_pos w.lower i
  let u := clock (time (a.L 0)) (rate s i) t
  let lam := freq f (time (a.L 0)) (s.frame i).g t
  have hu : u ∈ Icc j.start 0 := ⟨hs.1,hs.2.trans j.data.join.2⟩
  let H := q (L (a.L 0) n) ^ Λ a.α
  have hH : 1 ≤ H := Real.one_le_rpow (StripTimes.q_ge_one _)
    ((by norm_num : (0:ℝ) ≤ 3).trans j.data.large)
  have hpos := zero_lt_one.trans_le hH
  have hl : |lam/H| ≤ 1 := by
    have he : j.κ u = lam :=
      congrArg (freq f (time (a.L 0)) (s.frame i).g) ((b.join i).late.rescale.left ht)
    rw [← he,abs_div,abs_of_nonneg hpos.le,
      abs_of_nonneg (show 0 ≤ j.κ u from j.data.frequency.le.trans (j.scene.strip.stretch_bounds hu).1),
      div_le_iff₀ hpos,one_mul]
    exact (j.scene.strip.stretch_bounds hu).2
  have h₀ := discount (slow (hY i) (Icc_subset_Icc (b.join i).start.le le_rfl ht) x hy) hH
  have hx := assembled h.1 (data (r := r) (w := w) i) rfl
    (radius (r := r) (w := w) i) (hv i) w.frozen.tail (w.mode i) hu h₀ hy hl
      false (fun _ => hs.2) (by simp)
  have hz := scale hx hH
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ hpos.ne'] at hz
  exact hz.mono (h.2 f w.positive _ (amplitude_pos w.large _ _).le
      (amplitude_mono w.large w.positive hs.2) (amplitude_le w.large w.positive hu.2))

end Physical

end Gsqg.ComparisonLeft
