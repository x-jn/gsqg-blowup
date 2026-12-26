module

public import Gsqg.StripVelocityEarly
public import Gsqg.StripMatrixLate

@[expose] public section

/-!
# Matrix perturbations on the two time windows

The offset is small compared to every inverse power of Q. For the
oriented wave we use the remaining half of the prescribed absolute
error. This keeps the coefficient of the absolute error equal to one.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralMatrixMoved

open Set Filter MovingFrame StripTimes Real
open Stretch (entries)
open Gsqg.StripMatrixLate (next_top)
open scoped Topology

variable {c C D l : ℝ}

/-- A single threshold suffices for every pre-wave order. -/
theorem rapid :
    ∃ K : ℕ → ℝ, (∀ n, 0 < K n) ∧ ∀ l : ℝ, 1 ≤ l → ∀ n : ℕ,
      epsilon l ≤ K n * (q l)⁻¹ ^ n := by
  obtain ⟨K,hK,h⟩ := Gsqg.StripVelocityEarly.rapid
  refine ⟨fun n => √(K (n*2)),fun n => sqrt_pos.mpr (hK _),?_⟩
  intro l hl n
  have hq := q_pos l
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (hK _).le,← pow_mul]
  exact h l hl _

/-- Uniform numerical conditions on the offset and on the size of
the spatial variation of the derivative of the velocity. -/
structure Small (c D l : ℝ) : Prop where
  scale : 1 ≤ l
  offset : epsilon l ≤ 1/2
  rate : √(epsilon l) ≤ (nextScale l)⁻¹^78
  shear : D * epsilon l ≤ c/2
  noise : D * epsilon l ≤ (nextScale l)⁻¹^400/2

theorem small_eventually (hc : 0 < c) (hd : 0 < D) :
    ∀ᶠ l in atTop, Small c D l := by
  have hi : Tendsto (fun l => (q l)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_q
  have hD : ∀ᶠ l in atTop, D*(q l)⁻¹ ≤ min (1/2) (c/2) :=
    (hi.const_mul D).eventually (ge_mem_nhds (by rw [mul_zero]; positivity))
  filter_upwards [eventually_ge_atTop 1, next_top.eventually_ge_atTop 1, hD,
    hi.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    strip_comparisons zero_lt_one zero_lt_one 2 0,
    strip_comparisons zero_lt_one zero_lt_one 400 0] with l hl hL hD hq h₂ h₄
  have hp := q_pos l
  have hpos := zero_lt_one.trans_le hL
  have hε : epsilon l ≤ (q l)⁻¹^2 := by
    simpa only [rpow_neg hp.le,Real.rpow_two,inv_pow] using h₂.2.2.1
  have hε' := hε.trans (pow_le_of_le_one (inv_nonneg.mpr hp.le)
    (inv_le_one_of_one_le₀ (q_ge_one l)) (by norm_num))
  have hpow : nextScale l ^ (400:ℕ) ≤ q l := by
    rw [← Real.rpow_natCast,show ((400:ℕ):ℝ) = 400 by norm_num]
    exact h₄.1.trans (Real.rpow_le_self_of_one_le (q_ge_one l) (by norm_num))
  have hqL : (q l)⁻¹ ≤ (nextScale l)⁻¹^400 := by
    rw [inv_pow,← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) hpow
  obtain ⟨ha,hb⟩ := le_min_iff.mp hD
  refine ⟨hl,hε'.trans hq,?_,(mul_le_mul_of_nonneg_left hε' hd.le).trans hb,?_⟩
  · have hs : √(epsilon l) ≤ (q l)⁻¹ := (sqrt_le_iff).mpr ⟨by positivity,hε⟩
    exact hs.trans (hqL.trans (pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ hL) (by norm_num)))
  · calc
      _ ≤ D * (q l)⁻¹^2 := mul_le_mul_of_nonneg_left hε hd.le
      _ = D * (q l)⁻¹ * (q l)⁻¹ := by ring
      _ ≤ (1/2) * (nextScale l)⁻¹^400 := mul_le_mul ha hqL (by positivity) (by norm_num)
      _ = _ := by ring

/-- Move from the central entries to any sample with the given operator
norm variation. The lower coefficient stays strictly positive. -/
theorem shift_entries {A B : Mat} {r E C' : ℝ} (hc : 0 < c) (hC : c ≤ C)
    (hC' : 2*C ≤ C') (hr : 0 ≤ r)
    (h : FirstScale.entryBounds c C r (E/2) (entries A).b (entries A).a (entries A).c)
    (hd : ‖B-A‖ ≤ D) (hs : D ≤ c/2) (he : D ≤ E/2) :
    FirstScale.entryBounds (c/2) C' r E (entries B).b (entries B).a (entries B).c := by
  have hb := EarlyStretch.box_of_norm hd
  have h₁ : |(entries B).a - (entries A).a| ≤ D := hb.a
  have h₂ : |(entries B).b - (entries A).b| ≤ D := hb.b
  have h₃ : |(entries B).c - (entries A).c| ≤ D := hb.c
  obtain ⟨hl,hu,ha,hl',hu'⟩ := h
  have hr₁ := mul_le_mul_of_nonneg_right (show c/2 ≤ c by linarith only [hc]) hr
  have hr₂ := mul_le_mul_of_nonneg_right (show C ≤ C' by linarith only [hc,hC,hC']) hr
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [hl,hs,(abs_le.mp h₂).1]
  · linarith only [hu,hs,(abs_le.mp h₂).2,hc,hC,hC']
  · linarith only [abs_sub_abs_le_abs_sub (entries B).a (entries A).a,h₁,he,ha,hr₂]
  · linarith only [(abs_le.mp h₃).1,hl',he,hr₁]
  · linarith only [(abs_le.mp h₃).2,hu',he,hr₂]

end Gsqg.Plane.RealStrip.GeneralMatrixMoved
