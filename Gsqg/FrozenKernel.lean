module

public import Gsqg.HeatKernel
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Horizontal kernels for the frozen linearisation

The frequency is angular. At frequency zero the constant is subtracted
*inside* the time integral. In particular, differences at frequency zero
are ordinary absolutely convergent integrals, including on the diagonal.
This file treats (fr:G) and Lemma (fr:kernels).
-/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Real Topology

namespace Gsqg.FrozenKernel

variable {α κ t v w : ℝ}

def s (α : ℝ) := (1-α)/2

def A (α : ℝ) := (2 * √π * Gamma (1-α/2))⁻¹

def g (α : ℝ) := A α * Gamma (s α)

def F (κ t : ℝ) := exp (-(κ^2*t))

def D (v t : ℝ) := exp (-(v^2/4/t))

def density (α κ v t : ℝ) := t ^ (s α - 1) * F κ t * D v t

def correction (α v t : ℝ) := t ^ (s α - 1) * (1-D v t)

def C (α : ℝ) := A α * ∫ t in Ioi 0, correction α 1 t

/-- The renormalised zero mode has value zero at the origin. -/
def G (α κ v : ℝ) := if κ = 0 then -A α * ∫ t in Ioi 0, correction α v t
  else A α * ∫ t in Ioi 0, density α κ v t

def R (α κ v : ℝ) := G α 0 v - G α κ v + G α κ 0

theorem s_pos (h1 : α < 1) : 0 < s α := by unfold s; linarith

theorem s_lt (hα : 0 < α) : s α < 1 := by unfold s; linarith

theorem A_pos (h1 : α < 1) : 0 < A α := by
  have : 0 < 1-α/2 := by linarith
  unfold A
  positivity

theorem g_pos (h1 : α < 1) : 0 < g α :=
  mul_pos (A_pos h1) (Gamma_pos_of_pos (s_pos h1))

theorem D_pos (v t : ℝ) : 0 < D v t := exp_pos _

theorem F_pos (κ t : ℝ) : 0 < F κ t := exp_pos _

@[simp] theorem D_zero (t : ℝ) : D 0 t = 1 := by simp [D]

@[simp] theorem F_zero (t : ℝ) : F 0 t = 1 := by simp [F]

theorem D_le_one (ht : 0 < t) (v : ℝ) : D v t ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem F_le_one (ht : 0 < t) (κ : ℝ) : F κ t ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem D_strictAntiOn (ht : 0 < t) : StrictAntiOn (fun v => D v t) (Ici 0) := by
  intro v hv w _ h
  exact exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right
    (div_lt_div_of_pos_right (sq_lt_sq' (by linarith [show 0 ≤ v from hv]) h) (by norm_num)) ht))

theorem F_strictAntiOn (ht : 0 < t) : StrictAntiOn (fun κ => F κ t) (Ici 0) := by
  intro i hi j _ h
  exact exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right
    (sq_lt_sq' (by linarith [show 0 ≤ i from hi]) h) ht))

theorem positive {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hp : ∀ t, 0 < t → 0 < f t) : 0 < ∫ t in Ioi 0, f t := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht using (hp t ht).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn hi,
    inter_eq_self_of_subset_right (show Ioi 0 ⊆ Function.support f from
      fun t ht => (hp t ht).ne')]
  exact isOpen_Ioi.measure_pos volume nonempty_Ioi

theorem density_pos (ht : 0 < t) (α κ v : ℝ) : 0 < density α κ v t :=
  mul_pos (mul_pos (rpow_pos_of_pos ht _) (F_pos _ _)) (D_pos _ _)

theorem density_int (h1 : α < 1) (hk : 0 < κ) (v : ℝ) :
    IntegrableOn (density α κ v) (Ioi 0) := by
  refine (HeatKernel.laplace (s_pos h1) (sq_pos_of_pos hk)).1.mono'
    (by unfold density D F; fun_prop) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (density_pos ht _ _ _).le]
  exact mul_le_of_le_one_right (mul_nonneg (rpow_nonneg (le_of_lt ht) _) (F_pos _ _).le)
    (D_le_one ht _)

theorem correction_int (hα : 0 < α) (h1 : α < 1) (v : ℝ) :
    IntegrableOn (correction α v) (Ioi 0) := by
  have hm : Measurable (correction α v) := by unfold correction D; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1), integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun t : ℝ => t ^ (s α - 1)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo,
        intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      linarith [s_pos h1]
    refine hi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    have hp := rpow_nonneg ht.1.le (s α - 1)
    rw [correction, Real.norm_of_nonneg (mul_nonneg hp (sub_nonneg.mpr (D_le_one ht.1 _)))]
    exact mul_le_of_le_one_right hp (sub_le_self _ (D_pos _ _).le)
  · have hi := integrableOn_Ioi_rpow_of_lt
      (show s α - 1 - 1 < -1 by linarith [s_lt hα]) zero_lt_one
    refine (hi.mul_const (v^2/4)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    have hp := rpow_nonneg ht'.le (s α - 1)
    rw [correction, Real.norm_of_nonneg (mul_nonneg hp (sub_nonneg.mpr (D_le_one ht' _)))]
    refine (mul_le_mul_of_nonneg_left (show 1-D v t ≤ v^2/4/t by
      unfold D; linarith [add_one_le_exp (-(v^2/4/t))]) hp).trans_eq ?_
    rw [rpow_sub_one ht'.ne' (s α - 1)]
    ring

theorem C_pos (hα : 0 < α) (h1 : α < 1) : 0 < C α := by
  refine mul_pos (A_pos h1) (positive (correction_int hα h1 1) (fun t ht =>
    mul_pos (rpow_pos_of_pos ht _) (sub_pos.mpr ?_)))
  exact exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))

theorem G_eq (hk : 0 < κ) (α v : ℝ) :
    G α κ v = A α * ∫ t in Ioi 0, density α κ v t := ite_eq_right hk.ne'

theorem G_pos (h1 : α < 1) (hk : 0 < κ) (v : ℝ) : 0 < G α κ v := by
  rw [G_eq hk]
  exact mul_pos (A_pos h1) (positive (density_int h1 hk v) fun _ ht => density_pos ht _ _ _)

theorem G_even (α κ v : ℝ) : G α κ (-v) = G α κ v := by
  simp only [G, density, correction, D, neg_sq]

theorem R_even (α κ v : ℝ) : R α κ (-v) = R α κ v := by simp only [R, G_even]

@[simp] theorem G_origin (α : ℝ) : G α 0 0 = 0 := by simp [G, correction]

theorem G_zero (h1 : α < 1) (hk : 0 < κ) : G α κ 0 = g α * κ ^ (α-1) := by
  rw [G_eq hk]
  simp only [density, D_zero, mul_one, F]
  rw [(HeatKernel.laplace (s_pos h1) (sq_pos_of_pos hk)).2,
    ← Real.rpow_natCast_mul hk.le, Nat.cast_ofNat,
    show 2 * -(s α) = α - 1 by unfold s; ring, g]
  ring

theorem G_zero_mode (hα : 0 < α) (h1 : α < 1) (v : ℝ) :
    G α 0 v = -C α * |v| ^ (1-α) := by
  have _ := C_pos hα h1
  rcases eq_or_ne v 0 with rfl|hv
  · rw [G_origin, abs_zero, zero_rpow (by linarith), mul_zero]
  have hv' := sq_pos_of_ne_zero hv
  have h : (∫ t in Ioi 0, correction α v t) = |v| ^ (1-α) * ∫ t in Ioi 0, correction α 1 t := by
    have hs := integral_comp_mul_left_Ioi' (correction α v) 0 hv'
    rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hs
    rw [← hs, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hD : D v (v^2*t) = D 1 t := by
      unfold D
      have ht' : 0 < t := ht
      congr 2
      field_simp
    rw [correction, correction, hD, Real.mul_rpow hv'.le (le_of_lt ht),
      ← mul_assoc, ← mul_assoc, mul_comm (v ^ 2), ← Real.rpow_add_one hv'.ne', sub_add_cancel,
      ← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _), Nat.cast_ofNat,
      show 2 * s α = 1-α by unfold s; ring, mul_assoc]
  rw [G, ite_eq_left rfl, h, C]
  ring

theorem correction_nonneg (ht : 0 < t) (α v : ℝ) : 0 ≤ correction α v t :=
  mul_nonneg (rpow_nonneg ht.le _) (sub_nonneg.mpr (D_le_one ht _))

theorem correction_mul_int (hα : 0 < α) (h1 : α < 1) (κ v : ℝ) :
    IntegrableOn (fun t => correction α v t * F κ t) (Ioi 0) := by
  refine (correction_int hα h1 v).mono' (by unfold correction F D; fun_prop) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  have hc := correction_nonneg ht α v
  rw [Real.norm_of_nonneg (mul_nonneg hc (F_pos _ _).le)]
  exact mul_le_of_le_one_right hc (F_le_one ht _)

/-- A common absolutely convergent formula for increments, also at κ = 0. -/
theorem G_drop (h1 : α < 1) (hk : 0 ≤ κ) (v : ℝ) :
    G α κ 0 - G α κ v = A α * ∫ t in Ioi 0, correction α v t * F κ t := by
  rcases hk.eq_or_lt with rfl|hk
  · rw [G_origin, G, ite_eq_left rfl]
    simp
  rw [G_eq hk, G_eq hk, ← mul_sub, ← integral_sub (density_int h1 hk 0) (density_int h1 hk v)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [density, density, correction, D_zero]
  ring

theorem G_diff (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ κ) (v w : ℝ) :
    G α κ v - G α κ w =
      A α * ∫ t in Ioi 0, (correction α w t - correction α v t) * F κ t := by
  simp_rw [sub_mul]
  rw [integral_sub (correction_mul_int hα h1 κ w) (correction_mul_int hα h1 κ v), mul_sub,
    ← G_drop h1 hk, ← G_drop h1 hk]
  ring

theorem G_strictAntiOn (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ κ) :
    StrictAntiOn (G α κ) (Ici 0) := by
  intro v hv w hw h
  rw [← sub_pos, G_diff hα h1 hk]
  apply mul_pos (A_pos h1)
  apply positive
  · simp_rw [sub_mul]
    exact (correction_mul_int hα h1 κ w).sub (correction_mul_int hα h1 κ v)
  intro t ht
  apply mul_pos _ (F_pos _ _)
  rw [correction, correction, ← mul_sub]
  exact mul_pos (rpow_pos_of_pos ht _) (sub_pos.mpr
    (sub_lt_sub_left ((D_strictAntiOn ht) hv hw h) 1))

theorem G_antitoneOn (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ κ) :
    AntitoneOn (G α κ) (Ici 0) := (G_strictAntiOn hα h1 hk).antitoneOn

theorem G_diff_antitone (hα : 0 < α) (h1 : α < 1) (hv : 0 ≤ v) (hvw : v ≤ w) :
    AntitoneOn (fun κ ↦ G α κ v - G α κ w) (Ici 0) := by
  intro i hi j hj hij
  dsimp only
  rw [G_diff hα h1 hi, G_diff hα h1 hj]
  apply mul_le_mul_of_nonneg_left _ (A_pos h1).le
  apply setIntegral_mono_on _ _ measurableSet_Ioi
  · intro t ht
    apply mul_le_mul_of_nonneg_left ((F_strictAntiOn ht).antitoneOn hi hj hij)
    rw [correction, correction, ← mul_sub]
    exact mul_nonneg (rpow_nonneg (le_of_lt ht) _) (sub_nonneg.mpr
      (sub_le_sub_left ((D_strictAntiOn ht).antitoneOn hv (hv.trans hvw) hvw) 1))
  · simp_rw [sub_mul]
    exact (correction_mul_int hα h1 j w).sub (correction_mul_int hα h1 j v)
  · simp_rw [sub_mul]
    exact (correction_mul_int hα h1 i w).sub (correction_mul_int hα h1 i v)

theorem G_abs (α κ v : ℝ) : G α κ |v| = G α κ v := by
  rcases le_total 0 v with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, G_even]

theorem G_holder (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ κ) (v w : ℝ) :
    |G α κ v - G α κ w| ≤ C α * |v-w| ^ (1-α) := by
  suffices h : ∀ a b : ℝ, |a| ≤ |b| →
      |G α κ a - G α κ b| ≤ C α * |a-b| ^ (1-α) by
    rcases le_total |v| |w| with h'|h'
    · exact h v w h'
    · rw [abs_sub_comm, abs_sub_comm v w]
      exact h w v h'
  intro a b hab
  rw [← G_abs α κ a, ← G_abs α κ b,
    abs_of_nonneg (sub_nonneg.mpr (G_antitoneOn hα h1 hk (mem_Ici.mpr (abs_nonneg a)) (mem_Ici.mpr (abs_nonneg b)) hab))]
  refine (G_diff_antitone hα h1 (abs_nonneg a) hab (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hk) hk).trans ?_
  dsimp only
  rw [G_zero_mode hα h1, G_zero_mode hα h1, abs_abs, abs_abs, neg_mul, neg_mul,
    neg_sub_neg, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (C_pos hα h1).le
  apply sub_le_iff_le_add.mpr
  refine (rpow_le_rpow (abs_nonneg b) ?_ (by linarith : 0 ≤ 1-α)).trans
    (rpow_add_le_add_rpow (abs_nonneg (a-b)) (abs_nonneg a) (by linarith) (by linarith))
  linarith [abs_sub_abs_le_abs_sub b a, abs_sub_comm a b]

theorem G_continuous (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ κ) : Continuous (G α κ) := by
  rw [continuous_iff_continuousAt]
  intro v
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have H : Continuous (fun x : ℝ => C α * |x-v| ^ (1-α)) :=
    continuous_const.mul ((continuous_id.sub continuous_const).abs.rpow_const
      (fun _ => Or.inr (by linarith)))
  have ht := H.tendsto v
  simp only [sub_self, abs_zero, zero_rpow (show 1-α ≠ 0 by linarith), mul_zero] at ht
  exact squeeze_zero (fun x => norm_nonneg _) (fun x => by
    rw [Real.norm_eq_abs]; exact G_holder hα h1 hk x v) ht

theorem G_high (hα : 0 < α) (h1 : α < 1) (hk : 0 < κ) (v : ℝ) :
    |G α κ v| ≤ g α * κ ^ (α-1) := by
  rw [abs_of_pos (G_pos h1 hk _), ← G_zero h1 hk, ← G_abs α κ v]
  exact G_antitoneOn hα h1 hk.le (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr (abs_nonneg v)) (abs_nonneg v)

theorem G_frequency_strictAntiOn (h1 : α < 1) (v : ℝ) :
    StrictAntiOn (fun κ => G α κ v) (Ioi 0) := by
  intro i hi j hj h
  dsimp only
  rw [G_eq hj, G_eq hi, ← sub_pos, ← mul_sub, ← integral_sub (density_int h1 hi v)
    (density_int h1 hj v)]
  apply mul_pos (A_pos h1)
  refine positive ((density_int h1 hi v).sub (density_int h1 hj v)) fun t ht => ?_
  exact sub_pos.mpr (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left ((F_strictAntiOn ht) (mem_Ici.mpr (le_of_lt hi)) (mem_Ici.mpr (le_of_lt hj)) h)
      (rpow_pos_of_pos ht _)) (D_pos _ _))

end Gsqg.FrozenKernel
