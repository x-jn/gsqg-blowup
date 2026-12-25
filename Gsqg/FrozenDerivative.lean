module

public import Gsqg.FrozenKernel

@[expose] public section

/-!
# Vertical derivatives in Lemma (fr:kernels)

The subtraction in R gains one power of t at the short-time endpoint.
This allows differentiation and continuity even at v = 0. The raw kernel
only uses this calculation away from the diagonal.
-/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Real Topology ContDiff

namespace Gsqg.FrozenKernel

variable {α κ t v : ℝ}

def flux (α : ℝ) (W : ℝ → ℝ) (v t : ℝ) := t ^ (s α - 1 - 1) * W t * D v t

def slope (α : ℝ) (W : ℝ → ℝ) (v : ℝ) :=
  A α * (v/2) * ∫ t in Ioi 0, flux α W v t

private theorem correction_deriv (ht : 0 < t) (α v : ℝ) (W : ℝ → ℝ) :
    HasDerivAt (fun u => correction α u t * W t) (v/2 * flux α W v t) v := by
  have hd := (((((hasDerivAt_id' v).pow 2).div_const 4).div_const t).neg.exp)
  have he := ((hd.const_sub 1).const_mul (t ^ (s α - 1))).mul_const (W t)
  unfold correction flux D
  convert he using 1
  rw [Real.rpow_sub_one ht.ne' (s α - 1)]
  norm_num
  ring

private theorem differentiate {W B : ℝ → ℝ} {J : Set ℝ} {L : ℝ}
    (hJ : J ∈ 𝓝 v) (hW : Measurable W)
    (hi : IntegrableOn (fun t => correction α v t * W t) (Ioi 0))
    (hb : IntegrableOn B (Ioi 0))
    (hu : ∀ u ∈ J, |u| ≤ L)
    (hd : ∀ t, 0 < t → ∀ u ∈ J, |flux α W u t| ≤ B t) :
    HasDerivAt (fun u => A α * ∫ t in Ioi 0, correction α u t * W t)
      (slope α W v) v := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u t => correction α u t * W t) (F' := fun u t => u/2 * flux α W u t)
    (bound := fun t => L/2 * B t) hJ
    (Eventually.of_forall fun u => by unfold correction D; fun_prop) hi
    (by unfold flux D; fun_prop)
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ u ∈ J,
      ‖u/2 * flux α W u t‖ ≤ L/2 * B t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht u hj
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (div_le_div_of_nonneg_right (hu u hj) (by norm_num)) (hd t ht u hj)
      (abs_nonneg _) (div_nonneg ((abs_nonneg _).trans (hu u hj)) (by norm_num))
  have he := (h hbound (hb.integrable.const_mul (L/2)) (by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht u _
    exact correction_deriv ht _ _ _)).2.const_mul (A α)
  rw [integral_const_mul, ← mul_assoc] at he
  exact he

theorem flux_int (hα : 0 < α) (hv : 0 < v) (κ : ℝ) :
    IntegrableOn (flux α (F κ) v) (Ioi 0) := by
  have hi := (HeatKernel.inverted_laplace (show 0 < 1-s α by linarith [s_lt hα])
    (show 0 < v^2/4 by positivity)).1
  rw [show -(1-s α)-1 = s α - 1 - 1 by ring] at hi
  refine hi.mono' (by unfold flux F D; fun_prop) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  have hp := rpow_nonneg (le_of_lt ht) (s α - 1 - 1)
  unfold flux
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hp (F_pos _ _).le) (D_pos _ _).le)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp (F_le_one ht _)) (D_pos _ _).le

theorem G_deriv (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ κ) (hv : 0 < v) :
    HasDerivAt (G α κ) (-slope α (F κ) v) v := by
  have h := differentiate (Ioo_mem_nhds (show v/2 < v by linarith)
    (show v < v+1 by linarith)) (by unfold F; fun_prop : Measurable (F κ))
    (correction_mul_int hα h1 κ v) (flux_int hα (half_pos hv) κ)
    (L := v+1) (fun u hu => by rw [abs_of_pos ((half_pos hv).trans hu.1)]; exact hu.2.le)
  have hd : ∀ t, 0 < t → ∀ u ∈ Ioo (v/2) (v+1),
      |flux α (F κ) u t| ≤ flux α (F κ) (v/2) t := by
    intro t ht u hu
    have hp := mul_nonneg (rpow_nonneg ht.le (s α - 1 - 1)) (F_pos κ t).le
    unfold flux
    rw [abs_of_nonneg (mul_nonneg hp (D_pos _ _).le)]
    exact mul_le_mul_of_nonneg_left ((D_strictAntiOn ht).antitoneOn
      (mem_Ici.mpr (half_pos hv).le) (mem_Ici.mpr ((half_pos hv).trans hu.1).le) hu.1.le) hp
  have he := (h hd).const_sub (G α κ 0)
  simp_rw [← G_drop h1 hk, sub_sub_cancel] at he
  exact he

theorem G_slope (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ κ) (hv : 0 < v) :
    -deriv (G α κ) v = slope α (F κ) v := by rw [(G_deriv hα h1 hk hv).deriv, neg_neg]

theorem G_slope_pos (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ κ) (hv : 0 < v) :
    0 < -deriv (G α κ) v := by
  rw [G_slope hα h1 hk hv]
  refine mul_pos (mul_pos (A_pos h1) (half_pos hv))
    (positive (flux_int hα hv κ) (fun t ht => ?_))
  exact mul_pos (mul_pos (rpow_pos_of_pos ht _) (F_pos _ _)) (D_pos _ _)

theorem G_slope_antitone (hα : 0 < α) (h1 : α < 1) (hv : 0 < v) :
    AntitoneOn (fun κ => -deriv (G α κ) v) (Ici 0) := by
  intro i hi j hj hij
  dsimp only
  rw [G_slope hα h1 hi hv, G_slope hα h1 hj hv, slope, slope]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (A_pos h1) (half_pos hv)).le
  refine setIntegral_mono_on (flux_int hα hv j) (flux_int hα hv i) measurableSet_Ioi ?_
  intro t ht
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((F_strictAntiOn ht).antitoneOn hi hj hij) (rpow_nonneg (le_of_lt ht) _)) (D_pos _ _).le

theorem G_slope_zero (hα : 0 < α) (h1 : α < 1) (hv : 0 < v) :
    -deriv (G α 0) v = (1-α) * C α * v ^ (-α) := by
  have he : G α 0 =ᶠ[𝓝 v] fun y => -C α * y ^ (1-α) := by
    filter_upwards [Ioi_mem_nhds hv] with y hy
    rw [G_zero_mode hα h1 y, abs_of_pos hy]
  have hd := ((hasDerivAt_id' v).rpow_const (p := 1-α) (.inl hv.ne')).const_mul (-C α)
  rw [he.deriv_eq, hd.deriv, show 1-α-1 = -α by ring]
  ring

/-- The short-time cancellation responsible for the C¹ remainder. -/
def loss (κ t : ℝ) := 1 - F κ t

theorem loss_nonneg (ht : 0 < t) (κ : ℝ) : 0 ≤ loss κ t :=
  sub_nonneg.mpr (F_le_one ht κ)

theorem loss_pos (ht : 0 < t) (hk : 0 < κ) : 0 < loss κ t :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))

theorem loss_bound (_ht : 0 < t) (κ : ℝ) : loss κ t ≤ min 1 (κ^2*t) := by
  unfold loss F
  exact le_min (sub_le_self _ (exp_pos _).le) (by linarith [add_one_le_exp (-(κ^2*t))])

theorem R_integral (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ κ) (v : ℝ) :
    IntegrableOn (fun t => correction α v t * loss κ t) (Ioi 0) ∧
    R α κ v = -(A α * ∫ t in Ioi 0, correction α v t * loss κ t) := by
  simp_rw [loss, mul_sub, mul_one]
  refine ⟨(correction_int hα h1 v).sub (correction_mul_int hα h1 κ v), ?_⟩
  rw [integral_sub (correction_int hα h1 v) (correction_mul_int hα h1 κ v), mul_sub,
    ← G_drop h1 hk, R, G, ite_eq_left rfl]
  ring

theorem loss_int (hα : 0 < α) (h1 : α < 1) (κ : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (s α - 1 - 1) * loss κ t) (Ioi 0) := by
  have hm : Measurable (fun t : ℝ => t ^ (s α - 1 - 1) * loss κ t) := by
    unfold loss F
    fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1), integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun t : ℝ => t ^ (s α - 1)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo,
        intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      linarith [s_pos h1]
    refine (hi.mul_const (κ^2)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    have hp := rpow_nonneg ht.1.le (s α - 1 - 1)
    rw [Real.norm_of_nonneg (mul_nonneg hp (loss_nonneg ht.1 _))]
    refine (mul_le_mul_of_nonneg_left ((loss_bound ht.1 κ).trans (min_le_right _ _))
      hp).trans_eq ?_
    rw [Real.rpow_sub_one ht.1.ne' (s α - 1)]
    field_simp [ht.1.ne']
  · have hi := integrableOn_Ioi_rpow_of_lt
      (show s α - 1 - 1 < -1 by linarith [s_lt hα]) zero_lt_one
    refine hi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    have hp := rpow_nonneg ht'.le (s α - 1 - 1)
    rw [Real.norm_of_nonneg (mul_nonneg hp (loss_nonneg ht' _))]
    exact mul_le_of_le_one_right hp ((loss_bound ht' κ).trans (min_le_left _ _))

theorem flux_loss_bound (ht : 0 < t) (α κ v : ℝ) :
    |flux α (loss κ) v t| ≤ t ^ (s α - 1 - 1) * loss κ t := by
  have hp := mul_nonneg (rpow_nonneg ht.le (s α - 1 - 1)) (loss_nonneg ht κ)
  rw [flux, abs_of_nonneg (mul_nonneg hp (D_pos _ _).le)]
  exact mul_le_of_le_one_right hp (D_le_one ht _)

theorem flux_loss_int (hα : 0 < α) (h1 : α < 1) (κ v : ℝ) :
    IntegrableOn (flux α (loss κ) v) (Ioi 0) := by
  refine (loss_int hα h1 κ).mono' (by unfold flux loss F D; fun_prop) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs]
  exact flux_loss_bound ht _ _ _

theorem R_deriv (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ κ) (v : ℝ) :
    HasDerivAt (R α κ) (-slope α (loss κ) v) v := by
  have he := differentiate (Ioo_mem_nhds (show v-1 < v by linarith)
    (show v < v+1 by linarith)) (by unfold loss F; fun_prop : Measurable (loss κ))
    (R_integral hα h1 hk v).1 (loss_int hα h1 κ)
    (L := |v|+1) (fun u hu => abs_le.mpr ⟨by linarith [hu.1, neg_le_abs v],
      by linarith [hu.2, le_abs_self v]⟩) (fun t ht u _ => flux_loss_bound ht α κ u)
  rw [show R α κ = fun u => -(A α * ∫ t in Ioi 0, correction α u t * loss κ t)
    from funext fun u => (R_integral hα h1 hk u).2]
  exact he.neg

theorem R_C1 (hα : 0 < α) (h1 : α < 1) (hk : 0 < κ) :
    ContDiff ℝ 1 (R α κ) := by
  have he : deriv (R α κ) = fun v => -slope α (loss κ) v :=
    funext fun v => (R_deriv hα h1 hk.le v).deriv
  rw [contDiff_one_iff_deriv, he]
  refine ⟨fun v => (R_deriv hα h1 hk.le v).differentiableAt, ?_⟩
  unfold slope
  apply Continuous.neg
  apply Continuous.mul (continuous_const.mul (continuous_id.div_const 2))
  apply continuous_of_dominated _ _ (loss_int hα h1 κ).integrable
  · exact Eventually.of_forall (fun t => by
      unfold flux D
      by_cases ht : t = 0
      · simp [ht]; exact continuous_const
      fun_prop)
  · intro v
    unfold flux loss D F
    fun_prop
  · intro v
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact flux_loss_bound ht _ _ _

theorem R_slope (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ κ) (v : ℝ) :
    -deriv (R α κ) v = slope α (loss κ) v := by
  rw [(R_deriv hα h1 hk v).deriv, neg_neg]

theorem R_slope_pos (hα : 0 < α) (h1 : α < 1) (hk : 0 < κ) (hv : 0 < v) :
    0 < -deriv (R α κ) v := by
  rw [R_slope hα h1 hk.le v]
  refine mul_pos (mul_pos (A_pos h1) (half_pos hv))
    (positive (flux_loss_int hα h1 κ v) (fun t ht => ?_))
  exact mul_pos (mul_pos (rpow_pos_of_pos ht _) (loss_pos ht hk)) (D_pos _ _)

theorem R_slope_mono (hα : 0 < α) (h1 : α < 1) (hv : 0 ≤ v) :
    MonotoneOn (fun κ => -deriv (R α κ) v) (Ici 0) := by
  intro i hi j hj hij
  dsimp only
  rw [R_slope hα h1 hi v, R_slope hα h1 hj v, slope, slope]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (A_pos h1).le (div_nonneg hv (by norm_num)))
  refine setIntegral_mono_on (flux_loss_int hα h1 i v) (flux_loss_int hα h1 j v)
    measurableSet_Ioi ?_
  intro t ht
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left ((F_strictAntiOn ht).antitoneOn hi hj hij) 1)
    (rpow_nonneg (le_of_lt ht) _)) (D_pos _ _).le

theorem R_slope_le_zero_mode (hα : 0 < α) (h1 : α < 1) (hk : 0 ≤ κ) (hv : 0 < v) :
    -deriv (R α κ) v ≤ (1-α) * C α * v ^ (-α) := by
  rw [← G_slope_zero hα h1 hv, G_slope hα h1 le_rfl hv, R_slope hα h1 hk v, slope, slope]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (A_pos h1) (half_pos hv)).le
  refine setIntegral_mono_on (flux_loss_int hα h1 κ v) (flux_int hα hv 0) measurableSet_Ioi ?_
  intro t ht
  have h : loss κ t ≤ F 0 t := by rw [F_zero]; exact sub_le_self _ (F_pos _ _).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (rpow_nonneg (le_of_lt ht) _)) (D_pos _ _).le


/-- Change of heat time t = r/κ², valid also for the frequency derivative. -/
theorem rescale (hk : 0 < κ) (p v : ℝ) (W : ℝ → ℝ) :
    (∫ t : ℝ in Ioi 0, t ^ (p-1) * W (κ^2*t) * D v t) =
      κ ^ (-2*p) * ∫ t : ℝ in Ioi 0, t ^ (p-1) * W t * D (κ*v) t := by
  have hp := inv_pos.mpr (sq_pos_of_pos hk)
  have h := integral_comp_mul_left_Ioi'
    (fun t : ℝ => t ^ (p-1) * W (κ^2*t) * D v t) 0 hp
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at h
  rw [← h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hD : D v ((κ^2)⁻¹*t) = D (κ*v) t := by
    unfold D
    have ht' : 0 < t := ht
    congr 2
    field_simp
  have he : (κ^2)⁻¹ * ((κ^2)⁻¹ * t) ^ (p-1) = κ ^ (-2*p) * t ^ (p-1) := by
    rw [mul_rpow hp.le (le_of_lt ht), ← mul_assoc, mul_comm (κ^2)⁻¹, ← rpow_add_one hp.ne',
      sub_add_cancel, ← rpow_neg_eq_inv_rpow, ← rpow_natCast_mul hk.le, Nat.cast_ofNat,
      show 2 * -p = -2*p by ring]
  rw [hD, mul_inv_cancel_left₀ (sq_pos_of_pos hk).ne', ← mul_assoc, ← mul_assoc, he]
  ring

def remainderConstant (α r : ℝ) := A α / 2 * ∫ t in Ioi 0, flux α (loss 1) r t

theorem remainderConstant_pos (hα : 0 < α) (h1 : α < 1) (r : ℝ) :
    0 < remainderConstant α r := by
  refine mul_pos (half_pos (A_pos h1))
    (positive (flux_loss_int hα h1 1 r) fun t ht => ?_)
  exact mul_pos (mul_pos (rpow_pos_of_pos ht _) (loss_pos ht zero_lt_one)) (D_pos _ _)

theorem remainderConstant_antitone (hα : 0 < α) (h1 : α < 1) :
    AntitoneOn (remainderConstant α) (Ici 0) := by
  intro i hi j hj hij
  apply mul_le_mul_of_nonneg_left _ (half_pos (A_pos h1)).le
  refine setIntegral_mono_on (flux_loss_int hα h1 1 j) (flux_loss_int hα h1 1 i)
    measurableSet_Ioi ?_
  intro t ht
  exact mul_le_mul_of_nonneg_left ((D_strictAntiOn ht).antitoneOn hi hj hij)
    (mul_nonneg (rpow_nonneg (le_of_lt ht) _) (loss_nonneg ht 1))

theorem R_scaled (hα : 0 < α) (h1 : α < 1) (hk : 0 < κ) (v : ℝ) :
    -deriv (R α κ) v = remainderConstant α (κ*v) * κ ^ (1+α) * v := by
  rw [R_slope hα h1 hk.le v, slope, remainderConstant]
  have he := rescale hk (s α - 1) v (fun u => 1 - exp (-u))
  rw [show -2 * (s α - 1) = 1+α by unfold s; ring] at he
  simp only [flux, loss, F, one_pow, one_mul]
  rw [he]
  ring

theorem R_upper (hα : 0 < α) (h1 : α < 1) (hk : 0 < κ) (hv : 0 ≤ v) :
    -deriv (R α κ) v ≤ remainderConstant α 0 * κ ^ (1+α) * v := by
  rw [R_scaled hα h1 hk]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (remainderConstant_antitone hα h1
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr (mul_nonneg hk.le hv)) (mul_nonneg hk.le hv))
    (rpow_nonneg hk.le _)) hv

theorem R_lower (hα : 0 < α) (h1 : α < 1) (hk : 0 < κ) (hv : 0 ≤ v)
    (hr : κ*v ≤ 3) :
    remainderConstant α 3 * κ ^ (1+α) * v ≤ -deriv (R α κ) v := by
  rw [R_scaled hα h1 hk]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (remainderConstant_antitone hα h1
    (mem_Ici.mpr (mul_nonneg hk.le hv)) (mem_Ici.mpr (by norm_num)) hr)
    (rpow_nonneg hk.le _)) hv

/-- Both estimates on [0,3], including the saturation used in (fr:elem). -/
theorem R_bounds (hα : 0 < α) (h1 : α < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ κ v : ℝ, 0 < κ → 0 ≤ v → v ≤ 3 →
      c * min 1 (κ ^ (1+α)) * v ≤ -deriv (R α κ) v ∧
      -deriv (R α κ) v ≤ C * κ ^ (1+α) * v := by
  have hc := remainderConstant_pos hα h1 3
  refine ⟨_, _, hc, remainderConstant_pos hα h1 0, fun k v hk hv hv' =>
    ⟨?_, R_upper hα h1 hk hv⟩⟩
  rcases le_total k 1 with h|h
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le)
      hv).trans (R_lower hα h1 hk hv ((mul_le_of_le_one_left hv h).trans hv'))
  · have hl := R_lower hα h1 zero_lt_one hv (by simpa using hv')
    rw [one_rpow] at hl
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le)
      hv).trans (hl.trans (R_slope_mono hα h1 hv (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hk.le) h))

end Gsqg.FrozenKernel
