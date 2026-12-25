module

public import Gsqg.HeatRegularity

@[expose] public section

/-!
# The scalar periodic potential on the central cell

In Lemma 6.2(a) the short-time potential is defined with the sum over
images inside the time integral. Away from the pole this sum is absolutely
integrable in time. Splitting off the central image leaves a smooth function
on an open neighborhood of the closed period cell.
-/

noncomputable section
open Set MeasureTheory Filter Real Metric
open scoped Real Topology ContDiff
namespace Gsqg.HeatPotentialBound
open HeatKernel HeatGradient HeatRegularity HeatPotential

variable {α : ℝ} {z : Point}

public abbrev μ := volume.restrict (Ioc (0:ℝ) 1)

theorem cell_box (hz : z ∈ cell) : z ∈ box := by
  have h : ‖z‖ ≤ π := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (abs_le.mpr ⟨hz.1.1,hz.2.1⟩) (abs_le.mpr ⟨hz.1.2,hz.2.2⟩)
  exact box_mem (by linarith [pi_pos])

def translated (α : ℝ) (j : Mode) (z : Point) : ℝ :=
  if j = 0 then 0 else radial (α/2) (z+lattice j)

def majorant (n : ℕ) (j : Mode) : ℝ :=
  ((2:ℝ)^n * factor (2+n) * ((π/12)^4 * (π/12)^n)⁻¹) * (1 / Decay.weight j ^ 4)

theorem majorant_summable (n : ℕ) : Summable (majorant n) :=
  Decay.summable_plane.mul_left _

theorem majorant_nonneg (n : ℕ) (j : Mode) : 0 ≤ majorant n j := by
  have hf := factor_pos (show (0:ℝ) < 2+n by positivity)
  unfold majorant
  positivity

lemma power_bound (hz : z ∈ box) {j : Mode} (hj : j ≠ 0) (n : ℕ) :
    Kernel.radius (z+lattice j) ^ (-2*2-(n:ℝ)) ≤
      ((π/12)^4 * (π/12)^n)⁻¹ * (1 / Decay.weight j ^ 4) := by
  have hr := Kernel.radius_pos (image_ne hz hj)
  have hw := Decay.weight_pos j
  have hl := image_lower hz hj
  have hd : π/12 ≤ Kernel.radius (z+lattice j) :=
    (le_mul_of_one_le_right (by positivity) (Decay.one_le_weight _)).trans hl
  rw [show -2*2-(n:ℝ) = -(↑(4+n:ℕ) : ℝ) by push_cast; ring,Real.rpow_neg hr.le,
    Real.rpow_natCast,pow_add]
  refine (inv_anti₀ (by positivity) (mul_le_mul
    (pow_le_pow_left₀ (show 0 ≤ π/12 * Decay.weight j by positivity) hl 4)
    (pow_le_pow_left₀ (by positivity) hd n) (by positivity) (by positivity))).trans_eq ?_
  rw [mul_pow]
  ring

theorem translated_smooth (ha : 0 < α) (j : Mode) :
    ContDiffOn ℝ ∞ (translated α j) box := by
  unfold translated
  by_cases hj : j = 0
  · simp only [hj,ite_true]
    exact contDiffOn_const
  simp only [hj,ite_false]
  exact (radial_smooth (half_pos ha)).comp (contDiffOn_id.add contDiffOn_const)
    (fun _ hz => image_ne hz hj)

theorem translated_bound (ha : 0 < α) (h1 : α < 1)
    (n : ℕ) (j : Mode) (z : Point) (hz : z ∈ box) :
    ‖iteratedFDeriv ℝ n (translated α j) z‖ ≤ majorant n j := by
  by_cases hj : j = 0
  · have he : translated α j = fun _ => 0 := by funext y; simp [translated,hj]
    rw [he]
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero,norm_zero]; exact majorant_nonneg _ _
    | succ n => rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; exact majorant_nonneg _ _
  have he : translated α j = fun y => radial (α/2) (y+lattice j) := by
    funext y
    simp [translated,hj]
  rw [he,iteratedFDeriv_comp_add_right]
  have hf := factor_pos (show (0:ℝ) < 2+n by positivity)
  refine (radial_bound (half_pos ha) (show α/2 ≤ 2 by linarith)
    (image_ne hz hj) n).trans ?_
  rw [major,majorant,mul_assoc _ ((π/12)^4 * (π/12)^n)⁻¹]
  exact mul_le_mul_of_nonneg_left (power_bound hz hj n) (by positivity)

def others (α : ℝ) (z : Point) : ℝ := ∑' j, translated α j z

theorem others_smooth (ha : 0 < α) (h1 : α < 1) :
    ContDiffOn ℝ ∞ (others α) box :=
  local_series_smooth isOpen_ball (convex_ball _ _).isPreconnected (translated_smooth ha)
    majorant_summable (translated_bound ha h1)

theorem image_sum (ha : 0 < α) (h1 : α < 1) (hz : z ∈ box) :
    HasSum (fun j => radial (α/2) (z+lattice j)) (radial (α/2) z + others α z) := by
  have hs : Summable (fun j => translated α j z) := by
    refine (majorant_summable 0).of_norm_bounded (fun j => ?_)
    simpa only [norm_iteratedFDeriv_zero] using translated_bound ha h1 0 j z hz
  have he := (hasSum_ite_eq (0:Mode) (radial (α/2) z)).add hs.hasSum
  have he' : (fun j => (if j = (0 : Mode) then radial (α/2) z else 0) + translated α j z)
      = (fun j => radial (α/2) (z+lattice j)) := by
    funext j
    by_cases hj : j = 0
    · simp [hj,translated,show lattice 0 = 0 by ext <;> simp [lattice]]
    simp [hj,translated]
  rw [← he']
  exact he

def piece (α : ℝ) (z : Point) (j : Mode) (t : ℝ) :=
  t ^ (-α/2) * heat t (z + lattice j)

theorem piece_eq (α : ℝ) (z : Point) (j : Mode) :
    (∫ t, piece α z j t ∂μ) = (4*π)⁻¹ * radial (α/2) (z+lattice j) := by
  rw [radial,Function.comp_apply,profile,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have ht' := ht.1
  rw [piece,heat,density,quadratic,Real.rpow_sub_one ht'.ne',neg_div,
    show Kernel.radius (z+lattice j) ^ 2 / 4 / t = Kernel.radius (z+lattice j) ^ 2 / (4*t) by ring]
  ring

theorem piece_integrable (ha : 0 < α) (hz : z ∈ box) (hne : z ≠ 0) (j : Mode) :
    Integrable (piece α z j) μ := by
  have hj : z + lattice j ≠ 0 := by
    by_cases h : j = 0
    · simpa [h,show lattice 0 = 0 by ext <;> simp [lattice]] using hne
    exact image_ne hz h
  exact (planar_potential ha hj).1.mono_set Ioc_subset_Ioi_self

theorem piece_pos (α : ℝ) (z : Point) (j : Mode) {t : ℝ} (ht : 0 < t) :
    0 < piece α z j t := by
  unfold piece heat
  positivity

/-- Combined with piece_integrable, this gives absolute convergence at
every point off the pole. -/
theorem piece_sum (ha : 0 < α) (h1 : α < 1) (hz : z ∈ box) :
    HasSum (fun j => ∫ t, ‖piece α z j t‖ ∂μ)
      ((4*π)⁻¹ * (radial (α/2) z + others α z)) := by
  have he (j : Mode) : (∫ t, ‖piece α z j t‖ ∂μ) = (4*π)⁻¹ * radial (α/2) (z+lattice j) := by
    rw [← piece_eq]
    apply integral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    exact Real.norm_of_nonneg (piece_pos α z j ht.1).le
  simp_rw [he]
  exact (image_sum ha h1 hz).mul_left _

theorem uncentered (ha : 0 < α) (h1 : α < 1) (hz : z ∈ box) (hne : z ≠ 0) :
    Integrable (fun t => t ^ (-α/2) * torusHeat t z) μ ∧
    (∫ t, t ^ (-α/2) * torusHeat t z ∂μ) =
      (4*π)⁻¹ * (radial (α/2) z + others α z) := by
  have hi := piece_integrable ha hz hne
  have hs := hasSum_integral_of_summable_integral_norm hi (piece_sum ha h1 hz).summable
  have hs' : HasSum (fun j => ∫ t, piece α z j t ∂μ)
      ((4*π)⁻¹ * (radial (α/2) z + others α z)) := by
    simp_rw [piece_eq]
    exact (image_sum ha h1 hz).mul_left _
  have he (t : ℝ) : (∑' j, piece α z j t) = t ^ (-α/2) * torusHeat t z := by
    rw [torusHeat,← tsum_mul_left]
    rfl
  simp_rw [he] at hs
  refine ⟨?_,hs.unique hs'⟩
  have hp (j : Mode) : 0 < ∫ t, piece α z j t ∂μ := by
    refine (integral_pos_iff_support_of_nonneg_ae ?_ (hi j)).mpr ?_
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
      exact (piece_pos α z j ht.1).le
    · refine lt_of_lt_of_le ?_ (measure_mono
        (show Ioc (0:ℝ) 1 ⊆ Function.support (piece α z j) from
          fun t ht => (piece_pos α z j ht.1).ne'))
      rw [μ,Measure.restrict_apply measurableSet_Ioc,inter_self,Real.volume_Ioc,ENNReal.ofReal_pos]
      norm_num
  have hpos := hs.summable.tsum_pos (fun j => (hp j).le) 0 (hp 0)
  rw [hs.tsum_eq] at hpos
  by_contra hbad
  rw [integral_undef hbad] at hpos
  exact lt_irrefl _ hpos

theorem short_eq (ha : 0 < α) (h1 : α < 1) (hz : z ∈ box) (hne : z ≠ 0) :
    short α z = (4*π)⁻¹ * (radial (α/2) z + others α z) - ((2*π)^2)⁻¹ / (1-α/2) := by
  obtain ⟨hi,he⟩ := uncentered ha h1 hz hne
  have hj : Integrable (fun t : ℝ => t ^ (-α/2)) μ := by
    rw [← IntegrableOn,integrableOn_Ioc_iff_integrableOn_Ioo,
      intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    linarith
  unfold short integrand centered
  simp_rw [mul_sub]
  rw [integral_sub hi (hj.mul_const _),he,← small_time_constant h1,
    ← integral_Ioc_eq_integral_Ioo]

/-- The noncentral part includes the subtraction of the spatial average. -/
def regularPart (α : ℝ) (z : Point) :=
  (Gamma (1-α/2))⁻¹ *
    ((4*π)⁻¹ * others α z - ((2*π)^2)⁻¹ / (1-α/2) + long α z)

theorem regularPart_smooth (ha : 0 < α) (h1 : α < 1) :
    ContDiffOn ℝ ∞ (regularPart α) box :=
  contDiffOn_const.mul (((contDiffOn_const.mul (others_smooth ha h1)).sub contDiffOn_const).add
    (long_smooth ha h1).1.contDiffOn)

theorem split (ha : 0 < α) (h1 : α < 1) (hz : z ∈ box) (hne : z ≠ 0) :
    potential α z = ((Gamma (1-α/2))⁻¹ * (4*π)⁻¹) * radial (α/2) z + regularPart α z := by
  rw [potential,short_eq ha h1 hz hne,regularPart]
  ring

theorem smooth (ha : 0 < α) (h1 : α < 1) (hz : z ∈ box) (hne : z ≠ 0) :
    ContDiffAt ℝ ∞ (potential α) z := by
  have hs := (radial_smooth (half_pos ha)).contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds (show z ∈ ({0}ᶜ : Set Point) from hne))
  have hr := (regularPart_smooth ha h1).contDiffAt (isOpen_ball.mem_nhds hz)
  refine ((contDiffAt_const (c := (Gamma (1-α/2))⁻¹ * (4*π)⁻¹)).mul hs |>.add hr).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hz,
    isClosed_singleton.isOpen_compl.mem_nhds (show z ∈ ({0}ᶜ : Set Point) from hne)] with y hy hn
  exact split ha h1 hy hn

/-- The contribution of the central image is bounded with the same
coefficient as the full planar Riesz potential. -/
theorem singular_bound (ha : 0 < α) (h1 : α < 1) (hz : z ∈ box) (hne : z ≠ 0) :
    ‖potential α z - regularPart α z‖ ≤ coefficient α * Kernel.radius z ^ (-α) := by
  have hG : 0 < 1 - α/2 := by linarith
  have h := profile_quadratic_bound le_rfl (half_pos ha) hne
  rw [show -2*(α/2) = -α by ring] at h
  rw [split ha h1 hz hne,add_sub_cancel_right,norm_mul,Real.norm_of_nonneg
    (by positivity : 0 ≤ (Gamma (1-α/2))⁻¹ * (4*π)⁻¹)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [factor,coefficient,Real.rpow_sub_one (by norm_num : (4:ℝ) ≠ 0)]
  ring

theorem cell_regular (ha : 0 < α) (h1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ cell, z ≠ 0 →
      ContDiffAt ℝ ∞ (potential α) z ∧
      ‖potential α z‖ ≤ C * (1 + Kernel.radius z ^ (-α)) := by
  obtain ⟨B,hB⟩ := (show IsCompact cell from isCompact_Icc).exists_bound_of_continuousOn
    ((regularPart_smooth ha h1).continuousOn.mono (fun _ hz => cell_box hz))
  have hc := coefficient_pos ha h1
  refine ⟨max |B| (coefficient α),lt_max_of_lt_right hc,?_⟩
  intro z hz hne
  refine ⟨smooth ha h1 (cell_box hz) hne,?_⟩
  have hr := Kernel.radius_pos hne
  have hs := singular_bound ha h1 (cell_box hz) hne
  have hb := (hB z hz).trans ((le_abs_self _).trans (le_max_left |B| (coefficient α)))
  rw [mul_add,mul_one]
  exact (norm_le_norm_add_norm_sub' (potential α z) (regularPart α z)).trans
    (add_le_add hb (hs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))

/-- A one-coordinate integrable majorant for the Fourier slices in §2. -/
theorem regular (ha : 0 < α) (h1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ cell, z.1 ≠ 0 →
      ContinuousWithinAt (potential α) cell z ∧
      ‖potential α z‖ ≤ C * (1 + |z.1| ^ (-α)) := by
  obtain ⟨C,hC,h⟩ := cell_regular ha h1
  refine ⟨C,hC,?_⟩
  intro z hz hne
  obtain ⟨hs,hb⟩ := h z hz (fun he => hne (congrArg Prod.fst he))
  have hl := Kernel.norm_le_radius z
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hl
  exact ⟨hs.continuousAt.continuousWithinAt,hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hne)
      ((le_max_left _ _).trans hl) (neg_nonpos.mpr ha.le))) hC.le)⟩

end Gsqg.HeatPotentialBound
