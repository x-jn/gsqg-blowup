module

public import Gsqg.Plane.Core.Packets
public import Gsqg.ComparisonScales

/-!
# Height and normalization of the planar packets

The younger tail is normalized by its total amplitude, which is its
value at the origin before transport. The stored periodic tail can be
used to read off this amplitude but is not used as a planar source.
-/

@[expose] public section
noncomputable section

open Set Filter Real Metric
open scoped Topology ContDiff

namespace Gsqg.Plane.Core

open StripSpace StripSpace.Parameters

/-- The unit-amplitude younger scalar in the comparison for packet n. -/
def normalized (a : Parameters) (x : a.enlarge.space) (n : ℕ) (z : Point) : ℝ :=
  (VelocitySplit.mass x (n+1))⁻¹ * rest a x (n+1) z

namespace Box

variable {a : Parameters} (h : Box a) (x : a.enlarge.space) (n : ℕ)
include h

theorem packet_compact : HasCompactSupport (packet a x n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (π/2))
    fun z hz => mem_closedBall_zero_iff.mpr (h.packet_size x n z hz)

theorem rest_compact : HasCompactSupport (rest a x n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (π/2))
    fun z hz => mem_closedBall_zero_iff.mpr (h.rest_support x n z hz)

theorem rest_unit (z : Point) : rest a x n z ∈ Icc (0:ℝ) 1 :=
  ⟨(h.rest_range x n z).1,h.rest_le_one x n z⟩

theorem packet_initial (z : Point) (hz : packet a x n (a.width n • z) ≠ 0) :
    |z.2| ≤ 5/4 := by
  have hw : 0 < a.width n := exp_pos _
  have hy := (h.packet_support x n _ hz).2
  rw [Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos hw,mul_comm] at hy
  exact le_of_mul_le_mul_right hy hw

theorem packet_initial_horizontal (z : Point) (hz : packet a x n (a.width n • z) ≠ 0) :
    |z.1| ≤ Widths.Rb a.α (a.L n) := by
  have hw : 0 < a.width n := exp_pos _
  have hx := (h.packet_support x n _ hz).1
  rw [Prod.smul_fst,smul_eq_mul,abs_mul,abs_of_pos hw,mul_comm,Plateau.horizontal_eq] at hx
  exact le_of_mul_le_mul_right hx hw

theorem scale_mono : Monotone a.L := by
  apply monotone_nat_of_le_succ
  intro i
  have hle : 1 ≤ a.L i := by
    rw [Plateau.scale_formula h.large h.step i]
    exact Real.one_le_rpow h.large.le (by positivity)
  rw [h.step]
  exact Real.self_le_rpow_of_one_le hle (by norm_num)

theorem width_anti : Antitone a.width :=
  fun _ _ hi => exp_le_exp.mpr (neg_le_neg (sqrt_le_sqrt (h.scale_mono hi)))

theorem rest_height (z : Point) (hz : rest a x n z ≠ 0) : |z.2| ≤ 5/4 * a.width n := by
  by_contra hn
  apply hz
  rw [h.rest_series]
  refine (tsum_congr ?_).trans tsum_zero
  intro i
  apply mul_eq_zero_of_right
  by_contra hi
  exact hn (((h.packet_support x _ z hi).2).trans
    (mul_le_mul_of_nonneg_left (h.width_anti (Nat.le_add_right _ _)) (by norm_num)))

/-- The amplitude is a value of the same physical tail. -/
theorem mass_eq : VelocitySplit.mass x n = rest a x n 0 := by
  rw [VelocitySplit.mass,h.rest_zero]
  refine tsum_congr fun i => ?_
  rw [Nat.add_right_comm n 1 i]
  rfl

theorem mass_continuous :
    Continuous fun y : a.enlarge.space => VelocitySplit.mass y n :=
  ((h.rest_continuous n).comp (continuous_id.prodMk (continuous_const (y := (0:Point))))).congr
    fun y => (h.mass_eq y n).symm

theorem mass_pos : 0 < VelocitySplit.mass x n :=
  (VelocitySplit.mass_bounds h.data x n).1

theorem mass_le : VelocitySplit.mass x n ≤ a.amplitude x.val n := by
  have hm := (VelocitySplit.mass_bounds h.data x n).2
  cases n <;> exact hm

theorem relative_mass :
    VelocitySplit.mass x (n+1) / a.amplitude x.val (n+1) ∈
      Icc (0:ℝ) (exp (-(a.c/2) * a.L (n+1))) :=
  VelocityPhysical.relative_mass x h.data n

theorem rest_mass (z : Point) : rest a x n z ∈ Icc (0:ℝ) (VelocitySplit.mass x n) := by
  rw [h.mass_eq,h.rest_zero]
  exact h.rest_range x n z

theorem rest_current (z : Point) : rest a x n z ≤ 2 * a.amplitude x.val (n+1) := by
  rw [h.rest_split,two_mul]
  exact add_le_add
    (mul_le_of_le_one_right (h.amplitude_pos x _).le (h.packet_range x n z).2)
    ((h.rest_mass x (n+1) z).2.trans (h.mass_le x (n+1)))

theorem normalized_unit (z : Point) : normalized a x n z ∈ Icc (0:ℝ) 1 := by
  have hp := h.mass_pos x (n+1)
  have hr := h.rest_mass x (n+1) z
  exact ⟨mul_nonneg (inv_pos.mpr hp).le hr.1,(inv_mul_le_iff₀ hp).mpr (by
    rw [mul_one]; exact hr.2)⟩

theorem normalized_even (z : Point) : normalized a x n (-z) = normalized a x n z := by
  rw [normalized,h.rest_even]
  rfl

theorem normalized_smooth : ContDiff ℝ ∞ (normalized a x n) :=
  contDiff_const.mul (h.rest_smooth x (n+1))

theorem normalized_compact : HasCompactSupport (normalized a x n) :=
  (h.rest_compact x (n+1)).comp_left (g := fun r => (VelocitySplit.mass x (n+1))⁻¹ * r)
    (mul_zero _)

theorem normalized_continuous :
    Continuous fun p : a.enlarge.space × Point => normalized a p.1 n p.2 :=
  (((h.mass_continuous (n+1)).comp continuous_fst).inv₀
    fun p => (h.mass_pos p.1 _).ne').mul (h.rest_continuous (n+1))

theorem mass_normalized (z : Point) :
    VelocitySplit.mass x (n+1) * normalized a x n z = rest a x (n+1) z := by
  rw [normalized,mul_inv_cancel_left₀ (h.mass_pos x (n+1)).ne']

theorem normalized_zero : normalized a x n 0 = 1 := by
  rw [normalized,← h.mass_eq,inv_mul_cancel₀ (h.mass_pos x (n+1)).ne']

theorem normalized_ne (z : Point) :
    normalized a x n z ≠ 0 ↔ rest a x (n+1) z ≠ 0 := by
  rw [← h.mass_normalized x n z]
  simp only [ne_eq,mul_eq_zero, (h.mass_pos x (n+1)).ne',false_or]

theorem scaled_normalized (δ : ℝ) (z : Point) :
    a.amplitude x.val (n+1) * δ ^ (-a.α) *
      (VelocitySplit.mass x (n+1) / a.amplitude x.val (n+1)) * normalized a x n z =
      δ ^ (-a.α) * rest a x (n+1) z := by
  rw [← h.mass_normalized x n z,mul_comm (a.amplitude x.val (n+1)),mul_assoc,
    mul_assoc,← mul_assoc (a.amplitude x.val (n+1)),
    mul_div_cancel₀ _ (h.amplitude_pos x (n+1)).ne']

variable {α c γ K Cw C A b : ℝ}

theorem normalized_tail (r : ComparisonScales.Bounds α c γ K Cw C A b n)
    (hl : a.L = Scales.L b) (z : Point) (hne : normalized a x n z ≠ 0) :
    |z.2| ≤ γ/2 * a.width n := by
  refine (h.rest_height x (n+1) z ((h.normalized_ne x n z).mp hne)).trans ?_
  rw [width,width,hl]
  exact r.thin 0

theorem normalized_initial (r : ComparisonScales.Bounds α c γ K Cw C A b n)
    (hl : a.L = Scales.L b) (z : Point) (hne : normalized a x n (a.width n • z) ≠ 0) :
    |z.2| ≤ γ/2 := by
  have hw : 0 < a.width n := exp_pos _
  have hy := h.normalized_tail x n r hl _ hne
  rw [Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos hw,mul_comm] at hy
  exact le_of_mul_le_mul_right hy hw

end Box

end Gsqg.Plane.Core
