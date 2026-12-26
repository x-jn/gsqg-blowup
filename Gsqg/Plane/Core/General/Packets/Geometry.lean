module

public import Gsqg.Plane.Core.General.Packets.Tail
public import Gsqg.ComparisonScales

/-!
# Height and normalization of the planar packets

The younger tail is normalized by the strictly positive total amplitude
of packets after the current one. This is its value at the material center
before transport.
-/

@[expose] public section
noncomputable section

open Set Filter Real Metric
open scoped Topology ContDiff

namespace Gsqg.Plane.Core.Plan.Ready

open StripSpace (Parameters)
open General (Space amplitude mass)

variable {p : Plan} {a : Parameters} (h : p.Ready a) (x : Space p a) (n : ℕ)
include h

theorem packet_initial (z : Point) (hz : General.packet x n (a.width n • z) ≠ 0) :
    |z.2| ≤ 5/4 := by
  have hw : 0 < a.width n := exp_pos _
  have hy := (h.packet_support x n _ hz).2
  rw [Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos hw,mul_comm] at hy
  exact le_of_mul_le_mul_right hy hw

theorem packet_initial_horizontal (z : Point) (hz : General.packet x n (a.width n • z) ≠ 0) :
    |z.1| ≤ Widths.Rb a.α (a.L n) := by
  have hw : 0 < a.width n := exp_pos _
  have hx := (h.packet_support x n _ hz).1
  rw [Prod.smul_fst,smul_eq_mul,abs_mul,abs_of_pos hw,mul_comm,Plateau.horizontal_eq] at hx
  exact le_of_mul_le_mul_right hx hw

theorem normalized_unit (z : Point) : General.normalized x n z ∈ Icc (0:ℝ) 1 := by
  have hp := h.mass_pos x (n+1)
  have hr := h.rest_mass x (n+1) z
  exact ⟨mul_nonneg (inv_pos.mpr hp).le hr.1,(inv_mul_le_iff₀ hp).mpr (by
    rw [mul_one]; exact hr.2)⟩

theorem normalized_smooth : ContDiff ℝ ∞ (General.normalized x n) :=
  contDiff_const.mul (h.rest_smooth x (n+1))

theorem normalized_compact : HasCompactSupport (General.normalized x n) :=
  (h.rest_compact x (n+1)).comp_left (g := fun r => (mass x (n+1))⁻¹ * r)
    (mul_zero _)

theorem normalized_continuous :
    Continuous fun y : Space p a × Point => General.normalized y.1 n y.2 :=
  (((h.mass_continuous (n+1)).comp continuous_fst).inv₀
    fun y => (h.mass_pos y.1 _).ne').mul (h.rest_continuous (n+1))

theorem mass_normalized (z : Point) :
    mass x (n+1) * General.normalized x n z = General.rest x (n+1) z := by
  rw [General.normalized,mul_inv_cancel_left₀ (h.mass_pos x (n+1)).ne']

theorem normalized_zero : General.normalized x n 0 = 1 := by
  rw [General.normalized,h.rest_zero,inv_mul_cancel₀ (h.mass_pos x (n+1)).ne']

theorem normalized_ne (z : Point) :
    General.normalized x n z ≠ 0 ↔ General.rest x (n+1) z ≠ 0 := by
  rw [← h.mass_normalized x n z]
  simp only [ne_eq,mul_eq_zero, (h.mass_pos x (n+1)).ne',false_or]

theorem scaled_normalized (δ : ℝ) (z : Point) :
    amplitude x n * δ ^ (-a.α) *
      (mass x (n+1) / amplitude x n) * General.normalized x n z =
      δ ^ (-a.α) * General.rest x (n+1) z := by
  rw [← h.mass_normalized x n z,mul_comm (amplitude x n),mul_assoc,
    mul_assoc,← mul_assoc (amplitude x n),
    mul_div_cancel₀ _ (h.amplitude_pos x n).ne']

variable {α c γ K Cw C A b : ℝ}

theorem normalized_tail (r : ComparisonScales.Bounds α c γ K Cw C A b n)
    (hl : a.L = Scales.L b) (z : Point) (hne : General.normalized x n z ≠ 0) :
    |z.2| ≤ γ/2 * a.width n := by
  refine (h.rest_height x (n+1) z ((h.normalized_ne x n z).mp hne)).trans ?_
  rw [StripSpace.Parameters.width,StripSpace.Parameters.width,hl]
  exact r.thin 0

theorem normalized_initial (r : ComparisonScales.Bounds α c γ K Cw C A b n)
    (hl : a.L = Scales.L b) (z : Point) (hne : General.normalized x n (a.width n • z) ≠ 0) :
    |z.2| ≤ γ/2 := by
  have hw : 0 < a.width n := exp_pos _
  have hy := h.normalized_tail x n r hl _ hne
  rw [Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos hw,mul_comm] at hy
  exact le_of_mul_le_mul_right hy hw

end Gsqg.Plane.Core.Plan.Ready
