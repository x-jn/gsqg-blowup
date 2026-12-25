module

public import Gsqg.ComparisonSplit
public import Gsqg.TrajectoryBox

@[expose] public section

/-!
# A common first scale for the physical comparison

These estimates are uniform in the datum, strip index and trajectory.
The constants may depend on the interior exponent, the fixed cutoff,
and the constants of the preceding strip estimates.
-/

noncomputable section
namespace Gsqg.ComparisonScales

open Set Filter Real Gsqg.MovingFrame Gsqg.FrameComparison Gsqg.Scales
  Gsqg.ComparisonFlux Gsqg.ComparisonInterface Gsqg.StripSource Gsqg.StripSpace
  Gsqg.StripSpace.Parameters

set_option maxRecDepth 8192

variable {α b c γ K Cw C A : ℝ} {j : ℕ}

def depth (b Cw : ℝ) (j : ℕ) := Q b (j+1) ^ (Cw + 6)

def cost (α K : ℝ) := 2 * stripConst α K

theorem cost_nonneg (hα : 0 < α) (h1 : α < 1) (hK : 0 ≤ K) : 0 ≤ cost α K := by
  have h := sub_pos.mpr h1
  unfold cost stripConst
  positivity

theorem large (x : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ j : ℕ, x ≤ Q b (j+1) := by
  filter_upwards [transport_scales x] with b hb j
  exact (hb j).2.2.2.trans (Real.rpow_le_self_of_one_le (one_le_Q _ _) (by norm_num))

theorem depth_lower (hCw : 0 ≤ Cw) (b : ℝ) (j : ℕ) :
    Q b (j+1) ^ 6 ≤ depth b Cw j := by
  rw [depth,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_Q _ _) (by push_cast; linarith)

theorem depth_budget (hCw : 0 ≤ Cw) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ j : ℕ, 24 * C * L b j ≤ depth b Cw j := by
  obtain ⟨B,_,hB⟩ := Scales.comparison (N := 1) (by norm_num : (0:ℝ)<1)
    (by norm_num : (0:ℝ)<1)
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop 1,large (24*C)] with b hb hb' h j
  have hl := (L_le_succ hb' j).trans (show L b (j+1) ≤ Q b (j+1) by
    simpa using (hB b hb j).1)
  exact (mul_le_mul (h j) hl (L_pos (by linarith) _).le (Q_pos _ _).le).trans
    (by
      rw [← pow_two]
      exact (pow_le_pow_right₀ (one_le_Q _ _) (by norm_num : 2 ≤ (6:ℕ))).trans (depth_lower hCw b j))

theorem drift_budget (h1 : α < 1) (hγ : 0 < γ) (hCw : 0 ≤ Cw) :
    ∀ᶠ b : ℝ in atTop, ∀ j : ℕ,
      b ^ 40 * exp (-(1-α)/3 * depth b Cw j) ≤ γ/4 := by
  let k := (1-α)/3
  have hk : 0 < k := by unfold k; linarith
  filter_upwards [large (4 / (γ*k)),transport_scales 0] with b h ht j
  have hp := Q_pos b (j+1)
  have hq : 4 ≤ γ*k*Q b (j+1) := (div_le_iff₀' (by positivity)).mp (h j)
  have hr : Q b (j+1)^2 ≤ depth b Cw j :=
    (pow_le_pow_right₀ (one_le_Q _ _) (by norm_num : 2 ≤ (6:ℕ))).trans (depth_lower hCw b j)
  rw [neg_div,neg_mul,exp_neg,← div_eq_mul_inv]
  apply (div_le_iff₀ (exp_pos _)).mpr
  calc
    _ ≤ Q b (j+1) := (ht j).2.2.1
    _ ≤ γ/4 * (k * Q b (j+1)^2) := by
      linarith only [mul_le_mul_of_nonneg_right hq hp.le]
    _ ≤ γ/4 * (k * depth b Cw j) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (k * depth b Cw j)])
      (by positivity)

theorem cutoff_budget (hα : 0 < α) (Cw A : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ j : ℕ,
      4*A ≤ D α b j / (100 * depth b Cw j) := by
  filter_upwards [large (400*A), Q_le_D hα (by norm_num : (0:ℝ)<1) (1 + (Cw+6))]
    with b h hq j
  have hp : 0 < depth b Cw j := Real.rpow_pos_of_pos (Q_pos _ _) _
  specialize hq j
  rw [Real.rpow_add (Q_pos _ _),Real.rpow_one,Real.rpow_one] at hq
  apply (le_div_iff₀ (by positivity)).mpr
  rw [show 4*A * (100 * depth b Cw j) = 400*A * depth b Cw j by ring]
  exact (mul_le_mul_of_nonneg_right (h j) hp.le).trans hq

theorem root_budget :
    ∀ᶠ b : ℝ in atTop, ∀ j : ℕ, Q b (j+1)^6 ≤ exp (√(L b j)) := by
  filter_upwards [Q_le_D (by norm_num : (0:ℝ)<100) (by norm_num : (0:ℝ)<1) 6]
    with b h j
  specialize h j
  rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    Real.rpow_one,D,show (100:ℝ)/100 = 1 by norm_num,one_mul] at h
  exact h

theorem tail_scale (hγ : 0 < γ) :
    ∀ᶠ b : ℝ in atTop, ∀ j n : ℕ,
      5/4 * exp (-√(L b (j+1+n))) ≤ γ/2 * exp (-√(L b j)) := by
  filter_upwards [all_strips (Widths.later_comparison (show 0 < γ/2 by positivity)),
    eventually_ge_atTop 1] with b h hb j n
  have hd := h (j+1) (L b j) (L_pos (by linarith) _) (L_succ b j)
  have hm : Monotone (L b) := monotone_nat_of_le_succ (L_le_succ hb)
  have he : -√(L b (j+1+n)) ≤ -(√(L b (j+1))/10) := by
    linarith only [Real.sqrt_le_sqrt (hm (Nat.le_add_right (j+1) n)), Real.sqrt_nonneg (L b (j+1))]
  exact (mul_le_mul (by norm_num : (5:ℝ)/4 ≤ 2) (exp_le_exp.mpr he)
    (exp_pos _).le (by norm_num)).trans hd

/-- The bounds needed for a later strip, where j counts previous
increments starting at the torus strip. -/
structure Bounds (α c γ K Cw C A b : ℝ) (j : ℕ) : Prop where
  positive : 0 < b
  initial : 4 ≤ L b j
  time : b^40 ≤ Q b (j+1)
  large : 128 ≤ Q b (j+1)
  small : Q b (j+1)^6 ≤ exp (√(L b j))
  cell : Widths.Rb α (L b j) * Widths.w (L b j) < Real.pi
  eps : ∀ ε : ℝ, ε ≤ exp (-(c/2) * L b (j+1)) → ε * ⌈depth b Cw j⌉₊ ≤ 1
  height : H b (j+1) ≤ Q b (j+1) ^ (25/9 : ℝ)
  coeff : cost α K + 2 / γ * cost α K ≤ Q b (j+1) ^ (2/9 : ℝ)
  gap : 1 ≤ D α b j
  upper : D α b j ≤ TrajectoryBox.outerRadius b j
  deep : 1 ≤ depth b Cw j
  spacing : depth b Cw j * Q b (j+1)^10 ≤ D α b j ^ α
  margin : 24 * C * L b j ≤ depth b Cw j
  derivative : 2 * (K * γ ^ (-2-α)) ≤ Q b (j+1)
  velocity : 4 * ComparisonSmall.coefficient α K ≤ Q b (j+1)
  exponent : 12 ≤ (1-α) * Q b (j+1)^2
  drift : b^40 * exp (-(1-α)/3 * depth b Cw j) ≤ γ/4
  cutoff : 4*A ≤ D α b j / (100 * depth b Cw j)
  thin : ∀ n : ℕ, 5/4 * exp (-√(L b (j+1+n))) ≤ γ/2 * exp (-√(L b j))

/-- Fix all constants and then take one lower threshold on the first
scale, for every j and every admissible family. -/
theorem uniform (hα : 0 < α) (h1 : α < 1) (hc : 0 < c) (hγ : 0 < γ)
    (hCw : 0 ≤ Cw) (K C A : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ j : ℕ, Bounds α c γ K Cw C A b j := by
  filter_upwards [eventually_ge_atTop 4,
    transport_scales (cost α K + 2 / γ * cost α K),
    large 128,root_budget,all_strips (P := fun l => Widths.Rb α l * Widths.w l < Real.pi)
      ((Widths.tendsto_support h1.le).eventually (gt_mem_nhds Real.pi_pos)),
    layer_cost (show 0 < c/2 by positivity) (Cw+6),
    TrajectoryBox.uniform_scales hα h1.le (show 0 ≤ Cw+6 by linarith),
    depth_budget hCw C,large (2 * (K * γ ^ (-2-α))),
    large (4 * ComparisonSmall.coefficient α K), large (12/(1-α)),
    drift_budget h1 hγ hCw,cutoff_budget hα Cw A,tail_scale hγ]
    with b hb ht hl hr hs he hg hm hd hv hp hδ hk hw j
  have hb₀ : 0 < b := by linarith
  obtain ⟨_,_,hD,hD',hE,hgap,_⟩ := hg j
  have hex := (div_le_iff₀' (sub_pos.mpr h1)).mp (hp j)
  refine ⟨hb₀,hb.trans (initial_le_L (by linarith) _),(ht j).2.2.1,hl j,hr j,?_,
    he j,H_bound hb₀ _,(ht j).2.2.2,hD,by linarith,hE,hgap,hm j,hd j,hv j,?_,
    hδ j,hk j,hw j⟩
  · exact hs j
  · exact hex.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_Q _ _) (by norm_num))
      (sub_pos.mpr h1).le)

namespace Bounds

variable (r : Bounds α c γ K Cw C A b j)
include r

theorem geometry {M : ℝ → Mat} {F : Frame (b^40) M} {u : Velocity} {Z : ℝ}
    (hG : TrajectoryBox.Control F u (Widths.w (L b j)) (Q b (j+1)) (H b (j+1)) Z
      (TrajectoryBox.outerRadius b j) α) :
    Geometry F u (Widths.w (L b j)) (Q b (j+1)) (D α b j) (depth b Cw j) α :=
  hG.geometry r.gap r.upper r.deep r.spacing

variable {a : Parameters} (x : a.space)

theorem tail (hl : a.L = L b) (z : Point) (hz : ‖z‖ < Real.pi)
    (hne : VelocityPhysical.normalized x j z ≠ 0) : |z.2| ≤ γ/2 * a.width j := by
  have hcell : z ∈ Gsqg.cell := by
    rw [TorusKernel.cell_eq,mem_closedBall_zero_iff]
    exact hz.le
  rw [width,hl]
  by_contra! h
  apply hne
  rw [VelocityPhysical.normalized,tail_series]
  suffices hs : ∀ n, a.term x (j+1+1+n) z = 0 by simp [hs]
  intro n
  rw [show j+1+1+n = j+1+n+1 by omega,term]
  apply mul_eq_zero_of_right
  by_contra hne'
  have hs := ((a.stripBounds x.property).support _ z hcell hne').2
  rw [hl] at hs
  exact h.not_ge (hs.trans (r.thin n))

theorem relative (hl : a.L = L b) (hc : a.c = c) (ha : StripData.Conclusions a) :
    0 ≤ VelocitySplit.mass x (j+1) / a.amplitude x (j+1) ∧
    VelocitySplit.mass x (j+1) / a.amplitude x (j+1) * ⌈depth b Cw j⌉₊ ≤ 1 := by
  have h := VelocityPhysical.relative_mass x ha j
  rw [hl,hc] at h
  exact ⟨h.1,r.eps _ h.2⟩

theorem lower_width {M : ℝ → Mat} {F : Frame (b^40) M} {u : Velocity} {Z : ℝ}
    (hG : TrajectoryBox.Control F u (Widths.w (L b j)) (Q b (j+1)) (H b (j+1)) Z
      (TrajectoryBox.outerRadius b j) α)
    (hC : 1 ≤ C) (hR : F.g (b^40) ≤ exp (C * L b j))
    (t : ℝ) (ht : t ∈ Icc 0 (b^40)) :
    exp (-2*C*L b j) ≤ F.δ (Widths.w (L b j)) t := by
  have h₀ := hG.growth 0 (left_mem_Icc.mpr (ht.1.trans ht.2)) t ht
  rw [F.g_zero] at h₀
  exact (Widths.width_bounds hC r.initial (by linarith : 1/2 ≤ F.g t)
    (hG.growth t ht _ (right_mem_Icc.mpr ht.2)) hR).1

theorem cell_bound :
    Widths.w (L b j) * (D α b j * Q b (j+1)^1000) < Real.pi := by
  rw [mul_comm]
  exact r.cell

/-- At a fixed point, agreement on the open cell already gives the
full initial plateau of the plane profile on the required rectangle. -/
theorem plateau (hl : a.L = L b) (ha : a.α = α) {q₀ : Field}
    (hcell : ∀ z : Point, ‖z‖ < Real.pi → profile x (j+1) z = q₀ z)
    (z : Point) (hx : |z.1| ≤ D α b j * Q b (j+1)^1000 / 2 * Widths.w (L b j))
    (hy : |z.2| ≤ 3/4 * Widths.w (L b j)) : q₀ z = 1 := by
  have hz : ‖z‖ < Real.pi := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,max_lt_iff]
    have hw : Widths.w (L b j) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
    exact ⟨by linarith only [hx,r.cell_bound,Real.pi_pos],by linarith only [hy,hw,Real.pi_gt_three]⟩
  rw [← hcell z hz]
  apply (a.stripBounds x.property).later
  · rw [ha,hl,Plateau.horizontal_eq]
    change |z.1| ≤ 1/2 * (D α b j * Q b (j+1)^1000 * Widths.w (L b j))
    linarith only [hx]
  · rw [hl]
    exact hy

end Bounds

/-- The terminal amplitude of the fixed point makes H exactly ν(T). -/
theorem terminal {S a w H : ℝ} {M : ℝ → Mat} (F : Frame S M) (hS : 0 ≤ S)
    (hw : 0 < w) (ha : a = H * (w / F.g S)^α) :
    H = a * F.δ w S ^ (-α) := by
  have hg := F.positive _ (right_mem_Icc.mpr hS)
  rw [Frame.δ,ha,Real.rpow_neg (by positivity),mul_assoc,mul_inv_cancel₀
    (Real.rpow_pos_of_pos (div_pos hw hg) α).ne',mul_one]

end Gsqg.ComparisonScales
