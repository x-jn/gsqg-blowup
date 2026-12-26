module

public import Gsqg.Plane.Recovery.CompareCore
public import Gsqg.Plane.Recovery.Field

/-!
# The planar recurrence at a fixed strip

The transported packet and normalized younger tail use the same physical
inverse flow. The only velocity identity required here is local to the
central half of the strip chart. The estimates for both masses and the
physical plateau hold throughout the closed time interval.
-/

@[expose] public section
noncomputable section

open Set Filter Real MeasureTheory
open scoped Topology

namespace Gsqg.Plane.Recovery.ComparisonData.Inputs

open MovingFrame FrameComparison Scales ComparisonScales
open StripSpace (Parameters)
open Gsqg.ComparisonData (clamp clamp_id clamp_cont slice outside)

set_option maxRecDepth 8192

variable {p : Core.Plan} {a : Parameters} {d : Core.Scene p a}
  {x : a.enlarge.space} {n : ℕ} {F : Frame p.T (d.M n x)}
  {A K : ℝ} {q₀ : Field} {W : Path} {U : Velocity} {ρ : ℝ → ℝ}
  (i : Inputs d x n F A K q₀ W U)

/-- The error on the full plane is extended by clamping only the argument
of the reference velocity. On the central box the extension is immaterial. -/
def errorVelocity (d : Core.Scene p a) (x : a.enlarge.space) {n : ℕ}
    (F : Frame p.T (d.M n x)) (U : Velocity) (r : ℝ) (z : Point) : Point :=
  F.residual (a.width n) (d.family.v x) r z - U r (clamp ((p.params a n).R / 2) z)

set_option maxHeartbeats 800000 in
def recurrence : FlowRecurrence.Data (motion d x) F where
  w := a.width n
  Q := Q p.b (n+1)
  D := D a.α p.b n
  E := depth p.b p.Cw n
  γ := p.γ
  l := L p.b n
  ε := VelocitySplit.mass x (n+1) / a.amplitude x.val (n+1)
  H := H p.b (n+1)
  C := cost a.α K
  Cw := p.Cw
  join := i.strip.join
  q := Core.packet a x n
  q₀ := q₀
  p := Core.normalized a x n
  W := W
  U := U
  V := errorVelocity d x F U
  b := fun r => i.strip.self r + i.strip.ext
  geometry := i.geometry
  time := i.bounds.time
  exponent := i.ready.box.αlt.le
  large := i.bounds.large
  w_eq := i.width
  D_eq := rfl
  small := i.bounds.small
  cell := by rw [i.width]; exact i.bounds.cell_bound
  gap := i.ready.widths.positive
  gap_small := i.ready.γle
  eps := (i.bounds.relative x i.fixed.scales rfl i.ready.box.data).1
  eps_small := (i.bounds.relative x i.fixed.scales rfl i.ready.box.data).2
  H_nonneg := (H_pos _ _).le
  H_bound := i.bounds.height
  C_nonneg := cost_nonneg i.ready.box.αpos i.ready.box.αlt i.K_nonneg
  coeff := i.bounds.coeff
  Cw_nonneg := by linarith [i.ready.cw]
  E_eq := rfl
  join_mem := i.strip.join_mem
  M_cont := i.control.matrix
  q_cont := (i.ready.box.packet_smooth x n).continuous
  p_cont := (i.ready.box.normalized_smooth x n).continuous
  W_cont := i.strip.cont
  V_cont := (residual_cont F (motion d x) i.control.matrix i.geometry.width).sub
    (clamp_cont (div_nonneg (p.params a n).R_pos.le (by norm_num)) i.strip.local_cont)
  q_unit := i.ready.box.packet_range x n
  p_unit := i.ready.box.normalized_unit x n
  W_unit := i.strip.range
  central := i.central
  approx := by rw [i.width]; exact i.strip.approx
  tail := fun y _ hy => i.ready.box.normalized_tail x n i.bounds i.ready.scale y hy
  W_diff := i.strip.diff
  W_eq := fun r hr hj z hz => i.strip.transport r hr hj z ((norm_fst_le z).trans hz)
  gradient := by
    intro r hr hj z v
    rw [slice (i.strip.diff r hr hj z),← Real.norm_eq_abs]
    exact ((fderiv ℝ (W r) z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (i.strip.gradient r hr hj z) (norm_nonneg _))
  support := fun r hr hj z v hz =>
    outside (i.strip.diff r hr hj z) (i.strip.support _ (Ioo_subset_Icc_self hr)) hz v
  split := by
    intro r _ z hz
    unfold errorVelocity
    rw [clamp_id (show ‖z‖ ≤ (p.params a n).R / 2 from hz)]
    abel
  vertical := fun r hr z hz => i.strip.vertical r hr z ((norm_fst_le z).trans hz)
  b_nonneg := fun r hr => add_nonneg (i.strip.self_nonneg r hr) i.strip.ext_nonneg
  b_int := i.strip.self_int.add intervalIntegrable_const
  b_budget := i.strip.budget

/-- The identity to be supplied by the physical kernel decomposition,
after cancellation with the field and the rough source read by the solver. -/
def Formula (_i : Inputs d x n F A K q₀ W U) (ρ : ℝ → ℝ) : Prop :=
  ∀ t : p.I, ∀ z : Point, ‖z‖ ≤ (p.params a n).R / 2 →
    F.residual (a.width n) (d.family.v x) t z =
      U t z + speed d x F t • Kernel.convolve
        (VelocityPhysical.cutoff a.α ρ (p.params a n).d) (fhat d x F t - W t) z +
      (speed d x F t * (VelocitySplit.mass x (n+1) / a.amplitude x.val (n+1))) •
        Kernel.convolve (VelocityPhysical.cutoff a.α ρ (p.params a n).d)
          ((StripSource.region p.γ (p.params a n).R)ᶜ.indicator (phat d x F t)) z

include i

theorem speed_bound (t : ℝ) (ht : t ∈ p.I) :
    speed d x F t ∈ Icc (0 : ℝ) (2 * H p.b (n+1)) := by
  have he : speed d x F t = H p.b (n+1) * (F.g t / F.g p.T)^a.α :=
    VelocityPhysical.rate_eq F x ⟨t,ht⟩ n i.fixed.amplitude
  have h := Widths.rate_bounds i.ready.box.αpos.le i.ready.box.αlt.le (H_pos p.b (n+1))
    (F.positive _ ht) (i.control.growth t ht p.T (right_mem_Icc.mpr ht.2))
  rw [he]
  exact ⟨h.1.le,h.2⟩

theorem regular (hu : Uniform a.α ρ K) (hf : i.Formula ρ) :
    ComparisonDerivative.Regular i.recurrence
      (VelocityPhysical.cutoff a.α ρ (p.params a n).d) (speed d x F) K := by
  refine hu i.recurrence _ le_rfl i.speed_bound ?_
  intro r hr z hz
  have hb : ‖z‖ ≤ (p.params a n).R / 2 :=
    (CenterCell.box_sup_bound (i.geometry.lower hr) (i.geometry.upper hr) hz).trans
      (CenterCell.radius_fits i.geometry.size.le (by linarith [i.bounds.large]))
  change F.residual (a.width n) (d.family.v x) r z - U r (clamp ((p.params a n).R / 2) z) = _
  rw [clamp_id hb]
  have h := hf ⟨r,hr⟩ z hb
  rw [add_assoc,add_comm (U _ _)] at h
  exact sub_eq_iff_eq_add.mpr h

/-- The two physical error integrals, with the normalized frame Jacobian. -/
theorem comparison (hu : Uniform a.α ρ K) (hf : i.Formula ρ) (t : p.I) :
    let δ := F.δ (a.width n) t
    let region := CenterCell.box (aspect F (Q p.b (n+1)) t) (D a.α p.b n)
    let ε := VelocitySplit.mass x (n+1) / a.amplitude x.val (n+1)
    let E := exp (-depth p.b p.Cw n)
    δ ^ 2 * (∫ z in region, |fhat d x F t z - W t z|) ≤ E ∧
    ε * (δ ^ 2 * (∫ z in region ∩ {z : Point | 2*p.γ < |z.2|}, phat d x F t z)) ≤ E :=
  (i.regular hu hf).toSplit.comparison t

theorem plateau_closed (hu : Uniform a.α ρ K) (hf : i.Formula ρ) (t : p.I) (z : Point)
    (hz : Kernel.radius z ≤ 2 * (p.γ * F.δ (a.width n) t)) :
    Core.packet a x n (d.family.Ψ x t z) = 1 := by
  have hp (y : Point) (hy : ‖y‖ ≤ 2*p.γ) :
      i.recurrence.q (i.recurrence.label t y) = 1 :=
    ComparisonSmall.plateau (i.regular hu hf).toSplit i.lower i.bounds.velocity
      i.bounds.exponent i.bounds.margin i.bounds.drift i.bounds.gap i.initial_one t hy
  rw [← mul_assoc] at hz
  have hh := ComparisonSmall.physical_plateau i.recurrence t hp hz
  rw [← Motion.back_eq (motion d x) t.property] at hh
  exact hh

theorem plateau (hu : Uniform a.α ρ K) (hf : i.Formula ρ) (t : p.I) (z : Point)
    (hz : Kernel.radius z < 2 * (p.γ * F.δ (a.width n) t)) :
    Core.packet a x n (d.family.Ψ x t z) = 1 :=
  i.plateau_closed hu hf t z hz.le

end Gsqg.Plane.Recovery.ComparisonData.Inputs
