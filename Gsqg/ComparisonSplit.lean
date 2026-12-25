module

public import Gsqg.ComparisonInterface
public import Gsqg.VelocityPhysical

@[expose] public section

/-!
# From ou:splitE to the comparison kernel

At one fixed point of the outer map we restrict the time-dependent
rectangles to that datum. The exact velocity split then identifies the
error field in ou:G. All cutoff lengths and matrix transformations are
the ones of the moving frame.
-/

noncomputable section
namespace Gsqg.ComparisonSplit

open MeasureTheory Filter Set Metric Gsqg.MovingFrame Gsqg.FrameComparison
  Gsqg.FlowRecurrence Gsqg.ComparisonFlux Gsqg.ComparisonDerivative
  Gsqg.ComparisonInterface Gsqg.StripSource Gsqg.StripSpace Gsqg.StripSpace.Parameters
open scoped Real ContDiff Topology

variable {S α Cρ : ℝ} {M : ℝ → Mat} {f : Field} {θ : Path} {u : Velocity}
  {F : Frame S M} {h : Solves α f S θ u} {ρ : ℝ → ℝ}

set_option maxRecDepth 8192 in
/-- A numerical central-cell margin derived from the very same scale
inequality which separates the comparison layers. -/
theorem cell_power {l w Q D : ℝ} (hα : 0 ≤ α) (h₁ : α ≤ 1)
    (hQ : 8 ≤ Q) (hw : w = Real.exp (-Real.sqrt l))
    (hD : D = Real.exp (α / 100 * Real.sqrt l)) (hs : Q ^ 16 ≤ D ^ α) :
    8 * w * (D * Q ^ 1000) ≤ 1 := by
  have hd : 1 ≤ D := by rw [hD]; exact Real.one_le_exp (by positivity)
  have hq : 1 ≤ Q := by linarith
  have h₁₆ := hs.trans (Real.rpow_le_self_of_one_le hd h₁)
  have hd₈ : 8 ≤ D := hQ.trans ((le_self_pow₀ hq (by norm_num : (16:ℕ) ≠ 0)).trans h₁₆)
  have hR : Q ^ 1000 ≤ D ^ 63 := by
    calc
      _ ≤ Q ^ (16*63:ℕ) := pow_le_pow_right₀ hq (by norm_num)
      _ = _ := (pow_mul _ _ _)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h₁₆ _
  have hpre : 8 * (D * Q ^ 1000) ≤ Real.exp (Real.sqrt l) := by
    calc
      _ ≤ D * (D * D ^ 63) := by gcongr
      _ = D ^ 65 := by ring
      _ ≤ D ^ 100 := pow_le_pow_right₀ hd (by norm_num)
      _ = Real.exp (α * Real.sqrt l) := by
        rw [hD,← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_of_le_one_left (Real.sqrt_nonneg _) h₁)
  rw [mul_comm 8, mul_assoc,hw,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
  exact hpre

def R (d : Data h F) := d.D * d.Q ^ 1000

theorem radius_base (d : Data h F) : 1 ≤ d.D ∧ d.D ≤ R d := by
  have ha := d.geometry.exponent
  have hD := d.geometry.size
  constructor
  · rw [d.D_eq]
    exact Real.one_le_exp (by positivity)
  · exact le_mul_of_one_le_right hD.le (one_le_pow₀ (by linarith [d.large]))

theorem frame_cell (d : Data h F) (t : Icc 0 S) :
    2 * F.δ d.w t * (2 * R d) ≤ Real.pi/2 := by
  have h₀ : d.Q ^ 16 ≤ d.D ^ α := by
    calc
      _ = d.Q ^ 6 * d.Q ^ 10 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (ComparisonSmall.depth d)
        (show 0 ≤ d.Q ^ 10 by positivity)).trans d.geometry.scale
  have hb : 8*d.w * R d ≤ 1 := cell_power d.geometry.exponent d.exponent
    (by linarith [d.large]) d.w_eq d.D_eq h₀
  have hr := zero_le_one.trans ((radius_base d).1.trans (radius_base d).2)
  linarith only [mul_le_mul_of_nonneg_right (d.geometry.width_upper t) hr,hb,Real.pi_gt_three]

theorem local_scale (d : Data h F) (t : Icc 0 S) {z : Point} (hz : ‖z‖ ≤ R d / 2) :
    ‖F.A d.w t z‖ ≤ Real.pi/2 ∧ 2*F.δ d.w t * (‖z‖ + length d) ≤ Real.pi := by
  have hr := zero_le_one.trans ((radius_base d).1.trans (radius_base d).2)
  have hcut : length d ≤ R d / 2 := (ComparisonSmall.scale_gap d).trans
    (div_le_div_of_nonneg_right (radius_base d).2 (by norm_num))
  have hδ : 0 ≤ 2*F.δ d.w t := mul_nonneg (by norm_num) (F.δ_pos d.geometry.width t.property).le
  have hmodel : ‖F.A d.w t z‖ ≤ 2*F.δ d.w t * ‖z‖ := ((rect d).forward_norm t z).2
  have hh := frame_cell d t
  exact ⟨hmodel.trans ((mul_le_mul_of_nonneg_left (by linarith : ‖z‖ ≤ R d) hδ).trans
    (by linarith [Real.pi_pos])),(mul_le_mul_of_nonneg_left (by linarith) hδ).trans (hh.trans (by linarith [Real.pi_pos]))⟩

theorem frequency_bound (d : Data h F) {a : ℝ} (ha : 0 ≤ a)
    (hH : d.H = frequency d a S) (r : ℝ) (hr : r ∈ Icc 0 S) :
    frequency d a r ∈ Icc (0:ℝ) (2*d.H) := by
  have hw := d.geometry.width
  have ht := F.δ_pos hw (right_mem_Icc.mpr h.positive.le)
  have hu := F.δ_pos hw hr
  have hg := d.geometry.growth r hr S (right_mem_Icc.mpr hr.2)
  have he : F.δ d.w S ≤ 2 * F.δ d.w r := by
    rw [Frame.δ,Frame.δ,← mul_div_assoc,div_le_div_iff₀
      (F.positive _ (right_mem_Icc.mpr h.positive.le)) (F.positive _ hr)]
    linarith only [mul_le_mul_of_nonneg_left hg hw.le]
  have hinv : (F.δ d.w r)⁻¹ ≤ 2 * (F.δ d.w S)⁻¹ := by
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ hu ht,one_mul]
    exact he
  rw [hH,frequency,frequency,Real.rpow_neg_eq_inv_rpow,Real.rpow_neg_eq_inv_rpow]
  constructor
  · positivity
  calc
    _ ≤ a * (2 * (F.δ d.w S)⁻¹) ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hinv d.geometry.exponent) ha
    _ ≤ a * (2 * ((F.δ d.w S)⁻¹) ^ α) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) d.exponent) (by positivity)) ha
    _ = _ := by ring

/-- An independent linearity step used before the split-field bound,
with no assumption on the velocity error. -/
theorem subtract (d : Data h F) {k : Point → Point} (hki : Integrable k)
    (t : Icc 0 S) (z : Point) :
    Kernel.convolve k (signed d t) z =
    Kernel.convolve k (fun y => d.q (d.label t y)) z - Kernel.convolve k (d.W t) z := by
  have hi : Integrable (fun y => d.q (d.label t (z-y)) • k y) :=
    hki.bdd_smul 1
      (((d.q_cont.comp (continuousOn_univ.mp (d.label_cont.uncurry_left t.val t.property))).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (fun y => by
        simp only [Real.norm_eq_abs,Function.comp_apply]
        exact (abs_of_nonneg (d.q_unit _).1).trans_le (d.q_unit _).2))
  have hw : Integrable (fun y => d.W t (z-y) • k y) :=
    hki.bdd_smul 1
      (((continuousOn_univ.mp (d.W_cont.uncurry_left t.val t.property)).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (fun y => by
        simp only [Real.norm_eq_abs,Function.comp_apply]
        exact (abs_of_nonneg (d.W_unit _ t.property _).1).trans_le (d.W_unit _ t.property _).2))
  unfold Kernel.convolve
  rw [← integral_sub hi hw]
  simp only [signed,sub_smul]

theorem local_box (d : Data h F) (t : Icc 0 S) {z : Point}
    (hz : z ∈ CenterCell.box (aspect F d.Q t) (2*d.D)) :
    ‖z‖ ≤ R d / 2 :=
  (CenterCell.box_sup_bound (d.geometry.lower t.property) (d.geometry.upper t.property) hz).trans
    (CenterCell.radius_fits d.geometry.size.le (by linarith [d.large]))

/-- Cancel the unprojected external and rough velocities against the
two terms of the comparison field. -/
theorem cancel (d : Data h F) (t : Icc 0 S) {z : Point} (hz : ‖z‖ ≤ R d / 2)
    {k : Point → Point} (hki : Integrable k) {ν : ℝ} {U : Point}
    (hu : d.U t z = U + ν • Kernel.convolve k (d.W t) z)
    (hv : F.residual d.w u t z = U +
      ν • Kernel.convolve k (fun y => d.q (d.label t y)) z +
      (ν * d.ε) • Kernel.convolve k (outside d t) z) :
    d.V t z = ν • Kernel.convolve k (signed d t) z +
      (ν * d.ε) • Kernel.convolve k (outside d t) z := by
  apply add_left_cancel (a := d.U t z)
  rw [← d.split t t.property z hz,hv,hu,subtract d hki t z,smul_sub]
  abel

/-- The approximation has two parts. The first is taken in the moving
rectangles, and the second is the field induced by the same profile W
as in the initial comparison. -/
def external {b : Parameters} (v : Family b S) (x : b.space) {C : ℝ} {j : ℕ}
    (m : Family.Frame b S C j) (P : b.space × Icc 0 S → Mat)
    (O B : StripRegions.Rect (b.space × Icc 0 S)) (ρ : ℝ → ℝ) (l γ : ℝ)
    (t : Icc 0 S) (z : Point) : Point :=
  StripRemainder.raw v j P O B ρ l (x,t) z +
    Kernel.convolve (HeatAnalytic.plane b.α) (v.source m γ (x,t)) z

section Physical

variable {b : Parameters} {j : ℕ} {C : ℝ} {v : Family b S} {x : b.space}
  {m : Family.Frame b S C j} {P : b.space × Icc 0 S → Mat}
  {O B : StripRegions.Rect (b.space × Icc 0 S)} {d : Data (v.solves x) F}

/-- Agreement with the data of the fixed point, before cancelling any
of the terms in the comparison. In particular there is no assumption
about the form of V. Only strips up to j are needed in the plateau. -/
structure Joined (v : Family b S) (x : b.space) (m : Family.Frame b S C j)
    (P : b.space × Icc 0 S → Mat)
    (O B : StripRegions.Rect (b.space × Icc 0 S)) (ρ : ℝ → ℝ)
    (d : Data (v.solves x) F) : Prop where
  scale : d.l = b.L j
  size : d.Q = Real.exp (Real.log (b.L j ^ (5/4 : ℝ)) ^ 2)
  strip : d.q = profile x (j+1)
  tail : d.p = VelocityPhysical.normalized x j
  relative : d.ε = VelocitySplit.mass x (j+1) / b.amplitude x (j+1)
  terminal : d.H = frequency d (b.amplitude x (j+1)) S
  matrix : ∀ t, P (x,t) = M t
  older : ∀ t, O.forward (x,t) = B.forward (x,t)
  width : ∀ t, B.δ (x,t) = F.δ (b.width j) t
  axis : ∀ t, B.e (x,t) = F.e t
  source_width : ∀ t, B.δ (x,t) = m.δ (x,t)
  source_rotation : ∀ t, rotation (B.e (x,t)) = m.O (x,t)
  horizontal : ∀ t, B.r (x,t) = 2 * Widths.Rb b.α (b.L j)
  vertical : ∀ t, B.s (x,t) = 2*d.γ
  plateau : ∀ t, ∀ y ∈ O.region (x,t), v.centeredSum j (x,t) y = 0
  field : ∀ t : Icc 0 S, ∀ z : Point, ‖z‖ ≤ R d / 2 →
    d.U t z = external v x m P O B ρ (length d) d.γ t z +
      frequency d (b.amplitude x (j+1)) t • Kernel.convolve
        (cutoff d (HeatKernel.coefficient b.α) ρ) (d.W t) z

namespace Joined

variable (a : Joined v x m P O B ρ d)
include a

theorem width_eq : d.w = b.width j := by rw [d.w_eq,a.scale]; rfl

theorem radius_eq : R d = Widths.Rb b.α (b.L j) := by
  rw [R,d.D_eq,a.scale,a.size]
  rfl

theorem label_eq (t : Icc 0 S) : VelocityPhysical.label F v x t j = d.label t := by
  unfold VelocityPhysical.label Data.label
  rw [a.width_eq]

theorem rate_eq (t : Icc 0 S) :
    VelocityPhysical.rate F x t j = frequency d (b.amplitude x (j+1)) t := by
  rw [frequency,a.width_eq]
  rfl

theorem mask_eq : StripSource.region d.γ (Widths.Rb b.α (b.L j)) = N d := by
  rw [← a.radius_eq]
  rfl

theorem physical (ha : StripData.Conclusions b) (hα : 0 < b.α) (h1 : b.α < 1)
    (hc : HeatCutoff.Cutoff ρ Cρ) (t : Icc 0 S) {z : Point} (hz : ‖z‖ ≤ R d / 2) :
    F.residual d.w (v.u x) t z = external v x m P O B ρ (length d) d.γ t z +
      frequency d (b.amplitude x (j+1)) t • Kernel.convolve
        (cutoff d (HeatKernel.coefficient b.α) ρ) (fun y => d.q (d.label t y)) z +
      (frequency d (b.amplitude x (j+1)) t * d.ε) • Kernel.convolve
        (cutoff d (HeatKernel.coefficient b.α) ρ) (outside d t) z := by
  have hcell : 2 * B.δ (x,t) * (2 * Widths.Rb b.α (b.L j)) ≤ Real.pi/2 := by
    rw [a.width t,← a.width_eq,← a.radius_eq]
    exact frame_cell d t
  have hr := radius_base d
  have hγ : d.γ ≤ Widths.Rb b.α (b.L j) := by
    rw [← a.radius_eq]
    linarith only [d.gap_small,hr.1,hr.2]
  have hd : length d ≤ 2 * Widths.Rb b.α (b.L j) := by
    rw [← a.radius_eq,length]
    linarith only [ComparisonSmall.scale_gap d,hr.1,hr.2]
  have hζ : ‖z‖ ≤ 2 * Widths.Rb b.α (b.L j) := by
    rw [← a.radius_eq]
    linarith only [hz,hr.1,hr.2]
  have H := VelocityPhysical.pointwise F v x t P O B m d.γ ha hα h1 hc (a.matrix t)
    (a.older t) (a.width t) (a.axis t) (a.source_width t) (a.source_rotation t)
    (a.horizontal t) (a.vertical t) (a.plateau t) hcell hγ d.geometry.gap_pos hd hζ
  rw [← a.width_eq,a.rate_eq,a.mask_eq,← a.relative,← a.strip,← a.tail,a.label_eq] at H
  exact H

theorem formula (ha : StripData.Conclusions b) (hα : 0 < b.α) (h1 : b.α < 1)
    (hc : HeatCutoff.Cutoff ρ Cρ) (r : ℝ) (hr : r ∈ Icc 0 S)
    (z : Point) (hz : z ∈ CenterCell.box (aspect F d.Q r) (2*d.D)) :
    d.V r z = frequency d (b.amplitude x (j+1)) r • Kernel.convolve
      (cutoff d (HeatKernel.coefficient b.α) ρ) (signed d r) z +
      (frequency d (b.amplitude x (j+1)) r * d.ε) • Kernel.convolve
      (cutoff d (HeatKernel.coefficient b.α) ρ) (outside d r) z := by
  let t : Icc 0 S := ⟨r,hr⟩
  have hki : Integrable (cutoff d (HeatKernel.coefficient b.α) ρ) :=
    Kernel.velocity_integrable b.α _ hα h1 (hc.smooth.of_le (by simp))
      (fun r h => hc.support r h.le) (inv_pos.mpr d.geometry.gap_pos)
  have hl := local_box d t hz
  exact cancel d t hl hki (a.field t z hl) (a.physical ha hα h1 hc t hl)

end Joined

end Physical

/-- The constant is chosen before the initial scale, the family x, or
the index of any particular strip. -/
def Uniform (α : ℝ) (ρ : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ {b : Parameters}, b.α = α → StripData.Conclusions b →
    ∀ {S : ℝ} {M : ℝ → Mat} {F : Frame S M} {j : ℕ} {C : ℝ}
      {v : Family b S} {x : b.space} {m : Family.Frame b S C j}
      {P : b.space × Icc 0 S → Mat} {O B : StripRegions.Rect (b.space × Icc 0 S)}
      {d : Data (v.solves x) F},
      Joined v x m P O B ρ d → 2 * stripConst b.α K ≤ d.C →
      Regular d (cutoff d (HeatKernel.coefficient b.α) ρ)
        (frequency d (b.amplitude x (j+1))) K

theorem uniform (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ Cρ) :
    ∃ K : ℝ, 0 < K ∧ Uniform α ρ K := by
  obtain ⟨K,hK,h⟩ := regular_of_cutoff hα h1 (HeatKernel.coefficient α)
    (hc.smooth.of_le (by simp)) (fun r h => hc.support r h.le)
  refine ⟨K,hK,?_⟩
  intro b he ha S M F j C v x m P O B d a hC
  subst α
  exact h d _ hC (frequency_bound d (ha.amplitudes x (j+1)).le a.terminal)
    (a.formula ha hα h1 hc)

/-- Both estimates in ou:C3 for the physical strip and its normalized
tail. The hypotheses concern the previous strips, the unprojected
comparison field, and the input to the comparison recurrence. -/
theorem comparison {b : Parameters} {j : ℕ} {C K : ℝ}
    {v : Family b S} {x : b.space} {m : Family.Frame b S C j}
    {P : b.space × Icc 0 S → Mat} {O B : StripRegions.Rect (b.space × Icc 0 S)}
    {d : Data (v.solves x) F} (hu : Uniform b.α ρ K)
    (ha : StripData.Conclusions b) (a : Joined v x m P O B ρ d)
    (hC : 2 * stripConst b.α K ≤ d.C) (t : Icc 0 S) :
    F.δ d.w t ^ 2 * (∫ z in CenterCell.box (aspect F d.Q t) d.D,
      |v.strip (j+1) (x,t) (F.A d.w t z) - d.W t z|) ≤ Real.exp (-d.E) ∧
    d.ε * (F.δ d.w t ^ 2 *
      (∫ z in CenterCell.box (aspect F d.Q t) d.D ∩ {z : Point | 2*d.γ < |z.2|},
        (VelocitySplit.mass x (j+1))⁻¹ * v.tail (j+1) (x,t) (F.A d.w t z))) ≤
      Real.exp (-d.E) := by
  have he (z : Point) :
      |v.strip (j+1) (x,t) (F.A d.w t z) - d.W t z| = d.error t z := by
    rw [← scalar_strip v x j d a.strip t,scalar_label]; rfl
  have ht (z : Point) :
      (VelocitySplit.mass x (j+1))⁻¹ * v.tail (j+1) (x,t) (F.A d.w t z) = d.mass t z := by
    rw [a.width_eq,VelocityPhysical.tail_label,a.label_eq,← a.tail]
    rfl
  simp only [he,ht]
  exact (hu rfl ha a hC).toSplit.comparison t

end Gsqg.ComparisonSplit
