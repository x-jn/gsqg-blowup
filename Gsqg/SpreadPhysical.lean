module

public import Gsqg.Spread
public import Gsqg.HeatCutoff
public import Gsqg.TrajectoryBox
public import Gsqg.VelocitySplit
public import Gsqg.OldStrips
public import Gsqg.StripMap

@[expose] public section

/-!
# Physical input to the vertical-spreading iteration

Lemma 6.19 (`ou:spread`). We work on the rotated lift of the central
period cell. The two powers of the length scale in its Jacobian are kept
separate from the power entering the velocity. The norm on pairs is the
maximum norm. The factor two in the comparison kernel pays for applying
the transpose of the rotation to a vector in this norm.
-/

noncomputable section
open MeasureTheory Set Real Metric
open scoped Real
namespace Gsqg.SpreadPhysical

open MovingFrame HeatVelocity Spread

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {α δ r R C B : ℝ} {e x z : Point} {f : Field}

def A (δ : ℝ) (e : Point) : Mat := δ • rotation e

theorem radius_A (he : dot e e = 1) (hd : 0 < δ) (x : Point) :
    Kernel.radius (A δ e x) = δ * Kernel.radius x := by
  have h := HeatCutoff.transpose_radius he (rotation e x)
  rw [transpose_rotation he] at h
  change Kernel.radius (δ • (rotation e x)) = _
  rw [Kernel.radius_smul hd, ← h]

theorem A_norm (he : dot e e = 1) (hd : 0 < δ) :
    ‖A δ e‖ ≤ 2 * δ := by
  refine (A δ e).opNorm_le_bound (by positivity) fun z => ?_
  refine (Kernel.norm_le_radius _).trans ?_
  rw [radius_A he hd, mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Kernel.radius_le _) hd.le

theorem A_small (he : dot e e = 1) (hd : 0 < δ) (hx : ‖x‖ ≤ r)
    (hr : 2 * δ * r ≤ π / 2) : ‖A δ e x‖ ≤ π / 2 :=
  ((A δ e).le_opNorm x).trans
    ((mul_le_mul (A_norm he hd) hx (norm_nonneg _) (by positivity)).trans hr)

/-- Comparison kernel before the output rotation. -/
def scaled (α δ : ℝ) (e z : Point) : Point := (2 * δ ^ (1+α)) • kernel α (A δ e z)

/-- Clipping at the period cell is performed in physical coordinates. -/
def clipped (δ : ℝ) (e : Point) (f : Field) (z : Point) := cell.indicator f (A δ e z)

def packet (α δ : ℝ) (e : Point) (f : Field) (x z : Point) :=
  clipped δ e f z • scaled α δ e (x-z)

theorem scaled_packet (he : dot e e = 1) (hd : 0 < δ) (α : ℝ) (f : Field) (x : Point) :
    (∫ z, packet α δ e f x z) =
      (2 * δ ^ (α-1)) • TorusKernel.velocity (kernel α) f (A δ e x) := by
  let g : Point → Point := cell.indicator (fun y => f y • kernel α (A δ e x - y))
  have hO : LinearMap.det (rotation e).toLinearMap = 1 := rotation_det he
  have hm := (CenterCell.frame_measure hd hO).integral_comp
    (CenterCell.frame hd hO).measurableEmbedding g
  rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg δ)] at hm
  change δ^2 • (∫ z, g (A δ e z)) = ∫ z, g z at hm
  have hcell : MeasurableSet cell := TorusKernel.cell_eq.symm ▸ measurableSet_closedBall
  have hvel : TorusKernel.velocity (kernel α) f (A δ e x) = ∫ z, g z :=
    (integral_indicator hcell).symm
  have heq (z : Point) : packet α δ e f x z = (2 * δ ^ (1+α)) • g (A δ e z) := by
    unfold packet scaled clipped g
    rw [map_sub]
    by_cases hz : A δ e z ∈ cell
    · rw [indicator_of_mem hz, indicator_of_mem hz, smul_comm]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_smul, smul_zero]
  have hscale : 2 * δ ^ (α-1) * δ^2 = 2 * δ ^ (1+α) := by
    rw [mul_assoc, ← Real.rpow_two, ← Real.rpow_add hd, show α-1+2 = 1+α by ring]
  simp_rw [heq]
  rw [integral_smul, hvel, ← hm, ← mul_smul, hscale]

theorem packet_measurable (hα : 0 < α) (h1 : α < 1) (hf : Measurable f)
    (δ : ℝ) (e x : Point) : Measurable (packet α δ e f x) := by
  have hcell : MeasurableSet cell := TorusKernel.cell_eq.symm ▸ measurableSet_closedBall
  have hm : Measurable (clipped δ e f) :=
    (hf.indicator hcell).comp (A δ e).continuous.measurable
  have hk : Measurable (scaled α δ e) :=
    (measurable_const (a := 2 * δ ^ (1+α))).smul ((kernel_measurable hα h1).comp (A δ e).continuous.measurable)
  exact hm.smul (hk.comp (measurable_const.sub measurable_id))

theorem clipped_bound (hb : ∀ y, ‖f y‖ ≤ 1) (δ : ℝ) (e z : Point) :
    ‖clipped δ e f z‖ ≤ 1 := by
  unfold clipped
  by_cases h : A δ e z ∈ cell
  · rw [indicator_of_mem h]
    exact hb _
  · rw [indicator_of_notMem h, norm_zero]
    exact zero_le_one

theorem clipped_mem (h : clipped δ e f z ≠ 0) :
    ‖A δ e z‖ ≤ π ∧ f (A δ e z) ≠ 0 := by
  have hz : A δ e z ∈ cell := by
    by_contra he
    exact h (indicator_of_notMem he _)
  refine ⟨mem_closedBall_zero_iff.mp (TorusKernel.cell_eq ▸ hz), ?_⟩
  rwa [clipped, indicator_of_mem hz] at h

theorem packet_bound (he : dot e e = 1) (hd : 0 < δ) (hC : 0 ≤ C)
    (hsize : ∀ w : Point, ‖w‖ ≤ 3*π/2 → ‖kernel α w‖ ≤ C * Kernel.singular α w)
    (hb : ∀ y, ‖f y‖ ≤ 1) (hx : ‖A δ e x‖ ≤ π / 2) (z : Point) :
    ‖packet α δ e f x z‖ ≤ (2 * C) * Kernel.singular α (x-z) := by
  by_cases h : clipped δ e f z = 0
  · rw [packet, h, zero_smul, norm_zero]
    exact mul_nonneg (by positivity) (Kernel.singular_nonneg _ _)
  have hu : ‖A δ e (x-z)‖ ≤ 3*π/2 := by
    rw [map_sub]
    linarith [(clipped_mem h).1, norm_sub_le (A δ e x) (A δ e z)]
  rw [packet, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (clipped_bound hb δ e z)).trans ?_
  rw [scaled, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * δ ^ (1+α))]
  refine (mul_le_mul_of_nonneg_left (hsize _ hu) (by positivity)).trans_eq ?_
  have hpow : δ ^ (1+α) * δ ^ (-1-α) = 1 := by
    rw [← Real.rpow_add hd, show 1+α+(-1-α) = 0 by ring, Real.rpow_zero]
  have hnn : 0 ≤ Kernel.radius (x-z) := Real.sqrt_nonneg _
  rw [Kernel.singular, radius_A he hd, Real.mul_rpow hd.le hnn, Kernel.singular]
  linear_combination 2 * C * (Kernel.radius (x-z)) ^ (-1-α) * hpow

theorem packet_integrable (hα : 0 < α) (h1 : α < 1) (he : dot e e = 1)
    (hd : 0 < δ) (hC : 0 ≤ C)
    (hsize : ∀ w : Point, ‖w‖ ≤ 3*π/2 → ‖kernel α w‖ ≤ C * Kernel.singular α w)
    (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 1) (hx : ‖A δ e x‖ ≤ π / 2) :
    Integrable (packet α δ e f x) := by
  let L := ‖x‖ + (2*π) / δ + 1
  refine (((Kernel.near_integrable h1 L).comp_sub_left x).const_mul (2*C)).mono'
    (packet_measurable hα h1 hf δ e x).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun z => ?_
  by_cases hz : clipped δ e f z = 0
  · rw [packet, hz, zero_smul, norm_zero]
    exact mul_nonneg (by positivity) (Kernel.near_nonneg _ _ _)
  have hs := (Kernel.radius_le (A δ e z)).trans
    (mul_le_mul_of_nonneg_left (clipped_mem hz).1 two_pos.le)
  rw [radius_A he hd] at hs
  have hz' : ‖z‖ ≤ (2*π)/δ := by
    rw [le_div_iff₀ hd, mul_comm]
    exact (mul_le_mul_of_nonneg_left (Kernel.norm_le_radius z) hd.le).trans hs
  have hl : ‖x-z‖ < L := by unfold L; linarith [norm_sub_le x z]
  change _ ≤ 2 * C * Kernel.near α L (x-z)
  rw [Kernel.near, indicator_of_mem (mem_ball_zero_iff.mpr hl)]
  exact (packet_bound he hd hC hsize hb hx z).trans
    (mul_le_mul_of_nonneg_left (Kernel.singular_le_maxNorm hα _) (by positivity))

/-- The off-axis gradient bound, with constants independent of δ.
On the entire comparison segment the physical displacement from -A z
is at most π/2. In the strip coordinates the segment stays at distance
at least ‖z‖/2 from the singularity. -/
theorem scaled_difference (hα : 0 < α) (he : dot e e = 1) (hd : 0 < δ)
    (hB : 0 ≤ B)
    (hgrad : ∀ w : Point, w ≠ 0 → ‖w‖ ≤ 3*π/2 →
      DifferentiableAt ℝ (kernel α) w ∧
      ‖fderiv ℝ (kernel α) w‖ ≤ B * Kernel.radius w ^ (-2-α))
    (hx : ‖x‖ ≤ r) (hr : 2 * δ * r ≤ π / 2) (hz : ‖A δ e z‖ ≤ π)
    (hl : 4*r < ‖z‖) :
    ‖scaled α δ e (x-z) - scaled α δ e (-z)‖ ≤
      (4 * B * (1/2 : ℝ) ^ (-2-α)) * r * ‖z‖ ^ (-2-α) := by
  have hr0 := (norm_nonneg _).trans hx
  have hz0 : 0 < ‖z‖/2 := by linarith
  let D := closedBall (-z) r
  let k := kernel α ∘ A δ e
  have hseg (w : Point) (hw : w ∈ D) :
      δ * (‖z‖ / 2) ≤ Kernel.radius (A δ e w) ∧ ‖A δ e w‖ ≤ 3*π/2 := by
    have hdist := mem_closedBall.mp hw
    rw [dist_eq_norm] at hdist
    constructor
    · rw [radius_A he hd]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (Kernel.norm_le_radius w)) hd.le
      have hp := (norm_sub_norm_le (-z) w).trans_eq (norm_sub_rev _ _)
      rw [norm_neg] at hp
      linarith
    · have hsm := A_small he hd hdist hr
      rw [map_sub, map_neg] at hsm
      have hh := norm_sub_norm_le (A δ e w) (-A δ e z)
      rw [norm_neg] at hh
      linarith
  have hdiff (w : Point) (hw : w ∈ D) :
      DifferentiableAt ℝ k w ∧
      ‖fderiv ℝ k w‖ ≤ B * (δ * (‖z‖/2)) ^ (-2-α) * (2*δ) := by
    obtain ⟨hlo,hhi⟩ := hseg w hw
    have hn : A δ e w ≠ 0 := by
      intro h
      rw [h] at hlo
      have hpos := (mul_pos hd hz0).trans_le hlo
      simp [Kernel.radius] at hpos
    obtain ⟨hd',hb⟩ := hgrad _ hn hhi
    have hder := hd'.hasFDerivAt.comp w (A δ e).hasFDerivAt
    refine ⟨hder.differentiableAt, ?_⟩
    unfold k
    rw [hder.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hb.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (mul_pos hd hz0) hlo (by linarith)) hB))
        (A_norm he hd) (norm_nonneg _) (by positivity))
  have hx' : x-z ∈ D := by
    rw [show D = closedBall (-z) r from rfl, mem_closedBall, dist_eq_norm, sub_neg_eq_add,
      sub_add_cancel]
    exact hx
  have hm := (convex_closedBall (-z) r).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (hdiff w hw).1) (fun w hw => (hdiff w hw).2) (mem_closedBall_self hr0) hx'
  rw [sub_neg_eq_add, sub_add_cancel] at hm
  rw [scaled, scaled, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * δ^(1+α))]
  refine (mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hx (by positivity)))
    (by positivity : 0 ≤ 2 * δ^(1+α))).trans_eq ?_
  have hpow : δ ^ (1+α) * δ ^ (-2-α) * δ = 1 := by
    rw [← Real.rpow_add hd, ← Real.rpow_add_one hd.ne',
      show 1+α+(-2-α)+1 = 0 by ring, Real.rpow_zero]
  rw [Real.mul_rpow hd.le hz0.le, show ‖z‖/2 = 1/2 * ‖z‖ by ring,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) (norm_nonneg _)]
  linear_combination 4 * B * (1/2 : ℝ)^(-2-α) * r * ‖z‖ ^ (-2-α) * hpow

def outer (α δ : ℝ) (e : Point) (f : Field) (x : Point) (r : ℝ) :=
  (closedBall (0 : Point) (4*r))ᶜ.indicator
    (fun z => packet α δ e f x z - packet α δ e f 0 z)

/-- The kernel at zero contributes exactly zero on the symmetric complement
of the near box. The rotated cell is retained in both integrals. -/
theorem split_packet (α δ : ℝ) (e : Point) (f : Field) (x : Point) (r : ℝ)
    (hf : ∀ z, f (-z) = f z)
    (hx : Integrable (packet α δ e f x)) (h0 : Integrable (packet α δ e f 0)) :
    (∫ z, packet α δ e f x z) =
      (∫ z in closedBall (0 : Point) (4*r), packet α δ e f x z) +
      ∫ z, outer α δ e f x r z := by
  let N := closedBall (0 : Point) (4*r)
  let F := Nᶜ.indicator (packet α δ e f 0)
  have hclip (z : Point) : clipped δ e f (-z) = clipped δ e f z := by
    simp only [clipped, map_neg, indicator, TorusKernel.cell_eq, mem_closedBall_zero_iff,
      norm_neg, hf]
  have hodd (z : Point) : F (-z) = -F z := by
    have heq : packet α δ e f 0 (-z) = -packet α δ e f 0 z := by
      rw [packet, packet, hclip, zero_sub, zero_sub, scaled, scaled, map_neg, kernel_odd,
        smul_neg, smul_neg]
    by_cases h : z ∈ Nᶜ
    · have h' : -z ∈ Nᶜ := by simpa [N,mem_closedBall_zero_iff] using h
      simp only [F, indicator_of_mem h', indicator_of_mem h, heq]
    · have h' : -z ∉ Nᶜ := by simpa [N,mem_closedBall_zero_iff] using h
      simp only [F, indicator_of_notMem h', indicator_of_notMem h, neg_zero]
  have heq : (∫ z, F z) = -(∫ z, F z) := by
    calc
      _ = ∫ z, F (-z) := (integral_neg_eq_self F volume).symm
      _ = _ := by simp_rw [hodd]; rw [integral_neg]
  have hz : (∫ z in Nᶜ, packet α δ e f 0 z) = 0 := by
    rw [← integral_indicator measurableSet_closedBall.compl]
    have h : (2 : ℝ) • (∫ z, F z) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp heq
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  change _ = (∫ z in N, packet α δ e f x z) + ∫ z, Nᶜ.indicator _ z
  rw [integral_indicator measurableSet_closedBall.compl,
    integral_sub hx.integrableOn h0.integrableOn, hz, sub_zero,
    integral_add_compl measurableSet_closedBall hx]

variable {U : Set Point}

theorem height_bound (hU : 0 ∈ U) {z : Point} (hz : z ∈ U) (hz' : ‖z‖ ≤ r) :
    |z.2| ≤ height U r :=
  (height_spec hU ((norm_nonneg _).trans hz')).1.1 ⟨z, hz, hz', rfl⟩

/-- The near square only sees the strip of height Y(4r). Its true width,
rather than r, pays for the singular integral. -/
theorem near_bound (hα : 0 < α) (h1 : α < 1) (he : dot e e = 1) (hd : 0 < δ)
    (hC : 0 ≤ C)
    (hsize : ∀ w : Point, ‖w‖ ≤ 3*π/2 → ‖kernel α w‖ ≤ C * Kernel.singular α w)
    (hb : ∀ y, ‖f y‖ ≤ 1) (hx : ‖A δ e x‖ ≤ π / 2)
    (hU : 0 ∈ U) (hs : ∀ z, f (A δ e z) ≠ 0 → z ∈ U) :
    ‖∫ z in closedBall (0 : Point) (4*r), packet α δ e f x z‖ ≤
      (2 * C * (8 / (1-α) + 4 * (1 + 1/α))) * height U (4*r) ^ (1-α) := by
  let b := height U (4*r)
  have hbnd (z : Point) (hz : z ∈ closedBall (0 : Point) (4*r)) (hz' : clipped δ e f z ≠ 0) :
      |z.2| ≤ b := height_bound hU (hs z (clipped_mem hz').2) (mem_closedBall_zero_iff.mp hz)
  by_cases hp : 0 < b
  · let D := {w : Point | |w.2 - x.2| ≤ b}
    have hm : MeasurableSet D :=
      measurableSet_le (continuous_snd.sub continuous_const).abs.measurable measurable_const
    let G := D.indicator (Kernel.singular α)
    obtain ⟨hg,hgb⟩ := Kernel.strip_mass hα h1 hp x.2
    have hi : Integrable G := (integrable_indicator_iff hm).mpr hg
    have hin := (hi.comp_sub_left x).const_mul (2*C)
    have hnn (w : Point) : 0 ≤ G w := indicator_nonneg (fun _ _ => Kernel.singular_nonneg _ _) _
    have hmajor : ∀ᵐ z ∂volume.restrict (closedBall (0:Point) (4*r)),
        ‖packet α δ e f x z‖ ≤ 2*C*G (x-z) := by
      filter_upwards [self_mem_ae_restrict measurableSet_closedBall] with z hz
      by_cases h : clipped δ e f z = 0
      · rw [packet,h,zero_smul,norm_zero]
        exact mul_nonneg (by positivity) (hnn _)
      have hmem : x-z ∈ D := by
        change |x.2 - z.2 - x.2| ≤ b
        rw [show x.2 - z.2 - x.2 = -z.2 by ring, abs_neg]
        exact hbnd z hz h
      rw [show G (x-z) = _ from indicator_of_mem hmem (Kernel.singular α)]
      exact packet_bound he hd hC hsize hb hx z
    refine (norm_integral_le_of_norm_le hin.integrableOn hmajor).trans
      ((setIntegral_le_integral hin (.of_forall (fun z =>
        mul_nonneg (by positivity) (hnn (x-z))))).trans ?_)
    rw [integral_const_mul, integral_sub_left_eq_self]
    unfold G
    rw [integral_indicator hm, mul_assoc (2*C)]
    exact mul_le_mul_of_nonneg_left hgb (by positivity)
  · have hzero : ∀ᵐ z ∂volume.restrict (closedBall (0:Point) (4*r)), packet α δ e f x z = 0 := by
      have hne : ∀ᵐ z : Point, z.2 ≠ 0 :=
        Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0)
      filter_upwards [self_mem_ae_restrict measurableSet_closedBall, ae_restrict_of_ae hne] with z hz hn
      have h : clipped δ e f z = 0 := by
        by_contra h
        exact hp ((abs_pos.mpr hn).trans_le (hbnd z hz h))
      rw [packet, h, zero_smul]
    rw [integral_eq_zero_of_ae hzero, norm_zero]
    have hpow : 0 ≤ height U (4*r) ^ (1-α) := by
      by_cases hr : 0 ≤ 4*r
      · exact Real.rpow_nonneg (height_spec hU hr).2.1 _
      · have hem : heights U (4*r) = ∅ := by
          apply eq_empty_of_forall_notMem
          rintro _ ⟨z, _, hz, _⟩
          exact hr ((norm_nonneg _).trans hz)
        rw [height, hem, Real.sSup_empty]
        exact Real.rpow_nonneg le_rfl _
    have := sub_pos.mpr h1
    positivity

/-- The cancelled far-field integrand satisfies the support and pointwise
bounds used by the dyadic summation, including the residual tail. -/
theorem outer_bound (hα : 0 < α) (he : dot e e = 1) (hd : 0 < δ)
    (hB : 0 ≤ B)
    (hgrad : ∀ w : Point, w ≠ 0 → ‖w‖ ≤ 3*π/2 →
      DifferentiableAt ℝ (kernel α) w ∧
      ‖fderiv ℝ (kernel α) w‖ ≤ B * Kernel.radius w ^ (-2-α))
    (hb : ∀ y, ‖f y‖ ≤ 1) (hx : ‖x‖ ≤ r) (hr : 2 * δ * r ≤ π / 2)
    (hU : 0 ∈ U) (hs : ∀ z, f (A δ e z) ≠ 0 → z ∈ U)
    (hconst : 4 * B * (1/2 : ℝ) ^ (-2-α) ≤ C) (z : Point)
    (hz : outer α δ e f x r z ≠ 0) :
    4*r ≤ ‖z‖ ∧ ‖outer α δ e f x r z‖ ≤ C*r*‖z‖^(-2-α) ∧
    ∀ a, ‖z‖ ≤ a → a ≤ R → |z.2| ≤ height U a := by
  have h : z ∈ (closedBall (0 : Point) (4*r))ᶜ := by
    by_contra he'
    exact hz (indicator_of_notMem he' _)
  rw [outer, indicator_of_mem h, packet, packet, ← smul_sub, zero_sub] at hz ⊢
  have hz' : clipped δ e f z ≠ 0 := by
    intro h0
    exact hz (by rw [h0,zero_smul])
  obtain ⟨hcell,hf⟩ := clipped_mem hz'
  have hl : 4*r < ‖z‖ := lt_of_not_ge (fun hu => h (mem_closedBall_zero_iff.mpr hu))
  refine ⟨hl.le, ?_, fun a ha _ => height_bound hU (hs z hf) ha⟩
  rw [norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (clipped_bound hb _ _ _)).trans
    ((scaled_difference hα he hd hB hgrad hx hr hcell hl).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hconst ((norm_nonneg _).trans hx)) (by positivity)

/-- Magnitude of the self-induced velocity in the comparison, normalized
by its strip rate ν. -/
def speed (α δ : ℝ) (e : Point) (f : Field) (x : Point) :=
  2 * δ ^ (α-1) * ‖TorusKernel.velocity (kernel α) f (A δ e x)‖

/-- One constant works for every datum, observation radius and frame.
The auxiliary predicate is discharged by `kernel_control` below. -/
def KernelControl (α D : ℝ) : Prop :=
  ∀ {δ r R H u : ℝ} {e x : Point} {f : Field} {U : Set Point},
    0 < δ → dot e e = 1 → 0 ≤ H → ‖x‖ ≤ r → 2 * δ * r ≤ π / 2 →
    Measurable f → (∀ y, ‖f y‖ ≤ 1) → (∀ y, f (-y) = f y) →
    0 ∈ U → (∀ z, f (A δ e z) ≠ 0 → z ∈ U) →
    |u| ≤ 1 + 2*H * speed α δ e f x →
    velocityControl α H D r R (height U) u

/-- The near/far bound in the proof of `ou:rec`, for the periodic heat
kernel of `in:eq`. No assumed shell recurrence or pointwise kernel
estimate enters this statement. -/
theorem kernel_control (hα : 0 < α) (h1 : α < 1) :
    ∃ D, 0 < D ∧ KernelControl α D := by
  obtain ⟨C,hC,hsize⟩ := HeatSize.kernel_size hα h1
  obtain ⟨B,hB,hgrad⟩ := HeatGradient.kernel_gradient hα h1
  obtain ⟨K,hK,hholder⟩ := HeatGradient.velocity_holder hα h1
  let D₁ := 2 * C * (8 / (1-α) + 4 * (1 + 1/α))
  let D₂ := 4 * B * (1/2 : ℝ) ^ (-2-α)
  let D₃ := 2 * K * (2:ℝ) ^ (1-α)
  let D := max D₁ (max D₂ D₃)
  have hsmall := sub_pos.mpr h1
  have hd₁ : D₁ ≤ D := le_max_left _ _
  have hd₂ : D₂ ≤ D := le_max_of_le_right (le_max_left _ _)
  have hd₃ : D₃ ≤ D := le_max_of_le_right (le_max_right _ _)
  refine ⟨D, lt_of_lt_of_le (by unfold D₃; positivity) hd₃, ?_⟩
  intro δ r R H u e x f U hd he hH hx hr hf hb heven hU hs hu
  have hr0 := (norm_nonneg _).trans hx
  have hsm := A_small he hd hx hr
  unfold velocityControl
  split
  · have h0 : ‖A δ e 0‖ ≤ π/2 := by rw [map_zero, norm_zero]; positivity
    have hi := packet_integrable hα h1 he hd hC.le hsize hf hb hsm
    have hi0 := packet_integrable hα h1 he hd hC.le hsize hf hb h0
    have hm : Measurable (outer α δ e f x r) :=
      ((packet_measurable hα h1 hf δ e x).sub
        (packet_measurable hα h1 hf δ e 0)).indicator measurableSet_closedBall.compl
    refine ⟨outer α δ e f x r, hm.aestronglyMeasurable,
      outer_bound hα he hd hB.le hgrad hb hx hr hU hs hd₂, ?_⟩
    refine hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
    rw [show speed α δ e f x = ‖∫ z, packet α δ e f x z‖ by
      rw [scaled_packet he hd, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * δ^(α-1))]
      rfl, split_packet α δ e f x r heven hi hi0]
    have hy := (height_spec hU (by positivity : 0 ≤ 4*r)).2.1
    exact (norm_add_le _ _).trans (add_le_add_left
      ((near_bound hα h1 he hd hC.le hsize hb hsm hU hs).trans
        (mul_le_mul_of_nonneg_right hd₁ (Real.rpow_nonneg hy _))) _)
  · refine hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
    have hv := (hholder f 1 hf.aestronglyMeasurable zero_le_one
      (Filter.Eventually.of_forall hb) heven (A δ e x)).2
    rw [mul_one, radius_A he hd] at hv
    have hl : δ * Kernel.radius x ≤ δ * (2 * r) :=
      mul_le_mul_of_nonneg_left ((Kernel.radius_le _).trans
        (mul_le_mul_of_nonneg_left hx two_pos.le)) hd.le
    have hx0 : 0 ≤ Kernel.radius x := Real.sqrt_nonneg _
    have hpow : δ ^ (α-1) * δ ^ (1-α) = 1 := by
      rw [← Real.rpow_add hd, show α-1+(1-α) = 0 by ring, Real.rpow_zero]
    calc
      _ ≤ 2 * δ ^ (α-1) * (K * (δ * (2 * r)) ^ (1-α)) :=
        mul_le_mul_of_nonneg_left
          (hv.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hl hsmall.le) hK.le)) (by positivity)
      _ = D₃ * r ^ (1-α) := by
        rw [Real.mul_rpow hd.le (mul_nonneg two_pos.le hr0), Real.mul_rpow two_pos.le hr0]
        unfold D₃
        linear_combination 2 * K * (2:ℝ) ^ (1-α) * r ^ (1-α) * hpow
      _ ≤ _ := mul_le_mul_of_nonneg_right hd₃ (Real.rpow_nonneg hr0 _)

section Physical
open StripSpace StripSpace.Parameters StripSource FrameComparison

variable {a : Parameters} {T Q H D L : ℝ} {M : ℝ → Mat} {F : Frame T M}
    {n : ℕ} {p : a.space} {v : Family a T}

/-- Union over physical times of the closed supports of the actual passive
tracer, pulled back to the corresponding moving coordinates. -/
def occupied (v : Family a T) (p : a.space) (F : Frame T M) (n : ℕ) : Set Point :=
  ⋃ t : Icc (0:ℝ) T, tsupport (v.strip (n+1) (p,t) ∘ F.A (a.width n) t)

theorem occupied_zero (h1 : a.α < 1) : 0 ∈ occupied v p F n := by
  let t : Icc (0:ℝ) T := ⟨0,left_mem_Icc.mpr (v.solves p).positive.le⟩
  exact mem_iUnion.mpr ⟨t, TrajectoryBox.support_zero F v p h1.le n t⟩

/-- A scale condition holding for all sufficiently large L₁ suffices both
for the initial support test and for the domain of the kernel estimates.
Here L is D* and the generic R lies in [1,D*]. -/
theorem physical_recurrence
    (G : TrajectoryBox.Control F (v.u p) (a.width n) Q H C L a.α)
    (ha : StripData.Conclusions a) (h1 : a.α < 1)
    (hR : 1 ≤ R) (hRL : R ≤ L)
    (hsmall : 8 * a.width n * (2*Q^4*L) ≤ π)
    (hT : T ≤ Q^(1/10:ℝ)) (hD : 0 < D) (hK : KernelControl a.α D)
    (hc : 3 + 2 * cost a.α D ≤ Q^(11/90:ℝ))
    (hvelocity : ∀ t : Icc (0:ℝ) T, ∀ x : Point, ‖x‖ ≤ 2*Q^4*R →
      |(F.residual (a.width n) (v.u p) t x).2| ≤
      1 + 2*H * speed a.α (F.δ (a.width n) t) (F.e t) (v.strip (n+1) (p,t)) x) :
    ShellRecurrence (height (occupied v p F n)) a.α Q R := by
  have hU : 0 ∈ occupied v p F n := occupied_zero h1
  have hh (b : ℝ) (hb : 1 ≤ b) := height_spec hU (zero_le_one.trans hb)
  have hw : 0 < a.width n := G.width
  have hQ : 1 ≤ Q := by linarith [G.large]
  have hcell : a.width n * (2*Q^4*L) < π := by linarith only [hsmall,pi_pos]
  apply recurrence_of_paths (S := heights (occupied v p F n)) G.exponent h1 hQ hR hT
    G.height G.heightMax hD.le hc (fun b hb _ => (hh b hb).2.1) (fun b hb _ => (hh b hb).1)
  rintro ρ hρ hρ' hmin _ ⟨z, hz, hzr, rfl⟩
  obtain ⟨t,ht⟩ := mem_iUnion.mp hz
  obtain ⟨hy,hy₀,hcont,hder,hint,hpath⟩ := TrajectoryBox.path G hcell hmin
    (hρ'.trans hRL) t ht hzr
  refine ⟨t,t.property,_,(congrArg abs hy.symm).trans_le
    (vertical_integral t.property.1 hy₀ hcont hder hint),?_⟩
  intro u hu
  let s : Icc (0:ℝ) T := ⟨u, hu.1.le, hu.2.trans t.property.2⟩
  let w := X (v.solves p) F (a.width n) t z u
  have hwρ : ‖w‖ ≤ 2 * Q^4 * ρ := hpath u (Ioc_subset_Icc_self hu)
  have hs : 0 < F.δ (a.width n) s := F.δ_pos hw s.property
  have hmul : 0 ≤ 2 * Q^4 := by positivity
  have hδ : F.δ (a.width n) s ≤ 2 * a.width n := by
    have hbound := G.growth 0 (left_mem_Icc.mpr (v.solves p).positive.le) s s.property
    rw [F.g_zero] at hbound
    rw [Frame.δ,div_le_iff₀ (F.positive _ s.property)]
    linarith only [mul_le_mul_of_nonneg_left hbound hw.le]
  have hδρ : 2 * F.δ (a.width n) s * (2*Q^4*ρ) ≤ π / 2 := by
    have hmul' := mul_le_mul (mul_le_mul_of_nonneg_left hδ two_pos.le)
      (mul_le_mul_of_nonneg_left (hρ'.trans hRL) hmul)
      (mul_nonneg hmul (zero_le_one.trans hρ)) (by positivity)
    linarith only [hmul',hsmall]
  have hf : Continuous (v.strip (n+1) (p,s)) :=
    (v.continuous_strip G.exponent h1 ha (n+1)).comp
      ((continuous_const (y := (p,s))).prodMk continuous_id)
  refine hK hs (F.unit _ s.property) G.height hwρ hδρ hf.measurable ?_
    (v.strip_even h1.le _ _) hU ?_
    (hvelocity s w (hwρ.trans (mul_le_mul_of_nonneg_left hρ' hmul)))
  · intro y
    have hval : v.strip (n+1) (p,s) y ∈ Icc (0:ℝ) 1 :=
      (a.stripBounds p.property).range _ _
    exact (Real.norm_of_nonneg hval.1).trans_le hval.2
  · intro y hneq
    exact mem_iUnion.mpr ⟨s, subset_tsupport _ hneq⟩

/-- This is `ou:Y` for the actual family of physical strips. The velocity
input isolates the older and later strips, without assuming any bound on
the self-induced velocity other than its precise contribution. -/
theorem physical_spread
    (G : TrajectoryBox.Control F (v.u p) (a.width n) Q H C L a.α)
    (ha : StripData.Conclusions a) (h1 : a.α < 1)
    (hR : 1 ≤ R) (hRL : R ≤ L)
    (hsmall : 8 * a.width n * (2*Q^4*L) ≤ π)
    (hT : T ≤ Q^(1/10:ℝ)) (hD : 0 < D) (hK : KernelControl a.α D)
    (hc : 3 + 2 * cost a.α D ≤ Q^(11/90:ℝ)) (hQ : threshold a.α ≤ Q)
    (hvelocity : ∀ t : Icc (0:ℝ) T, ∀ x : Point, ‖x‖ ≤ 2*Q^4*R →
      |(F.residual (a.width n) (v.u p) t x).2| ≤
      1 + 2*H * speed a.α (F.δ (a.width n) t) (F.e t) (v.strip (n+1) (p,t)) x)
    (ρ : ℝ) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ R) :
    height (occupied v p F n) ρ ≤
      Q ^ (10 / a.α + 8 * count a.α) * (ρ ^ (a.α/4) + ρ * R ^ (-a.α)) := by
  have hU : 0 ∈ occupied v p F n := occupied_zero h1
  exact spread G.exponent h1 hQ hR
    (fun b hb _ => (height_spec hU (zero_le_one.trans hb)).2)
    (physical_recurrence G ha h1 hR hRL hsmall hT hD hK hc hvelocity) ρ hρ hρ'

open Filter TrajectoryBox

/-- Fixed constants are paid for by the available 11/90 in the exponent,
uniformly in the strip index. -/
theorem shell_scales (α D : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ j : ℕ,
      3 + 2 * cost α D ≤ Scales.Q b (j+1) ^ (11/90 : ℝ) ∧
      threshold α ≤ Scales.Q b (j+1) := by
  filter_upwards [Scales.transport_scales
    (max ((3 + 2 * cost α D)^2) (threshold α))] with b h j
  obtain ⟨hs,ht⟩ := max_le_iff.mp (h j).2.2.2
  have hq := Scales.one_le_Q b (j+1)
  refine ⟨?_, ht.trans (Real.rpow_le_self_of_one_le hq (by norm_num))⟩
  have hsq : (3 + 2 * cost α D)^2 ≤ (Scales.Q b (j+1) ^ (11/90:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast (Scales.Q_pos _ _).le]
    exact hs.trans (Real.rpow_le_rpow_of_exponent_le hq (by norm_num))
  have hpos : 0 < Scales.Q b (j+1) := Scales.Q_pos _ _
  exact le_of_sq_le_sq hsq (by positivity)

/-- The later strips are exponentially cheaper than the largest radius
at which the residual is needed. This pays both the old error and the
entire tail before applying a shell estimate to the current strip. -/
theorem exterior_scales {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ j : ℕ,
      let q := Scales.Q b (j+1)
      let l := Scales.L b j
      let d := outerRadius b j
      exp (-√l/2) + C * exp (-(c/2) * Scales.L b (j+1)) *
        (2 * Scales.H b (j+1)) * (q^5 * d) ≤ 1 := by
  filter_upwards [Scales.Q_le_D (by norm_num : (0:ℝ) < 10)
    (by norm_num : (0:ℝ) < 1) 10, Scales.transport_scales (max 2 (4*C)),
    eventually_ge_atTop 1, eventually_ge_atTop ((1/c)^2)] with b hd hq hb hc' j
  let q := Scales.Q b (j+1)
  let l := Scales.L b j
  let d := outerRadius b j
  have h₀ : 1 ≤ q := Scales.one_le_Q _ _
  have hq₀ : 0 < q := zero_lt_one.trans_le h₀
  have h₁ : q^10 ≤ d := by
    specialize hd j
    rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one] at hd
    exact hd
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp
    ((hq j).2.2.2.trans (Real.rpow_le_self_of_one_le h₀ (by norm_num)))
  have h₂' : 2 ≤ d := h₂.trans ((le_self_pow₀ h₀ (by decide : 10 ≠ 0)).trans h₁)
  have hd₀ : 0 < d := by linarith
  have hH : Scales.H b (j+1) ≤ q^3 := by
    rw [← Real.rpow_natCast]
    exact (Scales.H_bound (zero_lt_one.trans_le hb) _).trans
      (Real.rpow_le_rpow_of_exponent_le h₀ (by norm_num))
  have hl : 1/c ≤ √l := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1/c)]
    exact Real.sqrt_le_sqrt (hc'.trans (Scales.initial_le_L hb _))
  have hsl : √l ≤ c * Scales.L b (j+1) := by
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀' hc).mp hl) (Real.sqrt_nonneg l)
    rw [mul_assoc, Real.mul_self_sqrt (Scales.L_pos (zero_lt_one.trans_le hb) j).le,
      one_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (Scales.L_le_succ hb j) hc.le)
  have hε : exp (-(c/2) * Scales.L b (j+1)) * d^2 ≤ 1 := by
    unfold d
    rw [outerRadius_eq,pow_two,← exp_add,← exp_add,exp_le_one_iff]
    change √(Scales.L b j) ≤ _ at hsl
    linarith [Real.sqrt_nonneg (Scales.L b j)]
  have hold : exp (-√l/2) ≤ 1/2 := by
    have he : 2 ≤ exp (√l/2) := h₂'.trans (by
      unfold d l
      rw [outerRadius_eq,exp_le_exp]
      linarith [Real.sqrt_nonneg (Scales.L b j)])
    rw [neg_div,exp_neg,one_div]
    exact inv_anti₀ (by norm_num) he
  have hlarge : 4*C * Scales.H b (j+1) * (q^5 * d) ≤ d^2 := by
    have hH₀ := Scales.H_pos b (j+1)
    calc
      _ ≤ q * q^3 * (q^5 * d) := by gcongr
      _ = q^9 * d := by ring
      _ ≤ d*d := mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ h₀ (by decide : 9 ≤ 10)).trans h₁) hd₀.le
      _ = _ := (sq _).symm
  have hbound := (mul_le_mul_of_nonneg_left hlarge
    (exp_pos (-(c/2) * Scales.L b (j+1))).le).trans hε
  change exp (-√l/2) + C * exp (-(c/2) * Scales.L b (j+1)) *
    (2 * Scales.H b (j+1)) * (q^5 * d) ≤ 1
  linarith only [hbound,hold]

/-- The Hölder estimates need only the linear part of the frame at a
fixed time, so we can evaluate them on the fixed image of the unit box. -/
def snapshot (a : Parameters) (F : Frame T M) (j : ℕ) (t : Icc (0:ℝ) T) :
    StripRegions.Rect (a.space × Icc 0 T) where
  δ := fun _ => F.δ (a.width j) t
  e := fun _ => F.e t
  r := fun _ => 1
  s := fun _ => 1
  pos := fun _ => F.δ_pos (Real.exp_pos _) t.property
  unit := fun _ => F.unit _ t.property
  width_cont := continuous_const
  axis_cont := continuous_const
  r_cont := continuous_const
  s_cont := continuous_const

/-- The two velocity bounds used in the proof are consequences of the
same decomposition. In the second one only the later and older strips
are absorbed, and the current strip is kept with its exact kernel. -/
theorem split_estimates
    (ha : StripData.Conclusions a) (hα : 0 < a.α) (h1 : a.α < 1) (hC : 0 < C)
    (hbound : VelocitySplit.Bound a C)
    (t : Icc (0:ℝ) T) (x : Point)
    (hR : 1 ≤ R) (hx : ‖x‖ ≤ R)
    (hν : a.amplitude p (n+1) * F.δ (a.width n) t ^ (-a.α) ≤ 2*H)
    (herr : exp (-√(a.L n)/2) + C * exp (-(a.c/2) * a.L (n+1)) * (2*H) * R ≤ 1)
    (hold : ‖TorusKernel.velocity (kernel a.α) (v.centeredSum n (p,t))
      (F.A (a.width n) t x) - M t (F.A (a.width n) t x)‖ ≤
      F.δ (a.width n) t / 2 * exp (-√(a.L n)/2)) :
    ‖F.residual (a.width n) (v.u p) t x‖ ≤ 1 + 4*C*H * ‖x‖ ^ (1-a.α) ∧
    |(F.residual (a.width n) (v.u p) t x).2| ≤
      1 + 2*H * speed a.α (F.δ (a.width n) t) (F.e t) (v.strip (n+1) (p,t)) x := by
  let N := snapshot a F n t
  let z := TorusKernel.velocity (kernel a.α) (v.strip (n+1) (p,t)) (N.forward (p,t) x)
  let U := F.residual (a.width n) (v.u p) t x
  let V := N.inverse (p,t) (a.amplitude p (n+1) • z)
  have hδ := N.pos (p,t)
  have ha₀ := ha.amplitudes p (n+1)
  have hν' : a.amplitude p (n+1) * N.δ (p,t) ^ (-a.α) ≤ 2*H := hν
  obtain ⟨hrest,hfull⟩ := hbound v n N (p,t) (M t) x (b := exp (-√(a.L n)/2)) hold
  have ht : VelocitySplit.mass p (n+1) ≤
      exp (-(a.c/2) * a.L (n+1)) * a.amplitude p (n+1) :=
    (ha.tails p (n+1)).2.2.1 (Nat.succ_ne_zero _)
  have hxx : ‖x‖ ^ (1-a.α) ≤ R :=
    (Real.rpow_le_rpow (norm_nonneg _) hx (sub_nonneg.mpr h1.le)).trans
      (Real.rpow_le_self_of_one_le hR (by linarith))
  constructor
  · refine hfull.trans (add_le_add (exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) two_pos.le))
      (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    refine (mul_le_mul_of_nonneg_left hν' (by positivity : 0 ≤ 2*C)).trans_eq ?_
    ring
  · have hv : ‖V‖ ≤ 2*H * speed a.α (F.δ (a.width n) t)
        (F.e t) (v.strip (n+1) (p,t)) x :=
      VelocitySplit.self_speed N (p,t) a.α z ha₀.le hν'
    have hrem : ‖U-V‖ ≤ 1 := by
      refine hrest.trans (le_trans (add_le_add le_rfl ?_) herr)
      calc
        _ ≤ C * (exp (-(a.c/2) * a.L (n+1)) * a.amplitude p (n+1)) *
            N.δ (p,t) ^ (-a.α) * R := by gcongr
        _ = C * exp (-(a.c/2) * a.L (n+1)) *
            (a.amplitude p (n+1) * N.δ (p,t) ^ (-a.α)) * R := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hν' (by positivity)) (zero_le_one.trans hR)
    refine le_trans (show |U.2| ≤ ‖U‖ by rw [← Real.norm_eq_abs]; exact norm_snd_le _) ?_
    exact (norm_le_norm_sub_add U V).trans (add_le_add hrem hv)

/-- Inputs from the preceding induction stage and the width estimates.
The strip being estimated has zero-based index n+1. The old strips
are exactly indices 0 through n. In particular no trajectory, height,
or velocity bound for the new strip is part of this predicate. -/
structure Hypotheses (v : Family a T) (p : a.space) (F : Frame T M)
    (n : ℕ) (b CH A : ℝ) : Prop where
  continuous : ContinuousOn M (Icc 0 T)
  matrix : ∀ r ∈ Icc 0 T, ‖M r‖ ≤ CH * Scales.H b n
  growth : ∀ r ∈ Icc 0 T, ∀ s ∈ Icc r T, F.g r ≤ Scales.p b n * F.g s
  identified : ∀ t : Icc (0:ℝ) T, M t =
    fderiv ℝ (Synthesis.velocity a.α (v.centeredSum n (p,t))) 0
  older : ∀ t : Icc (0:ℝ) T, ∃ R : ℕ → ℝ, OldStrips.Prefix v (p,t) n R A ∧
    F.δ (a.width n) t ≤ exp (-(9/10)*√(Scales.L b n)) * R n
  rate : ∀ t : Icc (0:ℝ) T, a.amplitude p (n+1) * F.δ (a.width n) t ^ (-a.α)
    ≤ 2 * Scales.H b (n+1)

/-- The actual terminal radius in Lemma 6.19. -/
def maxRadius (b : ℝ) (n : ℕ) := outerRadius b n ^ (3/4:ℝ)

/-- Lemma 6.19 with its full parameter order. The large-base threshold
depends on α, the decay rate, and the two preceding induction constants.
It is chosen before the datum, the solution family, and the index. -/
theorem spread_at_scales {c CH A : ℝ} (hα : 0 < α) (h1 : α < 1) (hc : 0 < c)
    (hCH : 0 ≤ CH) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters},
      a.α = α → a.c = c → a.L = Scales.L b → StripData.Conclusions a →
      ∀ {v : Family a (b^40)} {p : a.space} {M : ℝ → Mat} {F : Frame (b^40) M} {n : ℕ},
      Hypotheses v p F n b CH A →
      let q := Scales.Q b (n+1)
      let R := maxRadius b n
      Control F (v.u p) (a.width n) q (Scales.H b (n+1)) K (outerRadius b n) α ∧
      ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ R →
        height (occupied v p F n) ρ ≤
          q ^ (10 / α + 8 * count α) * (ρ ^ (α/4) + ρ * R ^ (-α)) := by
  obtain ⟨D,hD,hkernel⟩ := kernel_control hα h1
  obtain ⟨C,hC,hbound⟩ := VelocitySplit.uniform_bound hα h1
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [shell_scales α D, exterior_scales hc C, Scales.transport_scales 0,
    uniform_scales hα h1.le (le_refl (0:ℝ)), control_of_M1 hCH hα h1.le (4*C),
    OldStrips.central hα h1 hA] with b hcost hexterior htime hscale hcontrol hcentral
  intro a hαa hca hL ha v p M F n hin
  subst α c
  let q := Scales.Q b (n+1)
  let d := outerRadius b n
  let R := maxRadius b n
  let H := Scales.H b (n+1)
  obtain ⟨_,_,hd',hd'',_,_,_,hcell⟩ := hscale n
  have hq : 1 ≤ q := Scales.one_le_Q _ _
  have hd : 1 ≤ d := by change 1 ≤ outerRadius b n; linarith
  have hR : 1 ≤ R := Real.one_le_rpow hd (by norm_num)
  have hRd : R ≤ d := Real.rpow_le_self_of_one_le hd (by norm_num)
  have h₀ : a.L 0 = b := by rw [hL]; rfl
  have hw : 0 < a.width n := Real.exp_pos _
  have hlarge : 1 ≤ q^5 * d := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) hd
  have hsplit (t : Icc (0:ℝ) (b^40)) (x : Point) (hx : ‖x‖ ≤ q^5*d) :
      ‖F.residual (a.width n) (v.u p) t x‖ ≤ 1 + 4*C*H * ‖x‖ ^ (1-a.α) ∧
      |(F.residual (a.width n) (v.u p) t x).2| ≤
        1 + 2*H * speed a.α (F.δ (a.width n) t) (F.e t) (v.strip (n+1) (p,t)) x := by
    refine split_estimates ha hα h1 hC (hbound rfl ha) t x hlarge hx (hin.rate t) ?_ ?_
    · rw [hL]
      exact hexterior n
    obtain ⟨r,hprefix,hwid⟩ := hin.older t
    have hm := hin.identified t
    rw [← HeatVelocity.velocity_eq_synthesis hα h1
      (OldStrips.centered_smooth v n (p,t))] at hm
    have hdEq : d = OldStrips.outer (Scales.L b n) := by
      rw [show d = outerRadius b n from rfl,outerRadius_eq,OldStrips.outer]
      congr 1
      ring
    rw [hL]
    rw [hdEq] at hx
    exact hcentral rfl h₀ ha hprefix (snapshot a F n t) hwid (M t) hm x hx
  have G := hcontrol n F (v.u p) (a.width n) hw hin.continuous hin.matrix hin.growth
    (fun r hr x hx => (hsplit ⟨r,hr⟩ x hx).1)
  refine ⟨G, physical_spread G ha h1 hR hRd ?_ (htime n).2.1 hD hkernel
    (hcost n).1 (hcost n).2 ?_⟩
  · unfold width
    rw [hL]
    exact hcell
  · intro t x hx
    have hq₂ : 2 ≤ q := by linarith [show 4 ≤ q from G.large]
    have hqq : 2*q^4*R ≤ q^5*d := by
      rw [pow_succ' q 4]
      gcongr
    exact (hsplit t x (hx.trans hqq)).2

/-- Application to the rotated integral in ou:V0. There is no restriction
to the central period cell in this implication. -/
theorem occupied_mem (t : Icc (0:ℝ) T) (N : StripRegions.Rect (a.space × Icc 0 T))
    (hN : N.forward (p,t) = F.A (a.width n) t) (z : Point)
    (hz : v.strip (n+1) (p,t) (N.forward (p,t) z) ≠ 0) :
    z ∈ occupied v p F n := by
  rw [hN] at hz
  exact mem_iUnion.mpr ⟨t, subset_tsupport _ hz⟩

theorem point_bound {b : ℝ} (h1 : a.α < 1)
    (hy : ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ maxRadius b n →
      height (occupied v p F n) ρ ≤ Scales.Q b (n+1) ^ (10 / a.α + 8 * count a.α) *
        (ρ ^ (a.α/4) + ρ * maxRadius b n ^ (-a.α)))
    (t : Icc (0:ℝ) T) (N : StripRegions.Rect (a.space × Icc 0 T))
    (hN : N.forward (p,t) = F.A (a.width n) t) (z : Point)
    (hz : v.strip (n+1) (p,t) (N.forward (p,t) z) ≠ 0)
    (ρ : ℝ) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ maxRadius b n) (hzρ : ‖z‖ ≤ ρ) :
    |z.2| ≤ Scales.Q b (n+1) ^ (10 / a.α + 8 * count a.α) *
      (ρ ^ (a.α/4) + ρ * maxRadius b n ^ (-a.α)) :=
  (height_bound (occupied_zero h1) (occupied_mem t N hN z hz) hzρ).trans (hy ρ hρ hρ')

/-- Substitute the fixed point's amplitude and the actual frame length.
For index zero the product is exactly one. The higher-index identity is
the ν formula from (ou:amp), including the power α. -/
theorem fixed_rate {b c CH N lam : ℝ}
    (o : StripMap.Outputs a c CH) (hr : StripMap.Ready a c CH)
    {x : a.enlarge.space} (hx : Function.IsFixedPt (o.selfmap hr) x)
    (hL : a.L = Scales.L b) (hδ : a.δ = lam/N) (hd : 0 < lam/N)
    (G : ℕ → ℝ → ℝ) (he : ∀ j, o.stretch x j = G j (b^40))
    (t : ℝ) (hg : ∀ j, 0 < G j t) (i : ℕ) :
    a.amplitude x i * Widths.delta b (lam/N) (fun j => G j t) i ^ (-a.α) =
      match i with
      | 0 => 1
      | j+1 => Scales.H b (j+1) * (G j t / G j (b^40)) ^ a.α := by
  cases i with
  | zero =>
    rw [amplitude, hδ, Widths.delta, ← Real.rpow_add hd, add_neg_cancel, Real.rpow_zero]
  | succ j =>
    have hgt : 0 < G j (b^40) := by
      rw [← he]
      exact (exp_pos _).trans_le (o.stretch_spec x j).1
    rw [(o.fixed_data hr hx).2.2 j, StripMap.imageAmplitude, he, width, hL, Widths.delta]
    exact Widths.amplitude_identity (hg j) hgt

/-- Inputs to the spreading estimate at a fixed point. In the previous
induction stage we need exactly the physical plateau for the old strips,
the matrix identity at the origin, and the matrix and frame bounds.
No hypothesis on the support of the current transported strip is used. -/
theorem hypotheses_of_fixed_point {c CH γ d : ℝ} (hα : 0 < α) (h1 : α < 1)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hd : 0 < d) (hCH : 1 ≤ CH) (CN : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters}, a.α = α → a.L = Scales.L b →
    ∀ {N lam : ℝ}, 0 < N → N ≤ b ^ CN → d ≤ lam → a.δ = lam/N → γ * a.δ < π/2 →
    ∀ (o : StripMap.Outputs a c CH) (hr : StripMap.Ready a c CH)
      {p : a.enlarge.space}, Function.IsFixedPt (o.selfmap hr) p →
    ∀ G : ℕ → ℝ → ℝ, (∀ j, o.stretch p j = G j (b^40)) →
      (∀ j, G j 0 = 1) →
      (∀ j t, t ∈ Icc (0:ℝ) (b^40) →
        G j 0 ≤ 2 * G j t ∧ G j t ≤ 2 * G j (b^40)) →
      (∀ j t, t ∈ Icc (0:ℝ) (b^40) → G j t / 2 ≤ G (j+1) t) →
    ∀ {v : Family a.enlarge (b^40)} {M : ℝ → Mat} {F : Frame (b^40) M} {n : ℕ},
      (∀ t ∈ Icc (0:ℝ) (b^40), F.g t = G n t) →
      ContinuousOn M (Icc 0 (b^40)) →
      (∀ t ∈ Icc 0 (b^40), ‖M t‖ ≤ CH * Scales.H b n) →
      (∀ t ∈ Icc 0 (b^40), ∀ s ∈ Icc t (b^40), F.g t ≤ Scales.p b n * F.g s) →
      (∀ t : Icc (0:ℝ) (b^40), M t =
        fderiv ℝ (Synthesis.velocity a.α (v.centeredSum n (p,t))) 0) →
      (∀ t : Icc (0:ℝ) (b^40), ∀ i ≤ n, ∀ z, Kernel.radius z <
        2 * (γ * Widths.delta b (lam/N) (fun j => G j t) i) → v.strip i (p,t) z = 1) →
      Hypotheses v p F n b CH (2 * γ^(-α)) := by
  filter_upwards [Widths.widths hα h1 hγ hγ' hd hCH CN] with b hw
  intro a ha hL N lam hN hN' hlam hδ hπ o hr p hp G he hzero hg hgstep v M F n
    hF hM hM' hF' hid hplateau
  subst α
  have hδ₀ : 0 < lam/N := div_pos (hd.trans_le hlam) hN
  have hR (i : ℕ) : G i (b^40) ≤ exp (CH * Scales.L b i) := by
    rw [← he,← hL]
    exact (o.stretch_spec p i).2
  specialize hw N lam hN hN' hlam G hzero hR hg hgstep
  let δ := fun (t : Icc (0:ℝ) (b^40)) => Widths.delta b (lam/N) (fun j => G j t)
  have hδn (t : Icc (0:ℝ) (b^40)) : F.δ (a.enlarge.width n) t = δ t (n+1) := by
    change a.width n / F.g t = Widths.w (Scales.L b n) / G n t
    rw [width,hF _ t.property,hL]
    rfl
  have hrate (t : Icc (0:ℝ) (b^40)) (i : ℕ) :
      a.enlarge.amplitude p i * (δ t i)^(-a.enlarge.α) ≤
        2 * Scales.H (a.enlarge.L 0) i := by
    have hgt (k : ℕ) : 0 < G k t := by linarith [(hg k t t.property).1, hzero k]
    change a.amplitude p i * (δ t i)^(-a.α) ≤ 2 * Scales.H (a.L 0) i
    unfold δ
    rw [fixed_rate o hr hp hL hδ hδ₀ G he t hgt, hL]
    cases i with
    | zero => norm_num [Scales.L,Scales.H]
    | succ j => exact (hw j _ t.property).2.2.2.2.2
  refine ⟨hM,hM',hF',hid,?_,?_⟩
  · intro t
    refine ⟨fun i => γ * δ t i, OldStrips.prefix_of_widths hγ ?_ ?_ ?_
      (fun i _ => hrate t i) (hplateau t),?_⟩
    · rintro (_|i) _
      · exact hδ₀
      · exact (exp_pos _).trans_le (hw i _ t.property).1
    · rw [hδ] at hπ
      exact hπ
    · intro i _
      exact (hw i _ t.property).2.2.1.trans (hw i _ t.property).2.2.2.1
    · rw [hδn]
      exact (hw n _ t.property).2.2.1
  · intro t
    rw [hδn]
    have hb : a.enlarge.L 0 = b := by change a.L 0 = b; rw [hL]; rfl
    simpa only [hb] using hrate t (n+1)

end Physical
end Gsqg.SpreadPhysical
