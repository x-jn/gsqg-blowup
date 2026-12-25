module

public import Gsqg.ComparisonScales
public import Gsqg.StripGevrey

@[expose] public section

/-!
# The velocity on the central square

Continuity and the vertical-displacement estimate for ou:fint. The rough
source is kept inside its actual rectangle. Its boundary may be a jump.
Only a set of zero planar measure is discarded at each limiting point.
-/

noncomputable section
namespace Gsqg.ComparisonField

open Set Filter Real MeasureTheory Metric Gsqg.MovingFrame Gsqg.StripSource
  Gsqg.StripSpace Gsqg.StripSpace.Parameters Gsqg.ComparisonFlux
open scoped Topology ContDiff

variable {α γ R B M K Cρ : ℝ} {ρ : ℝ → ℝ}

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

/-- The plane kernel is exactly the zero reciprocal cutoff. -/
theorem plane_eq (α : ℝ) (hc : HeatCutoff.Cutoff ρ Cρ) :
    HeatAnalytic.plane α =
      Kernel.velocity (Kernel.potential α (HeatKernel.coefficient α) ρ 0) := by
  have hp := hc.plateau 0 (by norm_num)
  exact congrArg Kernel.velocity (show HeatAnalytic.planePotential α = Kernel.potential α (HeatKernel.coefficient α) ρ 0 from by
    funext z
    simp [Kernel.potential,hp,HeatAnalytic.planePotential])

structure PlaneBound (α K : ℝ) : Prop where
  pos : 0 < α
  lt : α < 1
  coeff : 0 < K
  meas : Measurable (HeatAnalytic.plane α)
  bound : ∀ z ≠ (0:Point), ‖HeatAnalytic.plane α z‖ ≤ K * Kernel.singular α z

theorem plane_bound (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ Cρ) :
    ∃ K : ℝ, PlaneBound α K := by
  have hc' : ContDiff ℝ 2 ρ := hc.smooth.of_le (by simp)
  obtain ⟨K,hK,h⟩ := Kernel.velocity_bounds α (HeatKernel.coefficient α) hc'
    (fun r hr => hc.support r hr.le)
  refine ⟨K,hα,h1,hK,?_,?_⟩
  · rw [plane_eq α hc]
    exact Kernel.velocity_measurable α _ hc' _
  · rw [plane_eq α hc]
    exact fun z hz => (h 0 le_rfl z hz).1

def slab (t : ℝ) := {z : Point | |z.2 - t| ≤ 5/4}

theorem slab_meas (t : ℝ) : MeasurableSet (slab t) :=
  measurableSet_le (by fun_prop) measurable_const

theorem slab_bound (h : PlaneBound α K) (t : ℝ) :
    Integrable ((slab t).indicator (fun y => ‖HeatAnalytic.plane α y‖)) ∧
    (∫ y, (slab t).indicator (fun y => ‖HeatAnalytic.plane α y‖) y) ≤ stripConst α K := by
  obtain ⟨hi,hm⟩ := Kernel.strip_mass h.pos h.lt (by norm_num : (0:ℝ)<5/4) t
  have hu : Integrable ((slab t).indicator (fun y => K * Kernel.singular α y)) :=
    (integrable_indicator_iff (slab_meas _)).mpr (hi.integrable.const_mul K)
  have he : ∀ᵐ y, (slab t).indicator (fun z => ‖HeatAnalytic.plane α z‖) y ≤
      (slab t).indicator (fun z => K * Kernel.singular α z) y := by
    filter_upwards [Measure.ae_ne volume 0] with y hy
    by_cases hs : y ∈ slab t <;> simp [hs,h.bound y hy]
  have hv : Integrable ((slab t).indicator (fun y => ‖HeatAnalytic.plane α y‖)) :=
    hu.mono' (h.meas.norm.aestronglyMeasurable.indicator (slab_meas _))
      (he.mono fun y hy => by
        rwa [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _)])
  refine ⟨hv,(integral_mono_ae hv hu he).trans ?_⟩
  rw [integral_indicator (slab_meas t), integral_const_mul]
  exact mul_le_mul_of_nonneg_left hm h.coeff.le

theorem stable_le {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {p : X} (hne : f p ≠ R) :
    ∀ᶠ q in 𝓝 p, f q ≤ R ↔ f p ≤ R := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact (hf.continuousAt.eventually (gt_mem_nhds h)).mono
      (fun _ h' => iff_of_true (le_of_lt h') h.le)
  · exact (hf.continuousAt.eventually (lt_mem_nhds h)).mono
      (fun _ h' => iff_of_false (not_le.mpr h') (not_le.mpr h))

variable {X : Type*} [TopologicalSpace X] {W : X → Field}

theorem mask_continuous (hc : Continuous W.uncurry) (p : X × Point) (γ R : ℝ) :
    ∀ᵐ y ∂volume, ContinuousAt
      (fun q : X × Point => (region γ R).indicator (W q.1) (q.2-y)) p := by
  have he : ∀ᵐ y ∂volume, y ∉ StripRegions.edges (2*R) (2*γ) :=
    ae_iff.mpr (by simpa using StripRegions.edges_null (2*R) (2*γ))
  filter_upwards [(volume.measurePreserving_sub_left p.2).quasiMeasurePreserving.ae he] with y hy
  have hx : ∀ᶠ q in 𝓝 p, q.2-y ∈ region γ R ↔ p.2-y ∈ region γ R := by
    have hc : Continuous (fun q : X × Point => q.2 - y) := continuous_snd.sub continuous_const
    have hu : |(p.2-y).1| ≠ 2*R := fun h => hy (Or.inl h)
    have hv : |(p.2-y).2| ≠ 2*γ := fun h => hy (Or.inr h)
    filter_upwards [stable_le hc.fst.abs hu,stable_le hc.snd.abs hv] with q hq hq'
    exact and_congr hq hq'
  by_cases hz : p.2-y ∈ region γ R
  · have ha := hc.comp (continuous_fst.prodMk (continuous_snd.sub (continuous_const (y := y))))
    apply ha.continuousAt.congr_of_eventuallyEq
    filter_upwards [hx] with q hq
    exact indicator_of_mem (hq.mpr hz) _
  · apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [hx] with q hq
    exact indicator_of_notMem (mt hq.mp hz) _


omit [TopologicalSpace X] in
theorem masked_bound (hγ : γ ≤ 1/16)
    (hW : ∀ p z, |W p z| ≤ B) {t : ℝ} (p : X × Point)
    (ht : |p.2.2-t| ≤ 1) :
    ∀ y : Point, ‖(region γ R).indicator (W p.1) (p.2-y) • HeatAnalytic.plane α y‖ ≤
      B * (slab t).indicator (fun z => ‖HeatAnalytic.plane α z‖) y := by
  intro y
  have hb : 0 ≤ B := (abs_nonneg _).trans (hW p.1 0)
  by_cases hy : p.2-y ∈ region γ R
  · have hs : y ∈ slab t := by
      have hv : |p.2.2-y.2| ≤ 2*γ := hy.2
      change |y.2-t| ≤ 5/4
      rw [abs_le]
      constructor <;> linarith only [hγ,(abs_le.mp hv).1,
        (abs_le.mp hv).2,(abs_le.mp ht).1,(abs_le.mp ht).2]
    rw [indicator_of_mem hy,indicator_of_mem hs,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hW _ _) (norm_nonneg _)
  · rw [indicator_of_notMem hy,zero_smul,norm_zero]
    exact mul_nonneg hb (indicator_nonneg (fun _ _ => norm_nonneg _) _)

theorem masked_meas (h : PlaneBound α K) (hc : Continuous W.uncurry) (p : X × Point)
    (γ R : ℝ) :
    AEStronglyMeasurable (fun y => (region γ R).indicator (W p.1) (p.2-y) •
      HeatAnalytic.plane α y) volume := by
  have hw : Continuous (W p.1) := hc.comp (continuous_const.prodMk continuous_id)
  exact (((hw.measurable.indicator (region_compact γ R).measurableSet).comp
    (continuous_const.sub continuous_id).measurable).smul h.meas).aestronglyMeasurable

theorem rough_bound (h : PlaneBound α K) (hc : Continuous W.uncurry) (hγ : γ ≤ 1/16)
    (hW : ∀ p z, |W p z| ≤ B) (p : X) (z : Point) :
    ‖Kernel.convolve (HeatAnalytic.plane α) ((region γ R).indicator (W p)) z‖ ≤
      B * stripConst α K := by
  have hv := (slab_bound h z.2)
  have he := masked_bound (α := α) (R := R) hγ hW (p,z) (t := z.2) (by simp)
  have hi := hv.1.const_mul B
  unfold Kernel.convolve
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (hi.mono' (masked_meas h hc (p,z) γ R)
    (ae_of_all _ he) |>.norm) hi he).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hv.2 ((abs_nonneg _).trans (hW p 0))

variable [FirstCountableTopology X]

/-- Joint continuity of the rough field despite the hard cutoff in N.
The integrable majorant depends only on the vertical coordinate of the
limiting point and on the uniform height of N. -/
theorem rough_cont (h : PlaneBound α K) (hc : Continuous W.uncurry) (hγ : γ ≤ 1/16)
    (hW : ∀ p z, |W p z| ≤ B) (R : ℝ) :
    Continuous (fun p : X × Point =>
      Kernel.convolve (HeatAnalytic.plane α) ((region γ R).indicator (W p.1)) p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply continuousAt_of_dominated
    (bound := fun y => B * (slab p.2.2).indicator (fun z => ‖HeatAnalytic.plane α z‖) y)
  · exact Eventually.of_forall fun q => masked_meas h hc q _ _
  · have ht : Continuous (fun q : X × Point => |q.2.2 - p.2.2|) :=
      (continuous_snd.snd.sub continuous_const).abs
    filter_upwards [ht.continuousAt.eventually (gt_mem_nhds
      (show |p.2.2 - p.2.2| < 1 by simp))] with q hq
    exact ae_of_all _ (masked_bound hγ hW q hq.le)
  · exact (slab_bound h _).1.const_mul B
  · filter_upwards [mask_continuous hc p γ R] with y hy
    exact hy.smul continuousAt_const

theorem smooth_cont {k : Point → Point} (hi : Integrable k) (hc : Continuous W.uncurry)
    (hW : ∀ p z, W p z ∈ Icc (0:ℝ) 1) :
    Continuous (fun p : X × Point => Kernel.convolve k (W p.1) p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply continuousAt_of_dominated (bound := fun y => ‖k y‖)
  · refine Eventually.of_forall fun q => ?_
    have hv : Continuous (fun y => W q.1 (q.2-y)) :=
      hc.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
    exact hv.aestronglyMeasurable.smul hi.aestronglyMeasurable
  · refine Eventually.of_forall fun q => ae_of_all _ fun y => ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hW _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hW _ _).2
  · exact hi.norm
  · refine ae_of_all _ fun y => ?_
    have hv : Continuous (fun p : X × Point => W p.1 (p.2-y)) :=
      hc.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
    exact hv.continuousAt.smul continuousAt_const


section Numeric

open Scales

def allowance (α c CV K b : ℝ) (j : ℕ) :=
  CV * D α b j ^ (-α/2) + exp (-(c/2) * L b (j+1)) * stripConst α K

theorem allowance_nonneg {c CV b : ℝ} (h : PlaneBound α K) (hv : 0 ≤ CV) (j : ℕ) :
    0 ≤ allowance α c CV K b j := by
  have h₀ := h.pos
  have h₁ := sub_pos.mpr h.lt
  have h₂ := h.coeff
  unfold allowance stripConst D
  positivity

theorem small_term {S Q Y C : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C)
    (hq : 0 < Q) (ht : S ≤ Q) (hb : 16*C/γ ≤ Q) (hy : Q^2 ≤ Y) :
    S * (C * Y⁻¹) ≤ γ / 16 := by
  have hp : 0 < Y := (pow_pos hq _).trans_le hy
  rw [← mul_assoc,← div_eq_mul_inv]
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ Q * C := mul_le_mul_of_nonneg_right ht hC
    _ ≤ Q * (Q * γ /16) := mul_le_mul_of_nonneg_left
      (by linarith [(div_le_iff₀ hγ).mp hb]) hq.le
    _ = γ/16 * Q^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)

theorem allowance_small {c CV : ℝ} (h : PlaneBound α K) (hc : 0 < c) (hγ : 0 < γ)
    (hv : 0 ≤ CV) :
    ∀ᶠ b : ℝ in atTop, ∀ j : ℕ, b^40 * allowance α c CV K b j ≤ γ/8 := by
  have hm : 0 ≤ stripConst α K := by
    have h₀ := h.pos
    have h₁ := sub_pos.mpr h.lt
    have h₂ := h.coeff
    unfold stripConst
    positivity
  have hh := all_strips (Q_subpower (N := 2) (show 0 < c/2 by positivity)
    (by norm_num : (0:ℝ)<1))
  filter_upwards [transport_scales 0,ComparisonScales.large (16*CV/γ),
    ComparisonScales.large (16*stripConst α K/γ),Q_le_D h.pos (half_pos h.pos) 2,
    hh,eventually_ge_atTop 1] with b ht hu hw hD hQ hb j
  have hp : Q b (j+1)^2 ≤ D α b j ^ (α/2) := by simpa using hD j
  have he : Q b (j+1)^2 ≤ exp (c/2 * L b (j+1)) := by
    specialize hQ j
    rw [Real.rpow_two,Real.rpow_one] at hQ
    exact hQ.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (L_le_succ hb j) (by positivity)))
  have hd : 0 ≤ D α b j := (exp_pos _).le
  have hA := small_term hγ hv (Q_pos _ _) (ht j).2.2.1 (hu j) hp
  have hB := small_term hγ hm (Q_pos _ _) (ht j).2.2.1 (hw j) he
  rw [allowance,neg_div,Real.rpow_neg hd,neg_mul,exp_neg,mul_comm _ (stripConst α K)]
  linarith only [hA,hB]

end Numeric


section Family

open Scales
variable {a : Parameters} {S CV d C : ℝ} {j : ℕ} {v : Family a S}
  {m : Family.Frame a S C j} {T : ℝ → Mat} {F : Frame S T}
  {P : a.space × Icc 0 S → Mat} {O N : StripRegions.Rect (a.space × Icc 0 S)}
  {U : Velocity} {W : Path} {x : a.space}

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
/-- The raw unprojected field and the rough convolution are continuous
together on the closed box, including the initial and final times. -/
theorem external_cont (h : PlaneBound a.α K) (ha : StripData.Conclusions a)
    (hγ : γ ≤ 1/16) (hm : Small a C) (x : a.space)
    (he : StripExterior.Regular R (StripRemainder.raw v j P O N ρ d)) :
    Continuous (fun p : Icc 0 S × Compactness.box R =>
      ComparisonSplit.external v x m P O N ρ d γ p.1 p.2) := by
  let : FirstCountableTopology a.space := by
    let : TopologicalSpace.MetrizableSpace a.space := a.metrizable
    infer_instance
  have hrough := rough_cont h (v.continuous_rescaled m ha (v.continuous_back h.pos h.lt ha))
    hγ (v.rescaled_bound m ha hm) (Widths.Rb a.α (a.L j))
  have hq : Continuous (fun p : Icc 0 S × Compactness.box R => ((x,p.1),p.2)) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  have hraw := (he.word []).comp hq
  simp only [Function.comp_def,MixedDeriv.jet_nil] at hraw
  have hq' : Continuous (fun p : Icc 0 S × Compactness.box R => ((x,p.1),p.2.val)) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd.subtypeVal
  have hvel := hrough.comp hq'
  simp only [Function.comp_def] at hvel
  unfold ComparisonSplit.external Family.source
  exact hraw.add hvel

theorem external_bound {b : ℝ} (h : PlaneBound a.α K) (ha : StripData.Conclusions a)
    (hγ : γ ≤ 1/16) (hm : Small a C) (hl : a.L = L b) (t : Icc 0 S)
    (he : StripProjection.Admissible a.α (D a.α b j) CV d R
      (StripRemainder.raw v j P O N ρ d (x,t))) (z : Point) (hz : z ∈ Compactness.box R) :
    ‖ComparisonSplit.external v x m P O N ρ d γ t z‖ ≤ allowance a.α a.c CV K b j := by
  have hv := (Kernel.norm_le_radius _).trans (he.bound [] z hz)
  simp only [MixedDeriv.jet_nil,Compactness.fieldBounds,List.length_nil,Nat.zero_add,
    Nat.factorial_zero,Nat.cast_one,one_pow,mul_one,pow_zero,div_one,pow_one] at hv
  have hr := rough_bound (R := Widths.Rb a.α (a.L j)) h
    (v.continuous_rescaled m ha (v.continuous_back h.pos h.lt ha))
    hγ (v.rescaled_bound m ha hm) (x,t) z
  unfold allowance ComparisonSplit.external
  rw [mul_comm CV,← hl]
  exact (norm_add_le _ _).trans (add_le_add hv hr)

theorem rate_cont (F : Frame S T) (x : a.space) (j : ℕ) :
    Continuous (fun t : Icc 0 S => VelocityPhysical.rate F x t j) := by
  have hδ : Continuous (fun t : Icc 0 S => F.δ (a.width j) t) :=
    continuousOn_iff_continuous_domRestrict.mp (fun _ ht =>
      (F.dδ (a.width j) ht).continuousWithinAt)
  exact continuous_const.mul (hδ.rpow_const fun t =>
    Or.inl (F.δ_pos (exp_pos _) t.property).ne')

def model (v : Family a S) (x : a.space) (m : Family.Frame a S C j)
    (F : Frame S T) (P : a.space × Icc 0 S → Mat)
    (O N : StripRegions.Rect (a.space × Icc 0 S)) (ρ : ℝ → ℝ) (d γ : ℝ)
    (W : Path) (t : Icc 0 S) (z : Point) :=
  ComparisonSplit.external v x m P O N ρ d γ t z +
    VelocityPhysical.rate F x t j • Kernel.convolve (VelocityPhysical.cutoff a.α ρ d) (W t) z

theorem model_cont (h : PlaneBound a.α K) (ha : StripData.Conclusions a)
    (hγ : γ ≤ 1/16) (hm : Small a C)
    (he : StripExterior.Regular R (StripRemainder.raw v j P O N ρ d))
    (hc : HeatCutoff.Cutoff ρ Cρ) (hd : 0 < d) (hR : 0 ≤ R)
    (hw : ContinuousOn W.uncurry (Icc 0 S ×ˢ (univ : Set Point)))
    (hb : ∀ t ∈ Icc 0 S, ∀ z, W t z ∈ Icc (0:ℝ) 1)
    (hu : ∀ t : Icc 0 S, ∀ z : Point, ‖z‖ ≤ R/2 → U t z = model v x m F P O N ρ d γ W t z) :
    ContinuousOn U.uncurry (Icc 0 S ×ˢ {z | ‖z‖ ≤ R/2}) := by
  have hki : Integrable (VelocityPhysical.cutoff a.α ρ d) :=
    Kernel.velocity_integrable a.α _ h.pos h.lt (hc.smooth.of_le (by simp))
      (fun _ hr => hc.support _ hr.le) (inv_pos.mpr hd)
  have hwt : Continuous (fun q : Icc 0 S × Point => W q.1 q.2) :=
    hw.comp_continuous (continuous_fst.subtypeVal.prodMk continuous_snd)
      (fun p => ⟨p.1.property,trivial⟩)
  have hv := smooth_cont (W := fun t : Icc 0 S => W t) hki hwt (fun t => hb t t.property)
  let Y : Set (ℝ × Point) := Icc 0 S ×ˢ {z : Point | ‖z‖ ≤ R/2}
  let t : Y → Icc 0 S := fun p => ⟨p.val.1,p.property.1⟩
  let z : Y → Point := fun p => p.val.2
  have ht : Continuous t := continuous_subtypeVal.fst.subtype_mk _
  have hz : Continuous z := continuous_subtypeVal.snd
  have hbox (p : Y) : z p ∈ Compactness.box R :=
    mem_closedBall_zero_iff.mpr ((show ‖z p‖ ≤ R/2 from p.property.2).trans (by linarith))
  have he' := (external_cont (m := m) h ha hγ hm x he).comp
    (ht.prodMk (hz.subtype_mk hbox))
  have hmod := he'.add (((rate_cont F x j).comp ht).smul (hv.comp (ht.prodMk hz)))
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact hmod.congr fun p => (hu (t p) (z p) p.property.2).symm

theorem model_vertical {b : ℝ} {s : ℝ → ℝ}
    (h : PlaneBound a.α K) (ha : StripData.Conclusions a)
    (hγ : γ ≤ 1/16) (hm : Small a C) (hl : a.L = L b) (hR : 1 ≤ R)
    (t : Icc 0 S)
    (he : StripProjection.Admissible a.α (D a.α b j) CV d R
      (StripRemainder.raw v j P O N ρ d (x,t)))
    (hu : ∀ z : Point, ‖z‖ ≤ R/2 → U t z = model v x m F P O N ρ d γ W t z)
    (hs : ∀ z : Point, |z.1| ≤ R/2 → |z.2| ≤ 1/2 →
      |(VelocityPhysical.rate F x t j • Kernel.convolve (VelocityPhysical.cutoff a.α ρ d)
        (W t) z).2| ≤ s t)
    (z : Point) (hx : |z.1| ≤ R/2) (hy : |z.2| ≤ 1/2) :
    |(U t z).2| ≤ s t + allowance a.α a.c CV K b j := by
  have hz : ‖z‖ ≤ R/2 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le hx (by linarith)
  have hm' := external_bound (m := m) h ha hγ hm hl t he z
    (mem_closedBall_zero_iff.mpr (hz.trans (by linarith)))
  rw [hu _ hz,model,Prod.snd_add,add_comm (s t)]
  exact (abs_add_le _ _).trans
    (add_le_add ((norm_snd_le _).trans hm') (hs z hx hy))

end Family
end Gsqg.ComparisonField
