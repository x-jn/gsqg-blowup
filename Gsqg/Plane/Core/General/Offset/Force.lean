module

public import Gsqg.Plane.RealStrip.Readout
public import Gsqg.ClockContinuity
public import Gsqg.ComparisonField
public import Gsqg.GevreyBump
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# The forcing of the centre offset

The rough exterior field is evaluated at a moving point *inside* the source
strip.  Translating H4 in L¹ gives subsequential almost-everywhere convergence
in displacement coordinates.  The common slab integral then controls the
singularity of the velocity kernel, with no regularity of representatives.
-/

@[expose] public section
noncomputable section
namespace Gsqg.Plane.Core.General

open Set Filter MeasureTheory Real
open GeneralInputs (Params Valid)
open ExteriorGaussian (Rough Source)
open ComparisonField (PlaneBound slab slab_bound)
open RealStrip (Offset)
open StripTimes (epsilon)
open scoped Topology

set_option maxRecDepth 16000
set_option maxHeartbeats 650000

section RoughField

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {α γ R c₁ L K : ℝ}

private theorem rough_domination {θ : Source} (hθ : Rough R γ c₁ L θ)
    (hγ : γ ≤ 1/16) {x : Point} {t : ℝ} (hx : |x.2 - t| ≤ 1) :
    ∀ᵐ y ∂volume, ‖θ (x-y) • HeatAnalytic.plane α y‖ ≤
      exp (-(c₁*L)) * (slab t).indicator (fun z => ‖HeatAnalytic.plane α z‖) y := by
  have mp := (volume.measurePreserving_sub_left x).quasiMeasurePreserving
  filter_upwards [mp.ae hθ.size, mp.ae hθ.support] with y hy h
  by_cases h0 : θ (x-y) = 0
  · rw [h0, zero_smul, norm_zero]
    exact mul_nonneg (exp_pos _).le (indicator_nonneg (fun _ _ => norm_nonneg _) _)
  have hs : y ∈ slab t := by
    have h2 : |x.2-y.2| ≤ 2*γ := (h h0).2
    change |y.2-t| ≤ 5/4
    rw [abs_le] at h2 hx ⊢
    constructor <;> linarith
  rw [indicator_of_mem hs, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

/-- The Bochner integral defining the rough velocity is genuine at every
point. The support and height hypotheses are imposed only almost everywhere. -/
theorem rough_velocity_integrable {θ : Source} (h : PlaneBound α K)
    (hγ : γ ≤ 1/16) (hθ : Rough R γ c₁ L θ) (x : Point) :
    Integrable (fun y => θ (x-y) • HeatAnalytic.plane α y) := by
  refine ((slab_bound h x.2).1.const_mul (exp (-(c₁*L)))).mono' ?_
    (rough_domination hθ hγ (x := x) (by simp))
  exact (((Lp.stronglyMeasurable θ).measurable.comp
    (volume.measurePreserving_sub_left x).measurable).smul h.meas).aestronglyMeasurable

/-- The bound is independent of the horizontal length and the sampling point. -/
theorem rough_velocity_bound {θ : Source} (h : PlaneBound α K)
    (hγ : γ ≤ 1/16) (hθ : Rough R γ c₁ L θ) (x : Point) :
    ‖Kernel.convolve (HeatAnalytic.plane α) θ x‖ ≤
      exp (-(c₁*L)) * ComparisonFlux.stripConst α K := by
  obtain ⟨hi,hb⟩ := slab_bound h x.2
  refine (norm_integral_le_of_norm_le (hi.const_mul (exp (-(c₁*L))))
    (rough_domination hθ hγ (x := x) (by simp))).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (exp_pos _).le

/-- Joint continuity at all sampling points, including inside the rough strip. -/
theorem rough_velocity_continuous {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {θ : X → Source} {x : X → Point} (h : PlaneBound α K)
    (hγ : γ ≤ 1/16) (hθ : Continuous θ) (hb : ∀ z, Rough R γ c₁ L (θ z))
    (hx : Continuous x) :
    Continuous (fun z => Kernel.convolve (HeatAnalytic.plane α) (θ z) (x z)) := by
  let g : X → C(Point,Point) := fun z => ⟨fun y => x z-y, continuous_const.sub continuous_id⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    ((hx.comp continuous_fst).sub continuous_snd)
  have hp (z : X) : MeasurePreserving (g z) volume volume :=
    volume.measurePreserving_sub_left (x z)
  have hc := hθ.compMeasurePreservingLp hg hp ENNReal.one_ne_top
  rw [continuous_iff_continuousAt]
  intro z
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  have hi : TendstoInMeasure volume (fun n y => θ (σ n) (x (σ n)-y)) atTop
      (fun y => θ z (x z-y)) :=
    (tendstoInMeasure_of_tendsto_Lp ((hc.tendsto z).comp hσ)).congr
      (fun n => Lp.coeFn_compMeasurePreserving (θ (σ n)) (hp _))
      (Lp.coeFn_compMeasurePreserving (θ z) (hp z))
  obtain ⟨τ, hτ, ht⟩ := hi.exists_seq_tendsto_ae
  let F (q : X) (y : Point) := θ q (x q-y) • HeatAnalytic.plane α y
  refine ⟨τ, tendsto_integral_filter_of_dominated_convergence (F := fun n => F (σ (τ n)))
    (f := F z) _ ?_ ?_ ((slab_bound h (x z).2).1.const_mul (exp (-(c₁*L)))) ?_⟩
  · exact Eventually.of_forall fun n =>
      (rough_velocity_integrable h hγ (hb (σ (τ n))) (x (σ (τ n)))).aestronglyMeasurable
  · have hdist : Continuous (fun q => |(x q).2 - (x z).2|) :=
      (hx.snd.sub continuous_const).abs
    filter_upwards [((hdist.tendsto z).comp (hσ.comp hτ.tendsto_atTop)).eventually
      (gt_mem_nhds (show |(x z).2 - (x z).2| < 1 by simp))] with n hn
    exact rough_domination (hb _) hγ hn.le
  · filter_upwards [ht] with y hy
    exact hy.smul tendsto_const_nhds

end RoughField

variable {s : Params} {D K : ℝ} {W : RealStrip.Datum s → Path}

/-- The right-hand side in (pl:force), prior to solving the two-point problem. -/
def force (u : RealStrip.Datum s) (a : Offset s.T s.l) (W : Path) (t : s.I) : Point :=
  RealStrip.coord (u.p t) [] (a.val t) +
    Kernel.convolve (HeatAnalytic.plane s.α) (u.θ t) (a.val t) +
    TimeChange.speed s.α s.H s.T u.frame.g t •
      (RealStrip.sampleValue s.α s.d W a t - RealStrip.sampleMatrix s.α s.d W a t (a.val t))

open Classical in
def forcePath (u : RealStrip.Datum s) (a : Offset s.T s.l) (W : Path) (t : ℝ) : Point :=
  if ht : t ∈ s.I then force u a W ⟨t,ht⟩ else 0

@[simp] theorem forcePath_at (u : RealStrip.Datum s) (a : Offset s.T s.l) (W : Path) (t : s.I) :
    forcePath u a W t = force u a W t := by
  rw [forcePath, dite_eq_left t.property]

/-- At a fixed point of the offset map the sampled linear term cancels.
The final parenthesis is the full physical strip velocity at the offset. -/
theorem force_cancel (u : RealStrip.Datum s) (a : Offset s.T s.l) (W : Path) (t : s.I)
    (A : Point →L[ℝ] Point) :
    A (a.val t) + TimeChange.speed s.α s.H s.T u.frame.g t •
        RealStrip.sampleMatrix s.α s.d W a t (a.val t) + force u a W t =
      A (a.val t) + (RealStrip.coord (u.p t) [] (a.val t) +
        Kernel.convolve (HeatAnalytic.plane s.α) (u.θ t) (a.val t) +
        TimeChange.speed s.α s.H s.T u.frame.g t •
          LevelVelocity.Kd GevreyBump.ρ s.α s.d (W t) (a.val t)) := by
  rw [force, smul_sub, RealStrip.sampleValue, Compactness.rep_of_mem _ t.property]
  abel

theorem offset_mem_box (hs : Valid s) (a : Offset s.T s.l) (t : s.I) :
    a.val t ∈ Compactness.box s.R := by
  have hε : epsilon s.l ≤ 1 := by
    rw [StripTimes.epsilon_eq hs.hl]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hs.hl.le _))
  have hD : 1 ≤ s.D :=
    Real.one_le_exp (mul_nonneg (div_nonneg hs.alpha.le (by norm_num)) (sqrt_nonneg _))
  have hR : 1 ≤ s.R := one_le_mul_of_one_le_of_one_le hD
    (one_le_pow₀ (StripTimes.q_ge_one _))
  rw [Compactness.box, Metric.mem_closedBall, dist_zero_right]
  exact (a.property.1 t).trans (hε.trans (by linarith))

theorem force_continuous (hs : Valid s) (hw : RealStrip.Readout s D W) :
    Continuous (fun z : (RealStrip.Datum s × Offset s.T s.l) × s.I =>
      force z.1.1 z.1.2 (W z.1.1) z.2) := by
  obtain ⟨K,hK⟩ := ComparisonField.plane_bound hs.alpha hs.upper GevreyBump.cutoff
  let X := (RealStrip.Datum s × Offset s.T s.l) × s.I
  have hx : Continuous (fun z : X => z.1.2.val z.2) :=
    continuous_fst.snd.subtypeVal.eval continuous_snd
  have hp : Continuous (fun z : X => z.1.1.p z.2) :=
    (RealStrip.continuous_p s).comp (continuous_fst.fst.prodMk continuous_snd)
  have hθ : Continuous (fun z : X => z.1.1.θ z.2) :=
    (RealStrip.continuous_θ s).comp (continuous_fst.fst.prodMk continuous_snd)
  have h0 : Continuous (fun z : X => RealStrip.coord (z.1.1.p z.2) [] (z.1.2.val z.2)) := by
    have hz : Continuous (fun z : X =>
        (⟨z.1.2.val z.2, offset_mem_box hs z.1.2 z.2⟩ : Compactness.box s.R)) :=
      hx.subtype_mk _
    have he := ((continuous_apply []).comp hp.subtypeVal).eval hz
    refine (StripProjection.decode.continuous.comp he).congr fun z => ?_
    rw [RealStrip.coord, Compactness.rep_of_mem _ (offset_mem_box hs z.1.2 z.2)]
    rfl
  have h1 := rough_velocity_continuous hK hs.hg' hθ (fun z : X => z.1.1.rough z.2) hx
  have hν : Continuous (fun z : X =>
      TimeChange.speed s.α s.H s.T z.1.1.frame.g z.2) :=
    (ClockContinuity.fields (F := fun u : RealStrip.Datum s => u.frame) (f := 1)
      (α := s.α) (H := s.H) hs.time.le (RealStrip.continuous_M hs)).speed.comp
      (continuous_fst.fst.prodMk continuous_snd)
  exact (h0.add h1).add (hν.smul (hw.joint.sub (hw.matrix.clm_apply hx)))

theorem forcePath_continuous (hs : Valid s) (hw : RealStrip.Readout s D W) :
    Continuous (fun z : (RealStrip.Datum s × Offset s.T s.l) × s.I =>
      forcePath z.1.1 z.1.2 (W z.1.1) z.2) :=
  (force_continuous hs hw).congr fun z => (forcePath_at z.1.1 z.1.2 (W z.1.1) z.2).symm

/-- The three estimates in (pl:force) with the actual terminal growth bound.
The physical matrix class has B = 2. The weaker H1 estimate B = l already
suffices to absorb every prescribed power of Q. -/
theorem force_bound_of_growth (hs : Valid s) (hw : RealStrip.Readout s D W)
    (hK : PlaneBound s.α K) (u : RealStrip.Datum s) (a : Offset s.T s.l) (t : s.I)
    {B : ℝ} (hB : 1 ≤ B) (h : u.frame.g t ≤ B * u.frame.g s.T) :
    ‖force u a (W u) t‖ ≤ s.CV * s.D ^ (-s.α/2) +
      exp (-(s.c₁*s.L)) * ComparisonFlux.stripConst s.α K +
      s.H * B * (epsilon s.l ^ (5/4:ℝ) + |D| * epsilon s.l ^ 2) := by
  have hv := (Kernel.norm_le_radius _).trans
    (RealStrip.coord_bound (u.p t) [] _ (offset_mem_box hs a t))
  simp only [Compactness.fieldBounds, List.length_nil, Nat.zero_add, Nat.factorial_zero,
    Nat.cast_one, one_pow, mul_one, pow_zero, div_one, pow_one] at hv
  have hr := rough_velocity_bound hK hs.hg' (u.rough t) (a.val t)
  have hH := mul_pos s.Q_pos (zero_lt_one.trans_le hs.scale)
  have hν : ‖TimeChange.speed s.α s.H s.T u.frame.g t‖ ≤ s.H * B := by
    have h0 := u.frame.positive _ t.property
    have hT := u.frame.positive _ (right_mem_Icc.mpr hs.time.le)
    rw [Real.norm_eq_abs, abs_of_pos (TimeChange.speed_pos s.α hH hT h0), TimeChange.speed]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (div_pos h0 hT).le
      ((div_le_iff₀ hT).mpr h) hs.alpha.le).trans
      (Real.rpow_le_self_of_one_le hB hs.upper.le)) hH.le
  have hw' := (hw.remainder u a t).trans <| add_le_add le_rfl
    (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (norm_nonneg _) (a.property.1 t) 2)
      (sq_nonneg _) (abs_nonneg _))
  unfold force
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [mul_comm s.CV]
    exact (norm_add_le _ _).trans (add_le_add hv hr)
  · rw [norm_smul]
    exact mul_le_mul hν hw' (norm_nonneg _) (mul_nonneg hH.le (zero_le_one.trans hB))

theorem force_bound (hs : Valid s) (hw : RealStrip.Readout s D W)
    (hK : PlaneBound s.α K) (hl : 1 ≤ s.l)
    (u : RealStrip.Datum s) (a : Offset s.T s.l) (t : s.I) :
    ‖force u a (W u) t‖ ≤ s.CV * s.D ^ (-s.α/2) +
      exp (-(s.c₁*s.L)) * ComparisonFlux.stripConst s.α K +
      s.H * s.l * (epsilon s.l ^ (5/4:ℝ) + |D| * epsilon s.l ^ 2) :=
  force_bound_of_growth hs hw hK u a t hl (u.data.growth _ t.property _ ⟨t.property.2, le_rfl⟩)

section Losses

open StripTimes (q nextScale log_losses)

private theorem force_loss (C : ℝ) (m n : ℕ) {b A : ℝ} (hb : 0 < b) (hA : 0 < A) :
    ∀ᶠ l : ℝ in atTop, ∀ z : ℝ, z ≤ -(l ^ (1/12:ℝ)) - A * l ^ b →
      C * q l ^ n * exp z ≤ (q l)⁻¹ ^ m * epsilon l / 4 := by
  have ht := log_losses (log (|C|+1) + log 4) ((m:ℝ)+(n:ℝ)) 0 hb hb hA
  filter_upwards [eventually_gt_atTop 0, ht] with l hl h
  intro z hz
  have hq := StripTimes.q_pos l
  rw [StripTimes.epsilon_eq hl]
  calc
    _ ≤ (|C|+1) * q l ^ n * exp z := by
      gcongr
      linarith [le_abs_self C]
    _ ≤ _ := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity)]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_inv, Real.log_exp, Real.log_exp]
      linarith

/-- All constants are fixed before the lower cutoff on the preceding
scale. This estimate is uniform over the entire admissible range of H. -/
theorem force_allowance {α c₁ : ℝ} (ha : 0 < α) (hc : 0 < c₁)
    (CV J D : ℝ) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ H : ℝ, H ≤ q l ^ 3 →
      CV * exp (α/100*√l) ^ (-α/2) + exp (-(c₁*nextScale l)) * J +
        H * l * (epsilon l ^ (5/4:ℝ) + |D| * epsilon l ^ 2) ≤
      (q l)⁻¹ ^ m * epsilon l := by
  have hd : 0 < α^2/400 := by positivity
  have hc' : 0 < c₁/2 := by positivity
  have hD := log_losses 0 0 1 (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1:ℝ)/12 < 1/2) hd
  have hL := log_losses 0 0 1 (by norm_num : (0:ℝ) < 5/4)
    (by norm_num : (1:ℝ)/12 < 5/4) hc'
  filter_upwards [eventually_gt_atTop 0, hD, hL,
    StripTimes.power_absorbed 1 1 (by norm_num : (0:ℝ) < 1),
    force_loss CV m 0 (by norm_num : (0:ℝ) < 1/2) hd,
    force_loss J m 0 (by norm_num : (0:ℝ) < 5/4) hc',
    force_loss 1 m 4 (by norm_num : (0:ℝ) < 1/12) (by norm_num : (0:ℝ) < 1/4),
    force_loss |D| m 4 (by norm_num : (0:ℝ) < 1/12) (by norm_num : (0:ℝ) < 1)]
      with l hl hd' hc'' hlq h₀ h₁ h₂ h₃
  intro H hH
  have hq := StripTimes.q_pos l
  simp only [Real.rpow_one, one_mul] at hlq
  have hH' : H*l ≤ q l ^ 4 :=
    (mul_le_mul hH hlq hl.le (pow_nonneg hq.le _)).trans_eq (by ring)
  have he : 0 < epsilon l := exp_pos _
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hH' (by positivity))).trans ?_
  have h₀' := h₀ (α / 100 * l ^ (1/2:ℝ) * (-α/2)) (by linarith only [hd'])
  have h₁' := h₁ (-(c₁*nextScale l)) (by unfold nextScale; linarith only [hc''])
  have h₂' := h₂ (-(l ^ (1/12:ℝ)) * (5/4)) (by linarith)
  have h₃' := h₃ (2 * -(l ^ (1/12:ℝ))) (by linarith)
  have hv : exp (α / 100 * √l) ^ (-α/2) = exp (α / 100 * l ^ (1/2:ℝ) * (-α/2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (exp_pos _), Real.log_exp]
  have hε : epsilon l ^ (5/4:ℝ) = exp (-(l ^ (1/12:ℝ)) * (5/4)) := by
    rw [StripTimes.epsilon_eq hl, Real.rpow_def_of_pos (exp_pos _), Real.log_exp]
  have hε' : epsilon l ^ 2 = exp (2 * -(l ^ (1/12:ℝ))) := by
    rw [StripTimes.epsilon_eq hl, ← Real.exp_natCast_mul]
    norm_num
  rw [hv, hε, hε']
  linarith only [h₀', h₁', h₂', h₃']

end Losses

/-- The lower cutoff only depends on the fixed data, uniformly in the
admissible clock, the input paths and the readout. -/
def ForceSmall (s : Params) (D : ℝ) (m : ℕ) : Prop :=
  ∀ {W : RealStrip.Datum s → Path}, RealStrip.Readout s D W →
    ∀ (u : RealStrip.Datum s) (a : Offset s.T s.l) (t : s.I),
      ‖force u a (W u) t‖ ≤ s.Q⁻¹ ^ m * epsilon s.l

theorem eventually_force_small {α c₁ : ℝ} (ha : 0 < α) (hu : α < 1) (hc : 0 < c₁)
    (CV D : ℝ) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ {s : Params}, Valid s → s.α = α → s.c₁ = c₁ →
      s.CV = CV → s.l = l → ForceSmall s D m := by
  obtain ⟨K,hK⟩ := ComparisonField.plane_bound ha hu GevreyBump.cutoff
  filter_upwards [eventually_ge_atTop 1,
    force_allowance ha hc CV (ComparisonFlux.stripConst α K) D m] with l hl hsmall
  intro s hs hα hc₁ hV hℓ W hw u a t
  subst l
  have hK' : PlaneBound s.α K := hα.symm ▸ hK
  refine (force_bound hs hw hK' hl u a t).trans ?_
  unfold Params.D
  rw [hα, hc₁, hV]
  exact hsmall s.H hs.height

/-- Uniform little-o form of (pl:force), for every real exponent and every
positive tolerance, with the cutoff independent of all time and path data. -/
theorem eventually_force_ratio {α c₁ : ℝ} (ha : 0 < α) (hu : α < 1) (hc : 0 < c₁)
    (CV D m : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l : ℝ in atTop, ∀ {s : Params}, Valid s → s.α = α → s.c₁ = c₁ →
      s.CV = CV → s.l = l → ∀ {W : RealStrip.Datum s → Path}, RealStrip.Readout s D W →
      ∀ (u : RealStrip.Datum s) (a : Offset s.T s.l) (t : s.I),
        ‖force u a (W u) t‖ ≤ δ * s.Q ^ (-m) * epsilon s.l := by
  obtain ⟨n,hn⟩ := exists_nat_gt (m + 1)
  filter_upwards [eventually_force_small ha hu hc CV D n,
    (tendsto_inv_atTop_zero.comp StripTimes.tendsto_q).eventually (gt_mem_nhds hδ)]
      with l hsmall hq
  intro s hs hα hc₁ hV hl W hw u a t
  refine (hsmall hs hα hc₁ hV hl hw u a t).trans ?_
  subst l
  have hi : s.Q⁻¹ ≤ δ := le_of_lt hq
  refine mul_le_mul_of_nonneg_right ?_ (show 0 ≤ epsilon s.l from (exp_pos _).le)
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg s.Q_pos.le]
  calc
    _ ≤ s.Q ^ (-m + -1) :=
      Real.rpow_le_rpow_of_exponent_le (StripTimes.q_ge_one _) (by linarith only [hn])
    _ = s.Q ^ (-m) * s.Q⁻¹ := by rw [Real.rpow_add s.Q_pos, Real.rpow_neg_one]
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hi (Real.rpow_pos_of_pos s.Q_pos _).le

theorem ForceSmall.path {m : ℕ} (h : ForceSmall s D m) (hw : RealStrip.Readout s D W)
    (u : RealStrip.Datum s) (a : Offset s.T s.l) (t : ℝ) (ht : t ∈ s.I) :
    ‖forcePath u a (W u) t‖ ≤ s.Q⁻¹ ^ m * epsilon s.l := by
  rw [forcePath, dite_eq_left ht]
  exact h hw u a ⟨t,ht⟩

theorem forcePath_family (hs : Valid s) (hw : RealStrip.Readout s D W)
    {X : Type*} [TopologicalSpace X] {u : X → RealStrip.Datum s} {a : X → Offset s.T s.l}
    (hu : Continuous u) (ha : Continuous a) :
    Continuous (fun z : X × s.I => forcePath (u z.1) (a z.1) (W (u z.1)) z.2) :=
  (forcePath_continuous hs hw).comp (((hu.prodMk ha).comp continuous_fst).prodMk continuous_snd)

end Gsqg.Plane.Core.General
