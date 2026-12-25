module

public import Gsqg.HeatRegularity
public import Gsqg.OuterContradiction
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# The terminal gradient in the proof of Theorem 6.1

For an input vanishing near zero we may differentiate on the kernel side of
the torus convolution without a principal value. An estimate quadratic at
zero then gives a bound independent of the size of the vanished region.
Unlike the derivative-on-the-scalar route in `PartialGradient`, this argument
uses only a bound on the inverse displacement and the initial second derivatives.
-/

noncomputable section
open Set Real Filter Metric MeasureTheory
open scoped ContDiff Topology
namespace Gsqg.TorusGradient
open HeatRegularity HeatVelocity

variable {α r : ℝ} {f : Field}

private def away (r : ℝ) : Set Point := cell \ ball 0 r

private theorem compact_away (r : ℝ) : IsCompact (away r) := by
  rw [away, TorusKernel.cell_eq]
  exact (isCompact_closedBall _ _).diff isOpen_ball

private theorem restrict_away {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Point → E) (hz : ∀ z ∈ ball (0:Point) r, f z = 0) :
    ∫ z in cell, f z • g z = ∫ z in away r, f z • g z := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    sdiff_subset (fun z h ↦ ?_)
  have h' : z ∈ ball (0:Point) r := by
    by_contra hn
    exact h.2 ⟨h.1,hn⟩
  rw [hz z h', zero_smul]

private theorem kernel_local (hα : 0 < α) (h1 : α < 1) {x z : Point}
    (hx : x ∈ ball (0:Point) (min r (π/2))) (hz : z ∈ away r) :
    ContDiffAt ℝ ∞ (kernel α) (x-z) := by
  have hne : x-z ≠ 0 := by
    rw [sub_ne_zero]
    exact fun e ↦ hz.2 (e ▸ ball_subset_ball (min_le_left _ _) hx)
  have hcell := hz.1
  rw [TorusKernel.cell_eq, mem_closedBall_zero_iff] at hcell
  have hsmall := lt_of_lt_of_le (mem_ball_zero_iff.mp hx) (min_le_right _ _)
  have hb := box_mem (show ‖x-z‖ ≤ 3*π/2 by linarith [norm_sub_le x z])
  exact (component_smooth hα h1 (show HeatBound.UnitDirection (0,-1) by
    simp [HeatBound.UnitDirection]) hb hne).prodMk
    (component_smooth hα h1 (show HeatBound.UnitDirection (1,0) by
      simp [HeatBound.UnitDirection]) hb hne)

theorem kernel_gradient_even (α : ℝ) (z : Point) :
    fderiv ℝ (kernel α) (-z) = fderiv ℝ (kernel α) z := by
  have he : (fun w : Point ↦ kernel α ((-1:ℝ) • w)) = -kernel α := by
    funext w
    simp [kernel_odd]
  have hd := congrArg (fun k ↦ fderiv ℝ k z) he
  rw [fderiv_comp_smul, neg_one_smul, neg_one_smul, fderiv_neg] at hd
  exact neg_injective hd

/-- Kernel-side differentiation in the period cell. The input vanishes
on a neighborhood which can vary with the input. -/
theorem velocity_hasFDerivAt (hα : 0 < α) (h1 : α < 1) (hf : SmoothPeriodic f)
    (hp : f =ᶠ[𝓝 0] fun _ => 0) :
    HasFDerivAt (Synthesis.velocity α f)
      (∫ z in cell, f z • fderiv ℝ (kernel α) z) 0 := by
  obtain ⟨r,hr,hz⟩ := Metric.mem_nhds_iff.mp hp
  have hz' : ∀ z ∈ ball (0:Point) r, f z = 0 := fun z h ↦ hz h
  rw [← velocity_eq_synthesis hα h1 hf, restrict_away _ hz']
  let U := ball (0:Point) (min r (π/2))
  let F := fun x z : Point ↦ f z • kernel α (x-z)
  have hU : U ∈ 𝓝 (0:Point) := ball_mem_nhds _ (lt_min hr (by positivity))
  have hK := compact_away r
  have hc : ContinuousOn F.uncurry (U ×ˢ away r) := by
    apply (hf.1.continuous.comp continuous_snd).continuousOn.smul
    intro p hp
    exact ((kernel_local hα h1 hp.1 hp.2).continuousAt.comp (f := fun p : Point × Point ↦ p.1-p.2)
      (continuous_fst.sub continuous_snd).continuousAt).continuousWithinAt
  have hd (x : Point) (hx : x ∈ U) (z : Point) (hn : z ∈ away r) :
      HasFDerivAt (fun y ↦ F y z) (f z • fderiv ℝ (kernel α) (x-z)) x := by
    have h := (kernel_local hα h1 hx hn).differentiableAt (by simp)
    have h' := (h.hasFDerivAt.comp (f := fun y ↦ y-z) x (hasFDerivAt_sub_const z)).const_smul
      (f z)
    rw [ContinuousLinearMap.comp_id] at h'
    exact h'
  have hd' : ContinuousOn (fun p ↦ fderiv ℝ (fun y ↦ F y p.2) p.1) (U ×ˢ away r) := by
    have hc' : ContinuousOn (fun p : Point × Point ↦ fderiv ℝ (kernel α) (p.1-p.2))
        (U ×ˢ away r) := by
      intro p hp
      exact (((kernel_local hα h1 hp.1 hp.2).continuousAt_fderiv (by simp)).comp (f := fun p : Point × Point ↦ p.1-p.2)
        (continuous_fst.sub continuous_snd).continuousAt).continuousWithinAt
    exact ((hf.1.continuous.comp continuous_snd).continuousOn.smul hc').congr
      (fun p hp ↦ (hd p.1 hp.1 p.2 hp.2).fderiv)
  have H := hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space (μ := volume)
    (F := F) hU hK hK.measure_lt_top.ne Subset.rfl hc
    (fun z hn x hx ↦ (hd x hx z hn).differentiableAt.differentiableWithinAt) hd'
  have he : (∫ z in away r, fderiv ℝ (fun y ↦ F y z) 0) =
      ∫ z in away r, f z • fderiv ℝ (kernel α) z := by
    apply setIntegral_congr_fun hK.measurableSet
    intro z hn
    simpa only [zero_sub, kernel_gradient_even] using (hd 0 (mem_of_mem_nhds hU) z hn).fderiv
  rw [he] at H
  exact H.congr_of_eventuallyEq (.of_forall fun x ↦ restrict_away (fun z ↦ kernel α (x-z)) hz')

/-- For a nonzero plateau one first removes its constant value, since the
zero Fourier multiplier vanishes. -/
theorem velocity_gradient (hα : 0 < α) (h1 : α < 1) (hf : SmoothPeriodic f) {c : ℝ}
    (hp : f =ᶠ[𝓝 0] fun _ => c) :
    fderiv ℝ (Synthesis.velocity α f) 0 =
      ∫ z in cell, (f z - c) • fderiv ℝ (kernel α) z := by
  have hg : SmoothPeriodic (fun z ↦ f z-c) :=
    ⟨hf.1.sub contDiff_const, fun z k ↦ by simp only [hf.2 z k]⟩
  rw [← Outer.velocity_sub_const (by linarith : α ≤ 2) hf c]
  apply (velocity_hasFDerivAt hα h1 hg _).fderiv
  filter_upwards [hp] with z hz
  exact sub_eq_zero.mpr hz

/-- The derivative kernel multiplied by the square of the distance is
integrable even across zero. A max-norm square suffices for the estimates. -/
theorem weighted_integrable (hα : 0 < α) (h1 : α < 1) :
    IntegrableOn (fun z : Point ↦ ‖z‖^2 * ‖fderiv ℝ (kernel α) z‖) cell := by
  obtain ⟨C,hC,hD⟩ := HeatGradient.kernel_gradient hα h1
  have hPlane : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have hne : ∀ᵐ z : Point, z ≠ 0 := by simp [ae_iff]
  have hmeas : AEStronglyMeasurable (fun z : Point ↦ ‖z‖^2 * ‖fderiv ℝ (kernel α) z‖)
      (volume.restrict cell) := by
    have hc : ContinuousOn (fun z : Point ↦ ‖z‖^2 * ‖fderiv ℝ (kernel α) z‖) (cell \ {0}) := by
      intro z hz
      have hb := hz.1
      rw [TorusKernel.cell_eq,mem_closedBall_zero_iff] at hb
      have hbox := box_mem (show ‖z‖ ≤ 3*π/2 by linarith [pi_pos])
      have hk : ContDiffAt ℝ ∞ (kernel α) z :=
        (component_smooth hα h1 (show HeatBound.UnitDirection (0,-1) by
          simp [HeatBound.UnitDirection]) hbox hz.2).prodMk
        (component_smooth hα h1 (show HeatBound.UnitDirection (1,0) by
          simp [HeatBound.UnitDirection]) hbox hz.2)
      exact ((continuousAt_id.norm.pow 2).mul
        (hk.continuousAt_fderiv (by simp)).norm).continuousWithinAt
    have he : cell \ {(0:Point)} =ᵐ[volume] cell := by
      filter_upwards [hne] with x hx
      simp [hx]
    rw [← Measure.restrict_congr_set he]
    exact hc.aestronglyMeasurable (measurableSet_Icc.diff (measurableSet_singleton _))
  have hi := (Kernel.near_integrable (by linarith : α-1 < 1) (2*π)).const_mul C
  refine hi.integrableOn.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc),
    ae_restrict_of_ae hne] with z hz hn
  rw [TorusKernel.cell_eq,mem_closedBall_zero_iff] at hz
  have hpos := norm_pos_iff.mpr hn
  have hb := (hD z hn (by linarith [pi_pos])).2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hpos (Kernel.norm_le_radius z) (by linarith)) hC.le)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg ‖z‖)).trans_eq ?_
  rw [Kernel.near, indicator_of_mem (mem_ball_zero_iff.mpr
    (show ‖z‖ < 2*π by linarith [pi_pos])), mul_left_comm, ← Real.rpow_natCast,
    ← Real.rpow_add hpos]
  congr 2
  push_cast
  ring

/-- This constant depends on the exponent and the period, independently of
the number of summands and their plateau radii. -/
def weightedMass (α : ℝ) : ℝ := ∫ z in cell, ‖z‖^2 * ‖fderiv ℝ (kernel α) z‖

theorem velocity_gradient_bound (hα : 0 < α) (h1 : α < 1) (hf : SmoothPeriodic f)
    (hp : f =ᶠ[𝓝 0] fun _ => 0) {B : ℝ} (hb : ∀ z ∈ cell, ‖f z‖ ≤ B * ‖z‖^2) :
    ‖fderiv ℝ (Synthesis.velocity α f) 0‖ ≤ B * weightedMass α := by
  rw [(velocity_hasFDerivAt hα h1 hf hp).fderiv, weightedMass, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((weighted_integrable hα h1).const_mul B)
  filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc)] with z hz
  rw [norm_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb z hz) (norm_nonneg _)

theorem even_derivative_zero (he : ∀ z, f (-z) = f z) : fderiv ℝ f 0 = 0 := by
  have h : (fun z ↦ f ((-1 : ℝ) • z)) = f := by funext z; simp [he]
  have hd := congrArg (fun g ↦ fderiv ℝ g 0) h
  rw [fderiv_comp_smul, neg_one_smul, smul_zero] at hd
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun L : Point →L[ℝ] ℝ ↦ L v) hd
  change -(fderiv ℝ f 0 v) = fderiv ℝ f 0 v at hv
  change fderiv ℝ f 0 v = 0
  linarith

/-- Taylor bound by two mean value estimates. -/
theorem even_quadratic (hf : ContDiff ℝ 2 f) (he : ∀ z, f (-z) = f z)
    {B : ℝ} (hB : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ B) (z : Point) :
    ‖f z - f 0‖ ≤ B * ‖z‖^2 := by
  have h0 := (norm_nonneg _).trans (hB 0)
  have hD (y : Point) : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B := by
    have h := hB y
    rw [show (2:ℕ) = 1+1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
    exact h
  have h' (y : Point) (hy : y ∈ closedBall (0:Point) ‖z‖) : ‖fderiv ℝ f y‖ ≤ B*‖z‖ := by
    have hd := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (hf.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiable
        (by simp) x) (fun x _ ↦ hD x) (mem_univ 0) (mem_univ y)
    rw [even_derivative_zero he, sub_zero, sub_zero] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) h0)
  have h := (convex_closedBall (0:Point) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ hf.differentiable (by norm_num) x) h' (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_zero_iff.mpr le_rfl)
  rw [sub_zero, mul_assoc, ← sq] at h
  exact h

open StripSpace StripSpace.Parameters Outer
variable {b : Parameters} {x : b.space} {T : ℝ} {θ : Path} {u : Velocity} {q : ℕ → Path}

/-- The finite intersection of the initial plateaux can shrink with the
finite set. Its preimage under the one common inverse flow is still open
around zero. This avoids assuming any uniform lower bound on the radius. -/
theorem partial_plateau (hδ : 0 < b.δ) (s : Finset ℕ) (x : b.space) :
    b.partialSum s x =ᶠ[𝓝 0] fun _ ↦ ∑ j ∈ s, b.amplitude x j := by
  have hw := b.stripBounds x.property
  have hp := Plateau.plateau_neighborhoods hδ hw.first hw.later
  have h : ∀ᶠ z in 𝓝 0, ∀ j ∈ s, profile x j z = 1 :=
    (eventually_all_finset _).mpr (fun j _ ↦ hp j)
  filter_upwards [h] with z hz
  exact Finset.sum_congr rfl (fun j hj ↦ by simp [term,hz j hj])

variable (h : Solves b.α (b.series univ x) T θ u) (hq : Passives b x T u q)

include h hq in
theorem terminal_plateau (hα : b.α < 1) (hδ : 0 < b.δ) (s : Finset ℕ) :
    terminal b x T q s =ᶠ[𝓝 0] fun _ ↦ 0 := by
  obtain ⟨K,hK⟩ := InverseTrace.lipschitz h
  have ht : Tendsto (InverseTrace.back h (endpoint h)) (𝓝 0) (𝓝 0) := by
    have ht := (hK (endpoint h)).continuous.tendsto 0
    rwa [InverseTrace.zero hα.le h (b.even_series univ x)] at ht
  rw [pullback h hq]
  filter_upwards [ht.eventually (partial_plateau hδ s x)] with z hz
  exact sub_eq_zero.mpr hz

include h hq in
theorem terminal_quadratic (hα : b.α < 1) (hδ : 0 < b.δ) (hc : 0 < b.c) (hL : 1 < b.L 0)
    (hstep : ∀ n, b.L (n+1) = b.L n ^ (5/4 : ℝ)) :
    ∃ B : ℝ, ∀ s z, ‖terminal b x T q s z‖ ≤ B * ‖z‖^2 := by
  obtain ⟨K,hK,hback⟩ := InverseTrace.norm_bound hα.le h (b.even_series univ x)
  obtain ⟨D,hD⟩ := b.partial_sums hc hL hstep 2
  refine ⟨D*K^2,fun s z ↦ ?_⟩
  have hp : b.partialSum s x 0 = ∑ j ∈ s, b.amplitude x j := (partial_plateau hδ s x).eq_of_nhds
  have he : ∀ y, b.partialSum s x (-y) = b.partialSum s x y := by
    intro y
    exact Finset.sum_congr rfl (fun j _ ↦ by simp [term,(b.stripBounds x.property).even])
  simp only [pullback h hq, ← hp, Function.comp_apply]
  refine (even_quadratic ((b.smooth_partialSum s x).1.of_le (by simp)) he (hD s x) _).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hback _ z) 2)
    ((norm_nonneg _).trans (hD s x 0))

include h hq in
/-- The last inequality of §6. The proof uses the actual Fourier multiplier
through its heat representation. No operator-bound hypothesis is needed. -/
theorem uniform_terminal_gradient (hα : 0 < b.α) (h1 : b.α < 1) (hδ : 0 < b.δ)
    (hc : 0 < b.c) (hL : 1 < b.L 0) (hstep : ∀ n, b.L (n+1) = b.L n ^ (5/4 : ℝ)) :
    ∃ M : ℝ, ∀ s, ‖fderiv ℝ (Synthesis.velocity b.α (terminal b x T q s)) 0‖ ≤ M := by
  obtain ⟨B,hB⟩ := terminal_quadratic h hq h1 hδ hc hL hstep
  refine ⟨B * weightedMass b.α,fun s ↦ ?_⟩
  have hf : SmoothPeriodic (terminal b x T q s) := by
    rw [pullback h hq]
    have hs := smooth_pullback h hq s
    exact ⟨hs.1.sub contDiff_const,fun y k ↦ by simp only [hs.2 y k]⟩
  exact velocity_gradient_bound hα h1 hf (terminal_plateau h hq h1 hδ s) (fun z _ ↦ hB s z)

include h hq in
theorem no_growth (hα : 0 < b.α) (h1 : b.α < 1) (hδ : 0 < b.δ)
    (hc : 0 < b.c) (hL : 1 < b.L 0) (hstep : ∀ n, b.L (n+1) = b.L n ^ (5/4 : ℝ))
    {c : ℝ} (hpos : 0 < c) :
    ¬∀ n : ℕ, c * Scales.H (b.L 0) n ≤
      ‖fderiv ℝ (Synthesis.velocity b.α (terminal b x T q (Finset.range (n+1)))) 0‖ := by
  intro hg
  obtain ⟨M,hM⟩ := uniform_terminal_gradient h hq hα h1 hδ hc hL hstep
  exact Scales.no_uniform_bound hL hpos hg ⟨M,fun n ↦ hM (Finset.range (n+1))⟩

end Gsqg.TorusGradient
