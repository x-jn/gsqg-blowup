module

public import Gsqg.GeneralExterior
public import Gsqg.ComparisonField
public import Gsqg.GevreyBump

@[expose] public section

/-!
# The rough field on its full domain in (H4)

For a source supported almost everywhere in the prescribed rectangle, the
potential differentiates under the integral at every point with |Y| > 2γ.
Only the distance from the evaluation point to this rectangle enters the
domination argument. No universal lower bound on that distance is used.
The velocity convolution itself exists on the whole plane for 0 < α < 1.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace Gsqg.RoughPhysicalFull

open ExteriorGaussian (Source Rough)
open HeatAnalytic (plane planePotential)

variable {R γ c₁ L α : ℝ} {θ : Source}

/-- The true support rectangle from (H4). -/
def rectangle (R γ : ℝ) : Set Point :=
  Icc (-(2*R)) (2*R) ×ˢ Icc (-(2*γ)) (2*γ)

private theorem support (h : Rough R γ c₁ L θ) :
    ∀ᵐ p ∂volume, θ p ≠ 0 → p ∈ rectangle R γ := by
  filter_upwards [h.support] with p hp hne using
    ⟨abs_le.mp (hp hne).1,abs_le.mp (hp hne).2⟩

private theorem plane_continuous (α : ℝ) : ContinuousOn (plane α) {0}ᶜ := by
  intro z hz
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (planePotential α)) z :=
    (HeatCutoff.plane_smooth α hz).fderiv_right (by simp)
  exact (MatrixContinuity.turn.continuous.continuousAt.comp hd.continuousAt).continuousWithinAt

/-- On this ball all displacements from the support lie in a single
compact subset of the punctured plane. -/
private theorem away {x : Point} (hx : 2*γ < |x.2|) (R : ℝ) :
    ∃ r > 0, ∃ K : Set Point, IsCompact K ∧ K ⊆ {0}ᶜ ∧
      ∀ y ∈ closedBall x r, ∀ p ∈ rectangle R γ, y-p ∈ K := by
  have hn : ∀ᶠ y : Point in 𝓝 x, 2*γ < |y.2| :=
    continuous_snd.abs.continuousAt.eventually (lt_mem_nhds hx)
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp hn
  have hc : IsCompact (rectangle R γ) := isCompact_Icc.prod isCompact_Icc
  have hK := ((isCompact_closedBall x r).prod hc).image
    (show Continuous (fun t : Point × Point => t.1-t.2) from continuous_fst.sub continuous_snd)
  refine ⟨r,hr,_,hK,?_,fun y hy p hp => ⟨(y,p),⟨hy,hp⟩,rfl⟩⟩
  rintro _ ⟨⟨y,p⟩,⟨hy,hp⟩,rfl⟩
  change y - p ≠ 0
  intro he
  have hv : 2*γ < |y.2| := hr' hy
  rw [sub_eq_zero.mp he] at hv
  exact hv.not_ge (abs_le.mpr hp.2)

/-- The potential and velocity in the physical, unscaled variables are
absolutely integrable in the source variable. The derivative is an
ambient two-sided derivative at each point of the entire open region. -/
theorem data (h : Rough R γ c₁ L θ) (α : ℝ) (x : Point) (hx : 2*γ < |x.2|) :
    Integrable (fun p => planePotential α (x-p) * θ p) ∧
    Integrable (fun p => θ p • plane α (x-p)) ∧
    HasFDerivAt (ExteriorJets.potential α θ)
      (HeatCutoff.recover (Kernel.convolve (plane α) θ x)) x := by
  obtain ⟨r,hr,K,hK,hK',hd⟩ := away hx R
  have hθ : Integrable θ := memLp_one_iff_integrable.mp (Lp.memLp θ)
  have hs := support h
  let F := fun y p : Point => planePotential α (y-p) * θ p
  have hc : ContinuousOn (planePotential α) {0}ᶜ :=
    fun _ hz => (HeatCutoff.plane_smooth α hz).continuousAt.continuousWithinAt
  have hp := hc.measurable_of_countable_compl (by simp)
  have hf (y : Point) : AEStronglyMeasurable (F y) :=
    (hp.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      hθ.aestronglyMeasurable
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn (hc.mono hK')
  have hi : Integrable (F x) := (hθ.norm.const_mul A).mono' (hf x) (by
    filter_upwards [hs] with p hp'
    by_cases he : θ p = 0
    · simp [F,he]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (hA _ (hd x (mem_closedBall_self hr.le) p (hp' he))) (norm_nonneg _)))
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn ((plane_continuous α).mono hK')
  have hpm := (plane_continuous α).measurable_of_countable_compl (by simp)
  let V := fun y p : Point => θ p • plane α (y-p)
  have hm : AEStronglyMeasurable (V x) :=
    hθ.aestronglyMeasurable.smul (hpm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hb : ∀ᵐ p ∂volume, ∀ y ∈ closedBall x r, ‖V y p‖ ≤ ‖θ p‖ * M := by
    filter_upwards [hs] with p hp' y hy
    by_cases he : θ p = 0
    · simp [V,he]
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
      (hM _ (hd y hy p (hp' he))) (norm_nonneg _))
  have hv : Integrable (V x) := (hθ.norm.mul_const M).mono' hm (by
    filter_upwards [hb] with p hp' using hp' x (mem_closedBall_self hr.le))
  refine ⟨hi,hv,?_⟩
  let D := fun y p : Point => HeatCutoff.recover (V y p)
  have heq : (∫ p, D x p) = HeatCutoff.recover (Kernel.convolve (plane α) θ x) := by
    rw [Kernel.convolve_eq]
    exact HeatCutoff.recover.integral_comp_comm hv
  rw [← heq]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := D)
    (closedBall_mem_nhds x hr) (Eventually.of_forall hf) hi ?_ ?_
    ((hθ.norm.mul_const M).const_mul ‖HeatCutoff.recover‖) ?_
  · exact HeatCutoff.recover.continuous.comp_aestronglyMeasurable hm
  · filter_upwards [hb] with p hp' y hy
    exact (HeatCutoff.recover.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hp' y hy) (norm_nonneg _))
  · filter_upwards [hs] with p hp' y hy
    by_cases he : θ p = 0
    · simp only [F,D,V,he,mul_zero,zero_smul,map_zero]
      exact hasFDerivAt_const _ _
    have hn : y - p ≠ 0 := hK' (hd y hy p (hp' he))
    have hg := (HeatCutoff.plane_smooth α hn).differentiableAt (by simp)
    have hsub : HasFDerivAt (fun t : Point => planePotential α (t-p))
        (fderiv ℝ (planePotential α) (y-p)) y := by
      simpa using! hg.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const p)
    have heq' : D y p = θ p • fderiv ℝ (planePotential α) (y-p) := by
      rw [HeatCutoff.recover_eq]
      exact map_smul HeatCutoff.recover _ _
    rw [heq']
    exact hsub.mul_const (θ p)

theorem rough_rotated (h : Rough R γ c₁ L θ) (α : ℝ) (x : Point) (hx : 2*γ < |x.2|) :
    EarlyData.rough α θ x = MatrixContinuity.rotatedGradient (ExteriorJets.potential α θ) x := by
  have hd := (data h α x hx).2.2.differentiableAt.hasFDerivAt
  have hy := hd.comp_hasDerivAt_of_eq x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)) rfl
  have hx' := hd.comp_hasDerivAt_of_eq x.1
    ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2)) rfl
  exact Prod.ext (congrArg Neg.neg hy.deriv) hx'.deriv

theorem rotated_eq (h : Rough R γ c₁ L θ) (α : ℝ) (x : Point) (hx : 2*γ < |x.2|) :
    MatrixContinuity.rotatedGradient (ExteriorJets.potential α θ) x =
      Kernel.convolve (plane α) θ x := by
  change Kernel.velocity (ExteriorJets.potential α θ) x = _
  rw [Kernel.velocity,(data h α x hx).2.2.fderiv]
  ext <;> simp [HeatCutoff.recover,HeatGradient.dot_apply]

theorem rough_eq (h : Rough R γ c₁ L θ) (α : ℝ) (x : Point) (hx : 2*γ < |x.2|) :
    EarlyData.rough α θ x = Kernel.convolve (plane α) θ x :=
  (rough_rotated h α x hx).trans (rotated_eq h α x hx)

/-- The global extension of the velocity used in the residual exists
also at source points. This uses the singular integral bound with zero
reciprocal cutoff and requires only the almost everywhere size bound. -/
theorem velocity_integrable (h : Rough R γ c₁ L θ) (ha : 0 < α) (h1 : α < 1) (x : Point) :
    Integrable (fun z => θ (x-z) • plane α z) ∧
    Integrable (fun p => θ p • plane α (x-p)) := by
  have hc := GevreyBump.cutoff
  obtain ⟨_,_,hb⟩ := Kernel.planar_velocity_bound α (HeatKernel.coefficient α) ha h1
    (hc.smooth.of_le (by simp)) (fun _ hs => hc.support _ hs.le)
  have ht : Integrable θ := memLp_one_iff_integrable.mp (Lp.memLp θ)
  have hu : ∀ᵐ p ∂volume, ‖θ p‖ ≤ Real.exp (-(c₁*L)) := by
    simpa only [Real.norm_eq_abs] using h.size
  have hi := (hb 0 le_rfl θ _ ht (Real.exp_pos _).le hu x).1
  rw [← ComparisonField.plane_eq α hc] at hi
  refine ⟨hi,?_⟩
  have hPlane : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  simpa only [sub_sub_cancel] using hi.comp_sub_left x

/-- On every time slice of every ordinary input the very same exterior
velocity used in the construction realizes (H4) on its stated domain. -/
theorem physical {s : GeneralInputs.Params} (q : GeneralInputs.Datum s) (t : s.I)
    (x : Point) (hx : 2*s.γ < |x.2|) :
    GeneralExterior.V₁ q t x =
        MatrixContinuity.rotatedGradient (ExteriorJets.potential s.α (q.θ t)) x ∧
    GeneralExterior.V₁ q t x = Kernel.convolve (plane s.α) (q.θ t) x := by
  rw [GeneralExterior.V₁_at]
  exact ⟨rough_rotated (q.rough t) s.α x hx,rough_eq (q.rough t) s.α x hx⟩

end Gsqg.RoughPhysicalFull
