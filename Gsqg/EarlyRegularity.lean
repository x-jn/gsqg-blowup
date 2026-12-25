module

public import Gsqg.EarlyKernel
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-!
# Recovery of spatial regularity after the early-time iteration

For Lemma 5.10, the highest derivative of a limit jet is initially available
only almost everywhere. Rademacher and dominated differentiation give a
pointwise derivative of its convolution. Approximation of the kernel in L¹
allows one to put this last derivative on a *smooth* kernel in the proof of
joint continuity. No pointwise time dependence of the original kernel or
of the almost-everywhere derivatives is used.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Convolution NNReal ContDiff
namespace Gsqg.EarlyRegularity
open EarlyKernel

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {S M K : ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (L : Point →L[ℝ] E →L[ℝ] F)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem lip {g : Point → E} (hK : 0 ≤ K)
    (hl : ∀ x y, ‖g x - g y‖ ≤ K * ‖x - y‖) : LipschitzWith K.toNNReal g := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal K hK]
  exact hl x y

/-- Push the derivative onto a bounded Lipschitz input at a given point.
The exceptional set may depend on that point. -/
theorem convolution_deriv {k : Point → Point} {g : Point → E} (hk : Integrable k)
    (hg : ∀ x, ‖g x‖ ≤ K) (hl : ∀ x y, ‖g x - g y‖ ≤ K * ‖x - y‖) (x : Point) :
    Integrable (fun z => (L (k z)).comp (fderiv ℝ g (x-z))) ∧
    HasFDerivAt (k ⋆[L, volume] g) (∫ z, (L (k z)).comp (fderiv ℝ g (x-z))) x := by
  let := FiniteDimensional.completeSpace ℝ E
  have hLip := lip ((norm_nonneg _).trans (hg 0)) hl
  have hme : ∀ y : Point, AEStronglyMeasurable (fun z => L (k z) (g (y-z))) volume := by
    have hL : Continuous (fun p : Point × E => L p.1 p.2) :=
      (L.continuous.comp continuous_fst).clm_apply continuous_snd
    intro y
    exact hL.comp_aestronglyMeasurable (hk.aestronglyMeasurable.prodMk
      (hLip.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  have hb := (hk.norm.const_mul ‖L‖).mul_const K
  refine hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := fun y z => L (k z) (g (y-z))) univ_mem (fun y _ => hme y) ?_ ?_ ?_ hb ?_
  · exact hb.mono' (hme x) (Eventually.of_forall fun z =>
      (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hg _) (by positivity)))
  · have hcomp : Continuous (fun p : (E →L[ℝ] F) × (Point →L[ℝ] E) => p.1.comp p.2) :=
      continuous_fst.clm_comp continuous_snd
    exact hcomp.comp_aestronglyMeasurable₂
      (L.continuous.comp_aestronglyMeasurable hk.aestronglyMeasurable)
      ((measurable_fderiv ℝ g).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun z y _ => ?_
    rw [← map_sub, mul_assoc (‖L‖ * ‖k z‖)]
    have h := hl (y-z) (x-z)
    rw [sub_sub_sub_cancel_right] at h
    exact (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left h (by positivity))
  · have hae : ∀ᵐ z : Point, DifferentiableAt ℝ g (x-z) :=
      (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae
        (hLip.ae_differentiableAt (μ := volume))
    filter_upwards [hae] with z hz
    have hd := hz.hasFDerivAt.comp (f := fun y => y-z) x (hasFDerivAt_sub_const z)
    rw [ContinuousLinearMap.comp_id] at hd
    exact (L (k z)).hasFDerivAt.comp x hd

/-- Replacing the kernel by a nearby L¹ kernel changes the derivative by
a controlled amount, uniformly in the evaluation point. -/
theorem convolution_deriv_dist {k j : Point → Point} {g : Point → E}
    (hk : Integrable k) (hj : Integrable j)
    (hg : ∀ x, ‖g x‖ ≤ K) (hl : ∀ x y, ‖g x - g y‖ ≤ K * ‖x - y‖) (x : Point) :
    dist (fderiv ℝ (k ⋆[L, volume] g) x) (fderiv ℝ (j ⋆[L, volume] g) x) ≤
      ‖L‖ * K * dist (hk.toL1 k) (hj.toL1 j) := by
  have hK := (norm_nonneg _).trans (hg 0)
  have hLip := lip hK hl
  have he : dist (hk.toL1 k) (hj.toL1 j) = ∫ z, ‖k z - j z‖ := by
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [hk.coeFn_toL1, hj.coeFn_toL1] with z hz hz'
    rw [hz,hz',dist_eq_norm]
  have h₁ := convolution_deriv L hk hg hl x
  have h₂ := convolution_deriv L hj hg hl x
  rw [he,dist_eq_norm,h₁.2.fderiv,h₂.2.fderiv,← integral_sub h₁.1 h₂.1,
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hk.sub hj).norm.const_mul (‖L‖*K))
  refine Eventually.of_forall fun z => ?_
  rw [← ContinuousLinearMap.sub_comp, ← map_sub, mul_right_comm ‖L‖ K]
  have h : ‖fderiv ℝ g (x-z)‖ ≤ K := by
    simpa only [Real.coe_toNNReal K hK] using
      norm_fderiv_le_of_lipschitz ℝ (x₀ := x-z) hLip
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (L.le_opNorm _) h (norm_nonneg _) (by positivity))

variable {k : Icc (0:ℝ) S → Point → Point} {g : Domain S → E}

private theorem smooth_kernel {j : Point → Point} (hj : HasCompactSupport j)
    (hj₁ : ContDiff ℝ 1 j) (hc : Continuous g) (hg : ∀ p, ‖g p‖ ≤ K) :
    Continuous (fun p : Domain S =>
      fderiv ℝ (j ⋆[L, volume] (fun y => g (p.1,y))) p.2) := by
  have hdiff (t : Icc (0:ℝ) S) (x : Point) :
      fderiv ℝ (j ⋆[L, volume] (fun y => g (t,y))) x =
        (fderiv ℝ j ⋆[L.precompL Point, volume] (fun y => g (t,y))) x := by
    have ht : Continuous (fun y => g (t,y)) := hc.comp (continuous_const.prodMk continuous_id)
    exact (hj.hasFDerivAt_convolution_left L hj₁ ht.locallyIntegrable x).fderiv
  simp_rw [hdiff,MeasureTheory.convolution_def]
  let B : (Point →L[ℝ] Point) →L[ℝ] E →L[ℝ] Point →L[ℝ] F := L.precompL Point
  have hLn := norm_nonneg L
  have hB (T : Point →L[ℝ] Point) (e : E) : ‖B T e‖ ≤ ‖L‖ * ‖T‖ * ‖e‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    rw [mul_right_comm (‖L‖ * ‖T‖),mul_assoc ‖L‖]
    exact (L.le_opNorm₂ (T x) e).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (T.le_opNorm _) hLn) (norm_nonneg _))
  have hdj := hj₁.continuous_fderiv one_ne_zero
  have hi : Integrable (fderiv ℝ j) := hdj.integrable_of_hasCompactSupport (hj.fderiv ℝ)
  apply continuous_of_dominated (bound := fun z => ‖L‖ * ‖fderiv ℝ j z‖ * K)
  · intro p
    exact ((B.continuous.comp hdj).clm_apply
      (hc.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable
  · intro p
    exact Eventually.of_forall fun z => (hB _ _).trans
      (mul_le_mul_of_nonneg_left (hg _) (by positivity))
  · exact (hi.norm.const_mul ‖L‖).mul_const K
  · refine Eventually.of_forall fun z => ?_
    exact continuous_const.clm_apply
      (hc.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)))

/-- Uniform spatial Lipschitz bounds and joint continuity of the input
suffice for joint continuity of the extra derivative. This form also
applies with the input a higher tensor derivative. -/
theorem convolution_deriv_continuous (hk : GoodKernel M k)
    (hc : Continuous g) (hg : ∀ p, ‖g p‖ ≤ K)
    (hl : ∀ t x y, ‖g (t,x) - g (t,y)‖ ≤ K * ‖x - y‖) :
    Continuous (fun p : Domain S =>
      fderiv ℝ (k p.1 ⋆[L, volume] (fun y => g (p.1,y))) p.2) := by
  let d := fun (j : Point → Point) (q : Domain S) =>
    fderiv ℝ (j ⋆[L, volume] (fun y => g (q.1,y))) q.2
  let l := fun t => (hk.integrable t).toL1 (k t)
  let D := ‖L‖ * K
  apply continuous_iff_continuousAt.mpr
  intro p
  have hK := (norm_nonneg _).trans (hg p)
  have hD : 0 ≤ D := mul_nonneg (norm_nonneg L) hK
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (4*(D+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : D * δ < ε/4 := by
    have he : δ * (4*(D+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  have dense : Dense {u : Point →₁[volume] Point |
      ∃ j, u =ᵐ[volume] j ∧ HasCompactSupport j ∧ ContDiff ℝ ∞ j} :=
    Lp.dense_hasCompactSupport_contDiff (by simp)
  obtain ⟨u,hu,j,he,hj,hd⟩ := Metric.dense_iff.mp dense (l p.1) δ hδ
  have hi : Integrable j := hd.continuous.integrable_of_hasCompactSupport hj
  have hEq : u = hi.toL1 j := Lp.ext (he.trans hi.coeFn_toL1.symm)
  have hp : D * dist (l p.1) (hi.toL1 j) < ε/4 := by
    rw [←hEq,dist_comm]
    exact (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hu).le hD).trans_lt hsmall
  have hm (q : Domain S) :
      dist (d (k q.1) q) (d j q) ≤ D * dist (l q.1) (hi.toL1 j) :=
    convolution_deriv_dist L (hk.integrable q.1) hi (fun x => hg (q.1,x)) (hl q.1) q.2
  have hlc : Continuous (fun q : Domain S => D * dist (l q.1) (hi.toL1 j)) :=
    continuous_const.mul ((hk.cont.comp continuous_fst).dist continuous_const)
  have hjc : Continuous (d j) := smooth_kernel L hj (hd.of_le (by simp)) hc hg
  filter_upwards [hlc.continuousAt.eventually (gt_mem_nhds hp),
    Metric.tendsto_nhds.mp (hjc.continuousAt (x := p)) (ε/2) (by positivity)] with q hq hh
  change dist (d (k q.1) q) (d (k p.1) p) < ε
  have h₁ : dist (d (k q.1) q) (d j q) < ε/4 := (hm q).trans_lt hq
  have h₂ : dist (d j p) (d (k p.1) p) < ε/4 := by
    rw [dist_comm]
    exact (hm p).trans_lt hp
  linarith [dist_triangle (d (k q.1) q) (d j q) (d (k p.1) p),
    dist_triangle (d j q) (d j p) (d (k p.1) p)]

variable {v : Domain S → Jet ℝ}

/-- The bilinear action on the gradient component. -/
def gradAction : Point →L[ℝ] (Point →L[ℝ] ℝ) →L[ℝ] (Point →L[ℝ] Point) :=
  (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Point Point).flip

theorem gradient_eq (hk : GoodKernel M k) (hv : Good K v) (t : Icc (0:ℝ) S) :
    (fun x => (EarlyKernel.convolution k v (t,x)).2) =
      k t ⋆[gradAction, volume] (fun x => (v (t,x)).2) := by
  funext x
  have h : Integrable (fun z => action (v (t,x-z)) (k t z)) := by
    apply Integrable.mono' ((hk.integrable t).norm.const_mul K)
    · exact continuous_action.comp_aestronglyMeasurable₂
        (hv.cont.comp (continuous_const.prodMk
          (continuous_const.sub continuous_id))).aestronglyMeasurable
        (hk.integrable t).aestronglyMeasurable
    · exact Eventually.of_forall fun z => (action_bound _ _).trans
        (mul_le_mul_of_nonneg_right (hv.bound _) (norm_nonneg _))
  exact ((ContinuousLinearMap.snd ℝ Point (Point →L[ℝ] Point)).integral_comp_comm h).symm

/-- C¹,¹ of the input jet yields a derivative at every point of the
convolved gradient, even for kernels with an integrable singularity. -/
theorem gradient_differentiable (hk : GoodKernel M k) (hv : Good K v) (t : Icc (0:ℝ) S) :
    Differentiable ℝ (fun x => (EarlyKernel.convolution k v (t,x)).2) := by
  rw [gradient_eq hk hv t]
  intro x
  exact (convolution_deriv gradAction (hk.integrable t) (g := fun y => (v (t,y)).2)
    (fun y => (norm_snd_le _).trans (hv.bound (t,y)))
    (fun y z => (norm_snd_le _).trans (hv.lip t y z)) x).2.differentiableAt

set_option maxHeartbeats 450000 in
/-- Joint continuity, including the endpoints of the early time interval. -/
theorem hessian_continuous (hk : GoodKernel M k) (hv : Good K v) :
    Continuous (fun p : Domain S =>
      fderiv ℝ (fun x => (EarlyKernel.convolution k v (p.1,x)).2) p.2) := by
  simp_rw [gradient_eq hk hv]
  exact convolution_deriv_continuous gradAction (g := fun p => (v p).2) (K := K) hk hv.cont.snd
    (fun p => (norm_snd_le _).trans (hv.bound p))
    (fun t y z => (norm_snd_le _).trans (hv.lip t y z))

theorem hessian_bound (hk : GoodKernel M k) (hv : Good K v) (p : Domain S) :
    ‖fderiv ℝ (fun x => (EarlyKernel.convolution k v (p.1,x)).2) p.2‖ ≤ M * K := by
  have hu := good_convolution hk hv
  exact (gradient_differentiable hk hv p.1 p.2).hasFDerivAt.le_of_lip'
    ((norm_nonneg _).trans (hu.bound p)) (Eventually.of_forall fun x =>
      (norm_snd_le _).trans (hu.lip p.1 x p.2))

theorem convolution_contDiff (hk : GoodKernel M k) (hv : Good K v) (t : Icc (0:ℝ) S) :
    ContDiff ℝ 2 (fun x => (EarlyKernel.convolution k v (t,x)).1) := by
  have hu := good_convolution hk hv
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun x => (hu.hasFDerivAt t x).differentiableAt, by simp, ?_⟩
  rw [show fderiv ℝ (fun x => (EarlyKernel.convolution k v (t,x)).1) =
      fun x => (EarlyKernel.convolution k v (t,x)).2 from
    funext fun x => (hu.hasFDerivAt t x).fderiv]
  exact contDiff_one_iff_fderiv.mpr ⟨gradient_differentiable hk hv t,
    (hessian_continuous hk hv).comp (continuous_const.prodMk continuous_id)⟩

end Gsqg.EarlyRegularity
