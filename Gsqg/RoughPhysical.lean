module

public import Gsqg.EarlyData
public import Gsqg.HeatCutoff
public import Gsqg.MatrixContinuity
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

/-!
# The rough velocity on the physical bands

Lemma 5.4(c) and the cutoff in Lemma 5.10. The stream function used
for Fourier synthesis is the physical planar potential. On a neighborhood
of each point in the two closed bands the convolution differentiates
classically, even for an L¹ source supported only almost everywhere in
the required box. This identifies the sign and normalization of the
velocity in the early transport equation.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace Gsqg.RoughPhysical
open ExteriorGaussian HeatAnalytic

variable {γ R c₁ L α : ℝ} {θ : Source}

private theorem separated {x p : Point} (hx : 1/8 < |x.2|) (hp : p ∈ box R) :
    x - p ≠ 0 := by
  intro he
  exact hx.not_ge (sub_eq_zero.mp he ▸ abs_le.mpr hp.2)

private theorem plane_continuous (α : ℝ) : ContinuousOn (plane α) {0}ᶜ := by
  intro z hz
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (planePotential α)) z :=
    (HeatCutoff.plane_smooth α hz).fderiv_right (by simp)
  exact (MatrixContinuity.turn.continuous.continuousAt.comp hd.continuousAt).continuousWithinAt

/-- Both integrals are genuine Bochner integrals. The velocity is
written in the source variable here, while `Kernel.convolve` integrates
in the displacement variable. -/
theorem band_data (h : Rough R γ c₁ L θ) (hγ : γ ≤ 1/16) (hα : 0 < α) (h₁ : α < 1)
    (x : Point) (hx : |x.2| ∈ Icc (1/2:ℝ) (3/2)) :
    Integrable (fun p => θ p • plane α (x-p)) ∧
    HasFDerivAt (ExteriorJets.potential α θ)
      (HeatCutoff.recover (Kernel.convolve (plane α) θ x)) x := by
  have hi := convolution_integrable hα h₁ θ (h.in_slab hγ) x.1
    (band_region hx (mem_closedBall_self (by norm_num)))
  have hθ : Integrable θ := memLp_one_iff_integrable.mp (Lp.memLp θ)
  have hs := h.box_support hγ
  have hn : ∀ᶠ y : Point in 𝓝 x, 1/8 < |y.2| :=
    continuous_snd.abs.continuousAt.eventually (lt_mem_nhds (by linarith [hx.1]))
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp hn
  have hc : IsCompact (box R) := isCompact_Icc.prod isCompact_Icc
  have hK := ((isCompact_closedBall x r).prod hc).image
    (show Continuous (fun t : Point × Point => t.1-t.2) from continuous_fst.sub continuous_snd)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn ((plane_continuous α).mono (by
    rintro _ ⟨⟨y,p⟩,⟨hy,hp⟩,rfl⟩
    exact separated (hr' hy) hp))
  have hpm := (plane_continuous α).measurable_of_countable_compl (by simp)
  let V := fun y p : Point => θ p • plane α (y-p)
  have hm : AEStronglyMeasurable (V x) :=
    hθ.aestronglyMeasurable.smul (hpm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hb : ∀ᵐ p ∂volume, ∀ y ∈ closedBall x r, ‖V y p‖ ≤ ‖θ p‖ * M := by
    filter_upwards [hs] with p hp y hy
    by_cases he : θ p = 0
    · simp [V,he]
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
      (hM _ ⟨(y,p),⟨hy,hp he⟩,rfl⟩) (norm_nonneg _))
  have hv : Integrable (V x) := (hθ.norm.mul_const M).mono' hm (by
    filter_upwards [hb] with p hp using hp x (mem_closedBall_self hr.le))
  refine ⟨hv,?_⟩
  let F := fun y p : Point => planePotential α (y-p) * θ p
  let D := fun y p : Point => HeatCutoff.recover (V y p)
  have heq : (∫ p, D x p) = HeatCutoff.recover (Kernel.convolve (plane α) θ x) := by
    rw [Kernel.convolve_eq]
    exact HeatCutoff.recover.integral_comp_comm hv
  rw [← heq]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := D)
    (closedBall_mem_nhds x hr) ?_ hi ?_ ?_
    ((hθ.norm.mul_const M).const_mul ‖HeatCutoff.recover‖) ?_
  · have hh : ContinuousOn (planePotential α) {0}ᶜ :=
      fun _ hz => (HeatCutoff.plane_smooth α hz).continuousAt.continuousWithinAt
    have hp := hh.measurable_of_countable_compl (by simp)
    exact Eventually.of_forall fun y =>
      (hp.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        hθ.aestronglyMeasurable
  · exact HeatCutoff.recover.continuous.comp_aestronglyMeasurable hm
  · filter_upwards [hb] with p hp y hy
    exact (HeatCutoff.recover.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hp y hy) (norm_nonneg _))
  · filter_upwards [hs] with p hp y hy
    by_cases he : θ p = 0
    · simp only [F,D,V,he,mul_zero,zero_smul,map_zero]
      exact hasFDerivAt_const _ _
    have hd := (HeatCutoff.plane_smooth α (separated (hr' hy) (hp he))).differentiableAt
      (by simp)
    have hsub : HasFDerivAt (fun t : Point => planePotential α (t-p))
        (fderiv ℝ (planePotential α) (y-p)) y := by
      simpa using! hd.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const p)
    have heq' : D y p = θ p • fderiv ℝ (planePotential α) (y-p) := by
      rw [HeatCutoff.recover_eq]
      exact map_smul HeatCutoff.recover _ _
    rw [heq']
    exact hsub.mul_const (θ p)

/-- A two-sided derivative of the potential in the ambient plane. -/
theorem potential_derivative (h : Rough R γ c₁ L θ) (hγ : γ ≤ 1/16)
    (hα : 0 < α) (h₁ : α < 1) (x : Point) (hx : |x.2| ∈ Ioo (1/2:ℝ) (3/2)) :
    HasFDerivAt (ExteriorJets.potential α θ)
      (HeatCutoff.recover (Kernel.convolve (plane α) θ x)) x :=
  (band_data h hγ hα h₁ x (Ioo_subset_Icc_self hx)).2

theorem partials_rotated (h : Rough R γ c₁ L θ) (hγ : γ ≤ 1/16)
    (hα : 0 < α) (h₁ : α < 1) (x : Point) (hx : |x.2| ∈ Icc (1/2:ℝ) (3/2)) :
    (-Partials.dy (ExteriorJets.potential α θ) x, Partials.dx (ExteriorJets.potential α θ) x) =
      MatrixContinuity.rotatedGradient (ExteriorJets.potential α θ) x := by
  have hd := (band_data h hγ hα h₁ x hx).2.differentiableAt.hasFDerivAt
  have hy := hd.comp_hasDerivAt_of_eq x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)) rfl
  have hx' := hd.comp_hasDerivAt_of_eq x.1
    ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2)) rfl
  exact Prod.ext (congrArg Neg.neg hy.deriv) hx'.deriv

theorem rotated_eq (h : Rough R γ c₁ L θ) (hγ : γ ≤ 1/16)
    (hα : 0 < α) (h₁ : α < 1) (x : Point) (hx : |x.2| ∈ Icc (1/2:ℝ) (3/2)) :
    MatrixContinuity.rotatedGradient (ExteriorJets.potential α θ) x =
      Kernel.convolve (plane α) θ x := by
  change Kernel.velocity (ExteriorJets.potential α θ) x = _
  rw [Kernel.velocity,(band_data h hγ hα h₁ x hx).2.fderiv]
  ext <;> simp [HeatCutoff.recover,HeatGradient.dot_apply]

/-- Simultaneous inversion reverses both coordinate derivatives of an
even field. This identity also holds for Lean's total derivatives on
the complement of the differentiability set. -/
theorem odd_partials {f : Field} (he : ∀ p, f (-p) = f p) (x : Point) :
    Partials.dx f (-x) = -Partials.dx f x ∧ Partials.dy f (-x) = -Partials.dy f x := by
  have hx : (fun t => f (-t,-x.2)) = (fun t => f (t,x.2)) := funext fun t => he (t,x.2)
  have hy : (fun t => f (-x.1,-t)) = (fun t => f (x.1,t)) := funext fun t => he (x.1,t)
  have dx := deriv_comp_neg (fun t => f (t,-x.2)) x.1
  have dy := deriv_comp_neg (fun t => f (-x.1,t)) x.2
  rw [hx] at dx
  rw [hy] at dy
  exact ⟨neg_eq_iff_eq_neg.mp dx.symm,neg_eq_iff_eq_neg.mp dy.symm⟩

/-- The physical contribution of the rough exterior potential to
(st:lev). The derivative is taken after composition with the graph,
including the term from vertical differentiation. -/
theorem graph_term (h : Rough R γ c₁ L θ) (hγ : γ ≤ 1/16)
    (hα : 0 < α) (h₁ : α < 1) {lam x y d : ℝ} (hlam : 0 < lam) {Z : ℝ → ℝ}
    (hZ : HasDerivAt Z d x) (hY : |y + Z x| ∈ Icc (1/2:ℝ) (3/2)) :
    let u := Kernel.convolve (plane α) θ (x/lam,y+Z x)
    lam * deriv (fun t => ExteriorJets.potential α θ (t/lam,y+Z t)) x =
      u.2 - lam*d*u.1 := by
  intro u
  have hd := (band_data h hγ hα h₁ (x/lam,y+Z x) hY).2
  have hv := (hd.comp_hasDerivAt_of_eq x
    (((hasDerivAt_id' x).div_const lam).prodMk (hZ.const_add y)) rfl).deriv
  change deriv (fun t => ExteriorJets.potential α θ (t/lam,y+Z t)) x =
    u.2 * (1/lam) + (-u.1) * d at hv
  rw [hv]
  field_simp
  ring

/-- The spectral expression for the physical convolution. Both first
derivatives are taken on the two-sided neighborhood used in Lemma 5.4(c). -/
theorem spectral_eq (h : Rough R γ c₁ L θ) (hγ : γ ≤ 1/16)
    (hα : 0 < α) (h₁ : α < 1) (x : Point) (hx : |x.2| ∈ Icc (1/2:ℝ) (3/2)) :
    Kernel.convolve (plane α) θ x =
      (-ExteriorJets.jet α θ 0 1 x.1 x.2, ExteriorJets.jet α θ 1 0 x.1 x.2) := by
  rw [← rotated_eq h hγ hα h₁ x hx,← partials_rotated h hγ hα h₁ x hx]
  have hf := ExteriorJets.partial_formula hα h₁ (h.in_slab hγ)
    (band_region hx (mem_closedBall_self (by norm_num))) x.1
  exact Prod.ext (congrArg Neg.neg (hf 0 1)) (hf 1 0)

/-- A bound uniform in horizontal position. -/
theorem velocity_bound (h : Rough R γ c₁ L θ) (hγ : γ ≤ 1/16) (hR : 0 ≤ R)
    (hα : 0 < α) (h₁ : α < 1) (x : Point) (hx : |x.2| ∈ Icc (1/2:ℝ) (3/2)) :
    ‖Kernel.convolve (plane α) θ x‖ ≤
      max (ExteriorJets.constant α 0 1) (ExteriorJets.constant α 1 0) *
        R * Real.exp (-(c₁*L)) := by
  rw [spectral_eq h hγ hα h₁ x hx,Prod.norm_def,norm_neg,Real.norm_eq_abs,
    Real.norm_eq_abs,mul_assoc]
  have hb := ExteriorJets.jet_bound hα h₁ hx x.1
  refine max_le ((hb 0 1 θ).trans ?_) ((hb 1 0 θ).trans ?_)
  · exact mul_le_mul (le_max_left _ _) (h.mass hγ hR) (norm_nonneg _)
      (le_max_of_le_left (ExteriorJets.constant_nonneg hα h₁ _ _))
  · exact mul_le_mul (le_max_right _ _) (h.mass hγ hR) (norm_nonneg _)
      (le_max_of_le_left (ExteriorJets.constant_nonneg hα h₁ _ _))

theorem rough_rotated_closed (h : Rough R γ c₁ L θ) (hγ : γ ≤ 1/16)
    (hα : 0 < α) (h₁ : α < 1) (x : Point) (hx : |x.2| ∈ Icc (1/2:ℝ) (3/2)) :
    EarlyData.rough α θ x = MatrixContinuity.rotatedGradient (ExteriorJets.potential α θ) x :=
  partials_rotated h hγ hα h₁ x hx

theorem rough_rotated (h : Rough R γ c₁ L θ) (hγ : γ ≤ 1/16)
    (hα : 0 < α) (h₁ : α < 1) (x : Point) (hx : |x.2| ∈ Ioo (1/2:ℝ) (3/2)) :
    EarlyData.rough α θ x = MatrixContinuity.rotatedGradient (ExteriorJets.potential α θ) x :=
  rough_rotated_closed h hγ hα h₁ x (Ioo_subset_Icc_self hx)

theorem rough_eq_closed (h : Rough R γ c₁ L θ) (hγ : γ ≤ 1/16)
    (hα : 0 < α) (h₁ : α < 1) (x : Point) (hx : |x.2| ∈ Icc (1/2:ℝ) (3/2)) :
    EarlyData.rough α θ x = Kernel.convolve (plane α) θ x := by
  rw [rough_rotated_closed h hγ hα h₁ x hx]
  exact rotated_eq h hγ hα h₁ x hx

/-- The rough field used in Lemma 5.10 is precisely the prescribed
physical field wherever the cutoff can be nonzero. -/
theorem rough_eq (h : Rough R γ c₁ L θ) (hγ : γ ≤ 1/16)
    (hα : 0 < α) (h₁ : α < 1) (x : Point) (hx : |x.2| ∈ Ioo (1/2:ℝ) (3/2)) :
    EarlyData.rough α θ x = Kernel.convolve (plane α) θ x :=
  rough_eq_closed h hγ hα h₁ x (Ioo_subset_Icc_self hx)

/-- After cutoff the physical identity holds on the whole plane. -/
theorem cut_eq (h : Rough R γ c₁ L θ) (hγ : γ ≤ 1/16)
    (hα : 0 < α) (h₁ : α < 1) (x : Point) :
    EarlyGraph.cutoff x • EarlyData.rough α θ x =
      EarlyGraph.cutoff x • Kernel.convolve (plane α) θ x := by
  by_cases hx : x ∈ EarlyGraph.region
  · rw [rough_eq h hγ hα h₁ x hx]
  · rw [(EarlyGraph.cutoff_off x hx).eq_of_nhds,zero_smul,zero_smul]

/-- Even representatives almost everywhere suffice for exact pointwise
oddness, including the two closed bands. -/
theorem rough_odd (α : ℝ) (he : ∀ᵐ p ∂volume, θ (-p) = θ p) (x : Point) :
    EarlyData.rough α θ (-x) = -EarlyData.rough α θ x := by
  obtain ⟨hx,hy⟩ := odd_partials (ExteriorJets.potential_even α he) x
  exact Prod.ext (congrArg Neg.neg hy) hx

/-- Replacing the cutoff velocity by the physical one in (S1).
Only a nonzero derivative can see the exterior field. The plateau
conditions place every such evaluation strictly outside the rough slab. -/
theorem transport (h : Rough R γ c₁ L θ) (hγ : γ ≤ 1/16)
    (hα : 0 < α) (h₁ : α < 1) {W : Field}
    (hi : ∀ z, |z.2| ≤ 17/20 → W z = 1)
    (ho : ∀ z, 23/20 ≤ |z.2| → W z = 0)
    {V : Point → Point} (hV : ∀ z, 2*γ < |z.2| → V z = Kernel.convolve (plane α) θ z)
    (x : Point) :
    fderiv ℝ W x (EarlyGraph.cutoff x • EarlyData.rough α θ x) = fderiv ℝ W x (V x) := by
  by_cases he : fderiv ℝ W x = 0
  · simp [he]
  obtain ⟨hl,hu⟩ := MatrixContinuity.gradient_band hi ho he
  rw [cut_eq h hγ hα h₁ x, EarlyGraph.cutoff_one x ⟨by linarith,by linarith⟩,
    one_smul,hV x (by linarith)]

/-- Restricting the true planar velocity to moving sources and points.
The uniform mass bound only enters through continuity of the Fourier jets. -/
theorem physical_continuous {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    {q : P → Source} {x : P → Point}
    (hα : 0 < α) (h₁ : α < 1) (hγ : γ ≤ 1/16) (hR : 0 ≤ R)
    (hq : Continuous q) (hh : ∀ z, Rough R γ c₁ L (q z))
    (hx : Continuous x) (hb : ∀ z, |(x z).2| ∈ Icc (1/2:ℝ) (3/2)) :
    Continuous (fun z => Kernel.convolve (plane α) (q z) (x z)) := by
  have he : (fun z => EarlyData.rough α (q z) (x z)) =
      (fun z => Kernel.convolve (plane α) (q z) (x z)) :=
    funext fun z => rough_eq_closed (hh z) hγ hα h₁ _ (hb z)
  rw [← he]
  exact EarlyData.rough_continuous hα h₁ hγ hR hq hh hx hb

end Gsqg.RoughPhysical
