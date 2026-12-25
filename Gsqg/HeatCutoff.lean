module

public import Gsqg.HeatAnalytic
public import Gsqg.MovingFrame

@[expose] public section

/-!
# Rotated Gevrey cutoff error

Lemma 6.2(b). The rotated potential is obtained by pulling the two cutoffs
back by the orthogonal frame. Its singular part agrees with the plane kernel
near zero. All bounds use the same constant for every scale and frame.
-/

noncomputable section
open Set Filter Real Metric
open scoped ContDiff Real Topology
namespace Gsqg.HeatCutoff
open HeatKernel HeatBound HeatVelocity HeatRegularity HeatAnalytic MovingFrame

variable {α ℓ C : ℝ} {z e : Point} {ρ : ℝ → ℝ}

/-- The Gevrey hypotheses used in Section 6. -/
structure Cutoff (ρ : ℝ → ℝ) (C : ℝ) : Prop where
  positive : 0 < C
  smooth : ContDiff ℝ ∞ ρ
  plateau : ∀ t, |t| ≤ 1/2 → ρ t = 1
  support : ∀ t, 1 ≤ |t| → ρ t = 0
  gevrey : ∀ n : ℕ, ∀ t, |iteratedDeriv n ρ t| ≤ C^(n+1) * (n.factorial:ℝ)^2

def frame (he : dot e e = 1) : Point ≃L[ℝ] Point where
  toFun := rotation e
  invFun := transpose e
  left_inv := transpose_rotation he
  right_inv := rotation_transpose he
  map_add' := map_add _
  map_smul' := map_smul _
  continuous_toFun := (rotation e).continuous
  continuous_invFun := (transpose e).continuous

theorem frame_det (he : dot e e = 1) : LinearMap.det (frame he).toContinuousLinearMap.toLinearMap = 1 :=
  rotation_det he

theorem transpose_radius (he : dot e e = 1) (z : Point) :
    Kernel.radius (transpose e z) = Kernel.radius z := by
  unfold Kernel.radius
  congr 1
  rw [transpose_apply]
  simp only [dot,J_apply]
  unfold dot at he
  linear_combination (z.1^2+z.2^2) * he

theorem transpose_norm (he : dot e e = 1) : ‖transpose e‖ ≤ 2 := by
  refine (transpose e).opNorm_le_bound (by norm_num) fun z ↦ ?_
  refine (Kernel.norm_le_radius _).trans ?_
  rw [transpose_radius he]
  exact Kernel.radius_le _

private theorem velocity_rotate (he : dot e e = 1) (G : Field) :
    Kernel.rotate (frame he) (Kernel.velocity G) = Kernel.velocity (G ∘ (frame he).symm) := by
  funext x
  let L := fderiv ℝ G (transpose e x)
  have h₁ : transpose e (1,0) = e.1 • ((1,0) : Point) - e.2 • ((0,1) : Point) := by
    ext <;> simp [transpose_apply,dot,J_apply]
  have h₂ : transpose e (0,1) = e.2 • ((1,0) : Point) + e.1 • ((0,1) : Point) := by
    ext <;> simp [transpose_apply,dot,J_apply]
  rw [Kernel.rotate, Kernel.velocity, Kernel.velocity, ContinuousLinearEquiv.comp_right_fderiv]
  change rotation e (-L (0,1), L (1,0)) = (-L (transpose e (0,1)),L (transpose e (1,0)))
  rw [rotation_apply,h₁,h₂,map_add,map_sub,map_smul,map_smul,map_smul,map_smul]
  ext <;> simp <;> ring

def localized (α : ℝ) (ρ : ℝ → ℝ) (ℓ : ℝ) (e z : Point) : ℝ :=
  ρ (ℓ⁻¹ * (transpose e z).1) * ρ (ℓ⁻¹ * (transpose e z).2) * planePotential α z

theorem localized_eq (he : dot e e = 1) (α : ℝ) (ρ : ℝ → ℝ) (ℓ : ℝ) :
    Kernel.rotate (frame he) (Kernel.velocity (Kernel.potential α (coefficient α) ρ ℓ⁻¹)) =
      Kernel.velocity (localized α ρ ℓ e) := by
  rw [velocity_rotate he]
  congr 1
  funext z
  change Kernel.potential α (coefficient α) ρ ℓ⁻¹ (transpose e z) = _
  rw [Kernel.potential,localized,planePotential,transpose_radius he,mul_assoc]

theorem localized_near (hc : Cutoff ρ C) (he : dot e e = 1) (hl : 0 < ℓ)
    (hz : Kernel.radius z < ℓ/2) (α : ℝ) :
    localized α ρ ℓ e z = planePotential α z := by
  have h := Kernel.norm_le_radius (transpose e z)
  rw [transpose_radius he,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at h
  have ha (t : ℝ) (ht : |t| ≤ Kernel.radius z) : |ℓ⁻¹ * t| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hl),inv_mul_le_iff₀ hl]
    linarith
  rw [localized,hc.plateau _ (ha _ h.1),hc.plateau _ (ha _ h.2),one_mul,one_mul]

theorem localized_far (hc : Cutoff ρ C) (he : dot e e = 1) (hl : 0 < ℓ)
    (hz : 2*ℓ < Kernel.radius z) (α : ℝ) : localized α ρ ℓ e z = 0 := by
  have h := Kernel.radius_le (transpose e z)
  rw [transpose_radius he,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at h
  have ha (t : ℝ) (ht : ℓ ≤ |t|) : 1 ≤ |ℓ⁻¹ * t| := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hl),le_inv_mul_iff₀ hl,mul_one]
    exact ht
  have hu : ℓ ≤ max |(transpose e z).1| |(transpose e z).2| := by linarith
  rcases le_max_iff.mp hu with h | h
  · rw [localized,hc.support _ (ha _ h),zero_mul,zero_mul]
  · rw [localized,hc.support _ (ha _ h),mul_zero,zero_mul]

def recover : Point →L[ℝ] (Point →L[ℝ] ℝ) where
  toFun y := HeatGradient.dot (y.2,-y.1)
  map_add' x y := by
    apply ContinuousLinearMap.ext
    intro w
    simp [HeatGradient.dot_apply]
    ring
  map_smul' c x := by
    apply ContinuousLinearMap.ext
    intro w
    simp [HeatGradient.dot_apply]
    ring
  cont := by unfold HeatGradient.dot; fun_prop

theorem recover_norm : ‖recover‖ ≤ 2 := by
  refine recover.opNorm_le_bound (by norm_num) fun z ↦ ?_
  refine (HeatGradient.dot_norm (z.2,-z.1)).trans ?_
  simp only [abs_neg,Prod.norm_def,Real.norm_eq_abs]
  linarith [le_max_left |z.1| |z.2|,le_max_right |z.1| |z.2|]

theorem recover_eq (G : Field) : fderiv ℝ G = recover ∘ Kernel.velocity G := by
  funext x
  apply ContinuousLinearMap.ext
  intro y
  let L := fderiv ℝ G x
  change L y = HeatGradient.dot (L (1,0),- -L (0,1)) y
  have hy : y = y.1 • ((1,0):Point) + y.2 • ((0,1):Point) := by ext <;> simp
  rw [HeatGradient.dot_apply]
  conv_lhs => rw [hy,map_add,map_smul,map_smul]
  simp
  ring

private def curl : (Point →L[ℝ] ℝ) →L[ℝ] Point :=
  (-(ContinuousLinearMap.apply ℝ ℝ (show Point from (0,1)))).prod
    (ContinuousLinearMap.apply ℝ ℝ (show Point from (1,0)))

private theorem curl_norm : ‖curl‖ ≤ 1 := by
  refine curl.opNorm_le_bound zero_le_one fun L ↦ ?_
  change ‖(-L (0,1),L (1,0))‖ ≤ _
  rw [Prod.norm_def,norm_neg,one_mul]
  exact max_le ((L.le_opNorm _).trans (by simp [Prod.norm_def]))
    ((L.le_opNorm _).trans (by simp [Prod.norm_def]))

theorem velocity_derivative (G : Field) (hs : ContDiffAt ℝ ∞ G z) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (Kernel.velocity G) z‖ ≤ ‖iteratedFDeriv ℝ (n+1) G z‖ := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ G) z := hs.fderiv_right (by simp)
  change ‖iteratedFDeriv ℝ n (curl ∘ fderiv ℝ G) z‖ ≤ _
  rw [curl.iteratedFDeriv_comp_left hd (by simp), ← norm_iteratedFDeriv_fderiv]
  exact (curl.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_of_le_one_left (norm_nonneg _) curl_norm)


def matrixPotential (α : ℝ) (ρ : ℝ → ℝ) (M : Mat) (x : Point) :=
  ρ ((M x).1) * ρ ((M x).2) * planePotential α x

def errorMatrix (α : ℝ) (ρ : ℝ → ℝ) (M : Mat) :=
  kernel α - Kernel.velocity (matrixPotential α ρ M)

def error (α : ℝ) (ρ : ℝ → ℝ) (ℓ : ℝ) (e : Point) :=
  kernel α - Kernel.velocity (localized α ρ ℓ e)

theorem error_eq (α : ℝ) (ρ : ℝ → ℝ) (ℓ : ℝ) (e : Point) :
    error α ρ ℓ e = errorMatrix α ρ (ℓ⁻¹ • transpose e) := rfl

theorem error_rotate (he : dot e e = 1) (α : ℝ) (ρ : ℝ → ℝ) (ℓ : ℝ) :
    error α ρ ℓ e = kernel α -
      Kernel.rotate (frame he) (Kernel.velocity (Kernel.potential α (coefficient α) ρ ℓ⁻¹)) := by
  rw [localized_eq he]
  rfl

theorem plane_smooth (α : ℝ) (hz : z ≠ 0) : ContDiffAt ℝ ∞ (planePotential α) z := by
  have he : z.1 ^ 2 + z.2 ^ 2 ≠ 0 := by
    intro h
    have := Kernel.radius_pos hz
    simp [Kernel.radius,h] at this
  have hr : ContDiffAt ℝ ∞ Kernel.radius z :=
    (show ContDiffAt ℝ ∞ (fun y : Point ↦ y.1 ^ 2 + y.2 ^ 2) z by fun_prop).sqrt he
  exact contDiffAt_const.mul (hr.rpow_const_of_ne (p := -α) (Kernel.radius_pos hz).ne')

theorem plane_odd (α : ℝ) (z : Point) : plane α (-z) = -plane α z := by
  have he : planePotential α = Kernel.potential α (coefficient α) (fun _ ↦ 1) 0 := by
    funext x
    simp [planePotential, Kernel.potential]
  rw [plane,he]
  exact Kernel.velocity_odd α (coefficient α) (ρ := fun _ ↦ 1) (fun _ ↦ rfl) _ _

private theorem odd_zero {f : Point → Point} (ho : ∀ z, f (-z) = -f z) : f 0 = 0 := by
  have h := ho 0
  rw [neg_zero] at h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  ext <;> simp at h₁ h₂ ⊢ <;> linarith

theorem kernel_all (hα : 0 < α) (h1 : α < 1) (hz : z ∈ box) :
    kernel α z = plane α z + regular α z := by
  by_cases h : z = 0
  · rw [h,odd_zero (kernel_odd α),odd_zero (plane_odd α),odd_zero (regular_odd α),zero_add]
  exact kernel_eq hα h1 hz h

theorem matrix_near (hc : Cutoff ρ C) {M : Mat} (hz : ‖M z‖ < 1/2) (α : ℝ) :
    matrixPotential α ρ M =ᶠ[𝓝 z] planePotential α := by
  filter_upwards [M.continuous.continuousAt.norm.eventually (gt_mem_nhds hz)] with x hx
  change ‖M x‖ < 1/2 at hx
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at hx
  rw [matrixPotential,hc.plateau _ hx.1.le,hc.plateau _ hx.2.le,one_mul,one_mul]

theorem errorMatrix_near (hα : 0 < α) (h1 : α < 1) (hc : Cutoff ρ C)
    {M : Mat} (hz : z ∈ box) (hsmall : ‖M z‖ < 1/2) :
    errorMatrix α ρ M z = regular α z := by
  rw [errorMatrix,Pi.sub_apply,Kernel.velocity,(matrix_near hc hsmall α).fderiv_eq,
    kernel_all hα h1 hz]
  exact add_sub_cancel_left _ _

theorem matrix_smooth (hc : Cutoff ρ C) (α : ℝ) (M : Mat) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : Mat × Point ↦ matrixPotential α ρ q.1 q.2) (M,z) := by
  have hd : ContDiffAt ℝ ∞ (fun q : Mat × Point ↦ q.1 q.2) (M,z) :=
    contDiffAt_fst.clm_apply contDiffAt_snd
  exact ((hc.smooth.contDiffAt.comp _ hd.fst).mul
    (hc.smooth.contDiffAt.comp _ hd.snd)).mul ((plane_smooth α hz).comp (M,z) (g := planePotential α) (f := Prod.snd) contDiffAt_snd)

theorem localized_smooth (hc : Cutoff ρ C) (α ℓ : ℝ) (e : Point) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (localized α ρ ℓ e) z :=
  (matrix_smooth hc α (ℓ⁻¹ • transpose e) hz).comp z (contDiffAt_const.prodMk contDiffAt_id)

private theorem velocity_smooth (hc : Cutoff ρ C) (α : ℝ) (M : Mat) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : Mat × Point ↦ Kernel.velocity (matrixPotential α ρ q.1) q.2) (M,z) := by
  have hd : ContDiffAt ℝ ∞ (fun w : Mat × Point ↦ fderiv ℝ (matrixPotential α ρ w.1) w.2) (M,z) := by
    refine ContDiffAt.fderiv_succ (f := fun w : Mat × Point ↦ matrixPotential α ρ w.1)
      (g := Prod.snd) ?_ (by fun_prop)
    rw [show (∞ : WithTop ℕ∞) + 1 = ∞ by simp]
    exact (matrix_smooth hc α M hz).comp ((M,z),z)
      (g := fun q : Mat × Point ↦ matrixPotential α ρ q.1 q.2)
      (f := fun w : (Mat × Point) × Point ↦ (w.1.1,w.2))
      (show ContDiffAt ℝ ∞ (fun w : (Mat × Point) × Point ↦ (w.1.1,w.2)) ((M,z),z) by fun_prop)
  exact (hd.clm_apply (contDiffAt_const (c := ((0,1) : Point)))).neg.prodMk
    (hd.clm_apply (contDiffAt_const (c := ((1,0) : Point))))

/-- Joint smoothness in a matrix argument avoids differentiating the angle
or recovering a scale parameter. Even a singular matrix is allowed here. -/
theorem joint_smooth (hα : 0 < α) (h1 : α < 1) (hc : Cutoff ρ C) :
    ContDiffOn ℝ ∞ (fun q : Mat × Point ↦ errorMatrix α ρ q.1 q.2) (univ ×ˢ box) := by
  rintro ⟨M,z⟩ ⟨_,hz⟩
  change z ∈ box at hz
  by_cases hne : z = 0
  · subst z
    have hr := (regular_smooth hα h1).contDiffAt (isOpen_ball.mem_nhds hz)
    have hcont : Continuous (fun q : Mat × Point ↦ ‖q.1 q.2‖) := by fun_prop
    have hs : ‖M 0‖ < 1/2 := by simp
    apply ContDiffAt.contDiffWithinAt
    refine (hr.comp (M,(0:Point)) (f := Prod.snd) contDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hs),
      continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hz)] with q hq hq'
    exact errorMatrix_near hα h1 hc hq' hq
  have hk : ContDiffAt ℝ ∞ (kernel α) z :=
    (component_smooth hα h1 (show UnitDirection (0,-1) by simp [UnitDirection]) hz hne).prodMk
      (component_smooth hα h1 (show UnitDirection (1,0) by simp [UnitDirection]) hz hne)
  exact ((hk.comp (M,z) (f := Prod.snd) contDiffAt_snd).sub
    (velocity_smooth hc α M hne)).contDiffWithinAt

theorem error_smooth (hα : 0 < α) (h1 : α < 1) (hc : Cutoff ρ C) (ℓ : ℝ) (e : Point) :
    ContDiffOn ℝ ∞ (error α ρ ℓ e) box := by
  rw [error_eq]
  exact (joint_smooth hα h1 hc).comp (f := fun z : Point ↦ (ℓ⁻¹ • transpose e,z))
    (g := fun q : Mat × Point ↦ errorMatrix α ρ q.1 q.2) (contDiffOn_const.prodMk contDiffOn_id)
    (fun z hz ↦ ⟨mem_univ _,hz⟩)

end Gsqg.HeatCutoff
