module

public import Gsqg.FirstPeriodize
public import Gsqg.StripVelocityCore
public import Gsqg.HeatCutoff
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Velocity comparison in Proposition 5.13

Use the physical cell for the error integral. Since δ d = π/4,
its kernel is fixed as δ varies, including near the origin where the
singular terms cancel. The area of the active strip is O(δ), yielding
O(δ^α) in the rescaled velocity and O(δ^(1+α)) in its derivative.
-/

noncomputable section
namespace Gsqg.FirstVelocityError
open MeasureTheory Real Set Filter Metric
open scoped ContDiff Topology
open FirstPeriodize (lift)
open MovingFrame (Mat)
open HeatRegularity (box box_mem)
open HeatVelocity (kernel)
open GevreyBump (ρ)
open LevelVelocity (Kd)

variable {α δ B C : ℝ} {w f : Field} {x z : Point}

def d (δ : ℝ) := 2*π/δ/8

theorem d_pos (hd : 0 < δ) : 0 < d δ := by unfold d; positivity

def cut (α : ℝ) := VelocityPhysical.cutoff α ρ (π/4)

def error (α : ℝ) := kernel α - cut α

theorem smooth (hα : 0 < α) (h1 : α < 1) : ContDiffOn ℝ ∞ (error α) box := by
  let M : Mat := (π/4)⁻¹ • ContinuousLinearMap.id ℝ Point
  have he : Kernel.potential α (HeatKernel.coefficient α) ρ (π/4)⁻¹ =
      HeatCutoff.matrixPotential α ρ M := by
    funext z
    simp [Kernel.potential,HeatCutoff.matrixPotential,M,HeatAnalytic.planePotential,mul_assoc]
  rw [error,cut,VelocityPhysical.cutoff,he]
  exact (HeatCutoff.joint_smooth hα h1 GevreyBump.cutoff).comp
    (f := fun z : Point => (M,z)) (contDiffOn_const.prodMk contDiffOn_id)
    (fun z hz => ⟨mem_univ _,hz⟩)

def correction (α : ℝ) (f : Field) := TorusKernel.velocity (error α) f

def jacobian (α : ℝ) (f : Field) : Mat := ∫ z in cell, f z • fderiv ℝ (error α) (-z)

def zone := closedBall (0:Point) (3*π/2)

theorem zone_sub : zone ⊆ box := fun _ hz => box_mem (mem_closedBall_zero_iff.mp hz)

theorem in_zone (hx : ‖x‖ ≤ π/2) (hz : z ∈ cell) : x-z ∈ zone := by
  rw [TorusKernel.cell_eq,mem_closedBall_zero_iff] at hz
  exact mem_closedBall_zero_iff.mpr (by linarith [norm_sub_le x z])

theorem diff (hα : 0 < α) (h1 : α < 1) (hx : ‖x‖ ≤ π/2) (hz : z ∈ cell) :
    ContDiffAt ℝ ∞ (error α) (x-z) :=
  (smooth hα h1).contDiffAt (isOpen_ball.mem_nhds (zone_sub (in_zone hx hz)))

theorem derivative (hα : 0 < α) (h1 : α < 1) (hf : ContinuousOn f cell) :
    HasFDerivAt (correction α f) (jacobian α f) 0 := by
  let U := ball (0:Point) (π/2)
  let F := fun x z : Point ↦ f z • error α (x-z)
  have hU : U ∈ 𝓝 (0:Point) := ball_mem_nhds _ (by positivity)
  have hK : IsCompact cell := isCompact_Icc
  have hh : ContinuousOn (fun p : Point × Point => f p.2) (U ×ˢ cell) :=
    hf.comp continuous_snd.continuousOn (fun _ h => h.2)
  have hc : ContinuousOn F.uncurry (U ×ˢ cell) := by
    apply hh.smul
    intro p hp
    exact ((diff hα h1 (mem_ball_zero_iff.mp hp.1).le hp.2).continuousAt.comp
      (f := fun p : Point × Point => p.1-p.2)
      (continuous_fst.sub continuous_snd).continuousAt).continuousWithinAt
  have hd (x : Point) (hx : x ∈ U) (z : Point) (hn : z ∈ cell) :
      HasFDerivAt (fun y ↦ F y z) (f z • fderiv ℝ (error α) (x-z)) x := by
    have h := (diff hα h1 (mem_ball_zero_iff.mp hx).le hn).differentiableAt (by simp)
    have h' := (h.hasFDerivAt.comp (f := fun y ↦ y-z) x (hasFDerivAt_sub_const z)).const_smul
      (f z)
    rw [ContinuousLinearMap.comp_id] at h'
    exact h'
  have hd' : ContinuousOn (fun p ↦ fderiv ℝ (fun y ↦ F y p.2) p.1) (U ×ˢ cell) := by
    have hc' : ContinuousOn (fun p : Point × Point ↦ fderiv ℝ (error α) (p.1-p.2))
        (U ×ˢ cell) := by
      intro p hp
      exact (((diff hα h1 (mem_ball_zero_iff.mp hp.1).le hp.2).continuousAt_fderiv
        (by simp)).comp (f := fun p : Point × Point ↦ p.1-p.2)
        (continuous_fst.sub continuous_snd).continuousAt).continuousWithinAt
    exact (hh.smul hc').congr (fun p hp ↦ (hd p.1 hp.1 p.2 hp.2).fderiv)
  have H := hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space (μ := volume)
    (F := F) hU hK hK.measure_lt_top.ne Subset.rfl hc
    (fun z hn x hx ↦ (hd x hx z hn).differentiableAt.differentiableWithinAt) hd'
  have he : (∫ z in cell, fderiv ℝ (fun y ↦ F y z) 0) = jacobian α f := by
    apply setIntegral_congr_fun hK.measurableSet
    intro z hn
    simpa only [zero_sub] using (hd 0 (mem_of_mem_nhds hU) z hn).fderiv
  rw [he] at H
  exact H

structure Supported (w : Field) : Prop where
  vanish : ∀ z : Point, 6/5 ≤ |z.2| → w z = 0
  cont : Continuous w

theorem Supported.cont_lift (h : Supported w) (hd : 0 < δ) (hu : δ ≤ 1) :
    Continuous (lift δ w) :=
  (FirstPeriodize.smooth hd hu h.vanish (contDiff_zero.mpr h.cont)).continuous

def band (δ : ℝ) : Set Point := Icc (-π) π ×ˢ Icc (-2*δ) (2*δ)

theorem band_sub (hu : δ ≤ 1) : band δ ⊆ cell := by
  rw [cell,Icc_prod_eq]
  exact prod_mono Subset.rfl (Icc_subset_Icc (by linarith [pi_gt_three])
    (by linarith [pi_gt_three]))

theorem band_mass (hd : 0 < δ) : volume.real (band δ) = 8*π*δ := by
  rw [band,Measure.volume_eq_prod,measureReal_def,Measure.prod_prod,
    ENNReal.toReal_mul,← measureReal_def,← measureReal_def,
    Real.volume_real_Icc_of_le (by linarith [pi_pos]),Real.volume_real_Icc_of_le (by linarith)]
  ring

theorem vanishes (h : Supported w) (hd : 0 < δ) (hu : δ ≤ 1)
    (hz : z ∈ cell \ band δ) : lift δ w z = 0 := by
  have hm := hz.1
  rw [cell,Icc_prod_eq] at hm
  have hl : 2*δ ≤ |z.2| := by
    by_contra! h'
    have hh := abs_lt.mp h'
    exact hz.2 ⟨hm.1,by linarith [hh.1],hh.2.le⟩
  rw [FirstPeriodize.lift_center hd hu h.vanish (abs_le.mpr hm.2)]
  apply h.vanish
  change 6/5 ≤ |δ⁻¹*z.2|
  rw [abs_mul,abs_of_pos (inv_pos.mpr hd),inv_mul_eq_div,le_div_iff₀ hd]
  linarith

theorem area_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Supported w) (hd : 0 < δ) (hu : δ ≤ 1)
    (hw : ∀ z, ‖w z‖ ≤ B) {F : Point → E} (hf : ∀ z ∈ cell, ‖F z‖ ≤ C) :
    ‖∫ z in cell, lift δ w z • F z‖ ≤ 8*π*C*B*δ := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (show MeasurableSet cell from measurableSet_Icc) (band_sub hu)
    (fun z hz => by rw [vanishes h hd hu hz,zero_smul])]
  have hh : IsCompact (band δ) := isCompact_Icc.prod isCompact_Icc
  refine (norm_setIntegral_le_of_norm_le_const (C := B*C) hh.measure_lt_top ?_).trans_eq ?_
  · intro z hz
    rw [norm_smul]
    exact mul_le_mul (hw _) (hf _ (band_sub hu hz)) (norm_nonneg _)
      ((norm_nonneg _).trans (hw z))
  · rw [band_mass hd]; ring

structure Uniform (α C : ℝ) : Prop where
  positive : 0 < C
  value : ∀ z ∈ zone, ‖error α z‖ ≤ C
  slope : ∀ z ∈ zone, ‖fderiv ℝ (error α) z‖ ≤ C

theorem uniform (hα : 0 < α) (h1 : α < 1) : ∃ C, Uniform α C := by
  have h := smooth hα h1
  have hs : IsCompact zone := isCompact_closedBall _ _
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuousOn (h.continuousOn.mono zone_sub)
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn
    ((h.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono zone_sub)
  refine ⟨max 1 (max A D),lt_max_of_lt_left zero_lt_one,?_,?_⟩
  · exact fun z hz => (hA z hz).trans (le_max_of_le_right (le_max_left _ _))
  · exact fun z hz => (hD z hz).trans (le_max_of_le_right (le_max_right _ _))

theorem Uniform.correction_bound (hc : Uniform α C)
    (h : Supported w) (hd : 0 < δ) (hu : δ ≤ 1)
    (hw : ∀ z, ‖w z‖ ≤ B) (hx : ‖x‖ ≤ π/2) :
    ‖correction α (lift δ w) x‖ ≤ 8*π*C*B*δ :=
  area_bound h hd hu hw (fun _ hz => hc.value _ (in_zone hx hz))

theorem Uniform.jacobian_bound (hc : Uniform α C)
    (h : Supported w) (hd : 0 < δ) (hu : δ ≤ 1) (hw : ∀ z, ‖w z‖ ≤ B) :
    ‖jacobian α (lift δ w)‖ ≤ 8*π*C*B*δ := by
  refine area_bound h hd hu hw (F := fun z => fderiv ℝ (error α) (-z)) ?_
  intro z hz
  refine hc.slope _ ?_
  rw [← zero_sub z]
  exact in_zone (by simp; positivity) hz

theorem cut_zero {z : Point} (hz : π/4 < ‖z‖) : cut α z = 0 := by
  exact (Kernel.velocity_support α (HeatKernel.coefficient α) (ρ := ρ)
    (fun t ht => GevreyBump.cutoff.support t ht.le) _ _ (by
      rw [inv_mul_eq_div,one_lt_div (by positivity : 0 < π/4)]
      exact hz)).eq_of_nhds

theorem cut_cell (f : Field) (hx : ‖x‖ ≤ π/2) :
    TorusKernel.velocity (cut α) f x = Kernel.convolve (cut α) f x := by
  rw [TorusKernel.velocity,Kernel.convolve_eq]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  rw [TorusKernel.cell_eq,mem_closedBall_zero_iff,not_le] at hy
  rw [cut_zero (by linarith [norm_sub_norm_le y x,norm_sub_rev y x,pi_pos]),smul_zero]

theorem local_split (hα : 0 < α) (h1 : α < 1) (hf : Continuous f) (hx : ‖x‖ ≤ π/2) :
    TorusKernel.velocity (kernel α) f x =
      Kernel.convolve (cut α) f x + correction α f x := by
  obtain ⟨A,hA⟩ := (isCompact_Icc : IsCompact cell).exists_bound_of_continuousOn hf.continuousOn
  have hi := HeatVelocity.convolution_exists hα h1 hf.aestronglyMeasurable
    ((ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc)).mono hA) x
  have hc : ContinuousOn (fun z => f z • error α (x-z)) cell := by
    apply hf.continuousOn.smul
    exact (smooth hα h1).continuousOn.comp (f := fun z : Point => x-z)
      (continuous_const.sub continuous_id).continuousOn (fun _ hz => zone_sub (in_zone hx hz))
  rw [← cut_cell f hx,← sub_eq_iff_eq_add,correction,TorusKernel.velocity,
    TorusKernel.velocity,TorusKernel.velocity,← integral_sub hi (hc.integrableOn_compact isCompact_Icc)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro z _
  simp only [error,Pi.sub_apply,smul_sub,sub_sub_cancel]

theorem scale (hd : 0 < δ) (f : Field) (x : Point) :
    δ^(α-1) • Kernel.convolve (cut α) f (δ • x) =
    Kd ρ α (d δ) (fun y => f (δ • y)) x := by
  let O := ContinuousLinearEquiv.refl ℝ Point
  have h := Kernel.convolution_scale α (HeatKernel.coefficient α) ρ (d δ)⁻¹ hd O
    (by simp [O]) f x
  have hδ : (d δ)⁻¹/δ = (π/4)⁻¹ := by
    unfold d
    field_simp
    ring
  rw [hδ] at h
  change δ⁻¹ • Kernel.convolve (cut α) f (δ • x) =
    δ^(-α) • Kd ρ α (d δ) (fun y => f (δ • y)) x at h
  rw [Real.rpow_sub_one hd.ne',div_eq_mul_inv,mul_smul,h,← mul_smul,
    ← Real.rpow_add hd,add_neg_cancel,Real.rpow_zero,one_smul]

theorem single (h : Supported w) (hd : 0 < δ) (hu : δ ≤ 1) (hx : |x.2| ≤ 3/2) :
    Kd ρ α (d δ) (fun y => lift δ w (δ • y)) x = Kd ρ α (d δ) w x := by
  rw [Kd,Kd,Kernel.convolve,Kernel.convolve]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : d δ < ‖z‖
  · have hi := Kernel.velocity_support α (HeatKernel.coefficient α)
      (ρ := ρ) (fun a ha => GevreyBump.cutoff.support a ha.le) (d δ)⁻¹ z
      (by rw [inv_mul_eq_div,one_lt_div (d_pos hd)]; exact hz)
    rw [hi.eq_of_nhds,Pi.zero_apply,smul_zero,smul_zero]
  have h₁ : |z.2| ≤ d δ :=
    (le_max_right |z.1| |z.2|).trans (by simpa [Prod.norm_def] using le_of_not_gt hz)
  have h₂ : 3*δ ≤ π := by linarith [pi_gt_three]
  have h₃ : 3 ≤ π/δ := (le_div_iff₀ hd).mpr h₂
  have hm : |(x-z).2| ≤ (2*π/δ)/2 := by
    rw [Prod.snd_sub]
    refine (abs_sub _ _).trans ?_
    unfold d at h₁
    rw [mul_div_assoc] at h₁ ⊢
    linarith
  have hh : lift δ w (δ • (x-z)) = w (x-z) := FirstPeriodize.extend_center hd hu h.vanish hm
  rw [hh]

def Kper (α δ : ℝ) (w : Field) (x : Point) :=
  δ^(α-1) • TorusKernel.velocity (kernel α) (lift δ w) (δ • x)

theorem local_eq (hα : 0 < α) (h1 : α < 1) (h : Supported w)
    (hd : 0 < δ) (hu : δ ≤ 1) (hx : |x.2| ≤ 3/2) (hy : ‖δ • x‖ ≤ π/2) :
    Kper α δ w x = Kd ρ α (d δ) w x + δ^(α-1) • correction α (lift δ w) (δ • x) := by
  rw [Kper,local_split hα h1 (h.cont_lift hd hu) hy,smul_add,scale hd,single h hd hu hx]

def shift (r : ℝ) (w : Field) : Field := fun z => w (z+(r,0))

theorem Supported.shifted (h : Supported w) (r : ℝ) : Supported (shift r w) := by
  refine ⟨?_,h.cont.comp (continuous_id.add continuous_const)⟩
  intro z hz
  exact h.vanish _ (by simpa using hz)

theorem lift_shift (hd : 0 < δ) (hu : δ ≤ 1) (h : Supported w) (r : ℝ) :
    lift δ (shift r w) = shift (δ*r) (lift δ w) := by
  funext y
  have hh : |(y+(δ*r,0)).2 - 2*π*FirstPeriodize.n y| ≤ π := by
    simpa using FirstPeriodize.centered y
  change lift δ (shift r w) y = lift δ w (y+(δ*r,0))
  rw [(FirstPeriodize.lift_local hd hu h.vanish hh).eq_of_nhds]
  unfold lift shift
  congr 1
  ext <;> simp [FirstPeriodize.chart,FirstPeriodize.offset,mul_add,hd.ne']

theorem velocity_shift (hα : 0 < α) (h1 : α < 1) (hf : Continuous f)
    (hp : Periodic f) (r : ℝ) (x : Point) :
    TorusKernel.velocity (kernel α) f (x+(r,0)) =
    TorusKernel.velocity (kernel α) (shift r f) x := by
  let F (y : Point) := f y • kernel α (x+(r,0)-y)
  have hp' : Periodic F := by
    intro y k
    have he : x+(r,0)-(y+lattice k) = x+(r,0)-y+lattice (-k) := by
      simp only [show lattice (-k) = -lattice k by ext <;> simp [lattice]]
      abel
    simp only [F,hp y k,he,HeatVelocity.kernel_periodic α _ (-k)]
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact cell).exists_bound_of_continuousOn hf.continuousOn
  have hi : IntegrableOn F cell := HeatVelocity.convolution_exists hα h1 hf.aestronglyMeasurable
    ((ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc)).mono hB) _
  refine (TorusConvolution.integral_sub_right hp' hi (-(r,0))).symm.trans ?_
  unfold TorusKernel.velocity
  simp only [F,sub_neg_eq_add,add_sub_add_right_eq_sub,shift]

theorem kd_shift (α d r : ℝ) (x : Point) (w : Field) :
    Kd ρ α d w (x+(r,0)) = Kd ρ α d (shift r w) x := by
  simp only [Kd,Kernel.convolve,shift,add_sub_right_comm x (r,0)]

theorem kper_shift (hα : 0 < α) (h1 : α < 1) (hd : 0 < δ) (hu : δ ≤ 1)
    (h : Supported w) (hp : ∀ X Y, w (X+2*π/δ,Y) = w (X,Y)) (r : ℝ) (x : Point) :
    Kper α δ w (x+(r,0)) = Kper α δ (shift r w) x := by
  rw [Kper,Kper,lift_shift hd hu h,smul_add,show δ • ((r,0) : Point) = (δ*r,0) by simp,
    velocity_shift hα h1 (h.cont_lift hd hu) (FirstPeriodize.periodic hd hu h.vanish hp)]

theorem Uniform.velocity (hc : Uniform α C) (hα : 0 < α) (h1 : α < 1)
    (hd : 0 < δ) (hu : δ ≤ 1) (h : Supported w) (hw : ∀ z, ‖w z‖ ≤ B)
    (hp : ∀ X Y, w (X+2*π/δ,Y) = w (X,Y)) (x : Point) (hx : |x.2| ≤ 3/2) :
    ‖Kper α δ w x - Kd ρ α (d δ) w x‖ ≤ 8*π*C*B*δ^α := by
  let y : Point := (0,x.2)
  have hy : ‖δ • y‖ ≤ π/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) hu)
    simpa [y,Prod.norm_def] using (hx.trans (by linarith [pi_gt_three] : (3:ℝ)/2 ≤ π/2))
  have hh : y+(x.1,0) = x := by simp [y]
  have ht := kper_shift hα h1 hd hu h hp x.1 y
  have ht' := kd_shift α (d δ) x.1 y w
  rw [hh] at ht ht'
  rw [ht,ht',local_eq (x := y) hα h1 (h.shifted x.1) hd hu hx hy,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < δ^(α-1))]
  refine (mul_le_mul_of_nonneg_left
    (hc.correction_bound (h.shifted x.1) hd hu (fun _ => hw _) hy) (by positivity)).trans_eq ?_
  rw [Real.rpow_sub_one hd.ne']
  field_simp

def R (α δ : ℝ) (w : Field) := δ^α • jacobian α (lift δ w)

theorem Uniform.matrix (hc : Uniform α C) (hd : 0 < δ) (hu : δ ≤ 1)
    (h : Supported w) (hw : ∀ z, ‖w z‖ ≤ B) :
    ‖R α δ w‖ ≤ 8*π*C*B*δ^(1+α) := by
  rw [R,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < δ^α)]
  refine (mul_le_mul_of_nonneg_left (hc.jacobian_bound h hd hu hw) (by positivity)).trans_eq ?_
  rw [Real.rpow_add hd,Real.rpow_one]
  ring

theorem scaled_derivative (hd : 0 < δ) (α : ℝ) (F : Point → Point) :
    fderiv ℝ (δ^(α-1) • (fun z => F (δ • z))) 0 = δ^α • fderiv ℝ F 0 := by
  rw [fderiv_const_smul_field,Pi.smul_apply,fderiv_comp_smul,smul_zero,
    ← mul_smul,Real.rpow_sub_one hd.ne',div_mul_cancel₀ _ hd.ne']

theorem matrix_kernel (hα : 0 < α) (h1 : α < 1) (hd : 0 < δ) (hu : δ ≤ 1)
    (h : Supported w) (hb : ∀ z, w z ∈ Icc (0:ℝ) 1)
    (hi : ∀ z : Point, |z.2| ≤ 17/20 → w z = 1) :
    δ^α • fderiv ℝ (TorusKernel.velocity (kernel α) (lift δ w)) 0 =
      fderiv ℝ (Kd ρ α (d δ) w) 0 + R α δ w := by
  let F := correction α (lift δ w)
  let G : Point → Point := δ^(α-1) • (fun z => F (δ • z))
  have he : Kper α δ w =ᶠ[𝓝 0] Kd ρ α (d δ) w + G := by
    filter_upwards [ball_mem_nhds (0:Point) zero_lt_one] with y hy
    rw [mem_ball_zero_iff] at hy
    apply local_eq hα h1 h hd hu
    · have h' : |y.2| ≤ ‖y‖ := by simp [Prod.norm_def]
      linarith
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (by linarith [pi_gt_three])
  have hF : HasFDerivAt F (jacobian α (lift δ w)) 0 :=
    derivative hα h1 (h.cont_lift hd hu).continuousOn
  have hg : DifferentiableAt ℝ G 0 := by
    have h' : DifferentiableAt ℝ F (δ • (0:Point)) := by
      rw [smul_zero]; exact hF.differentiableAt
    exact (h'.comp (f := fun x => δ • x) 0
      (differentiableAt_id.const_smul δ)).const_smul _
  have hk : DifferentiableAt ℝ (Kd ρ α (d δ) w) 0 := by
    obtain ⟨_,_,hh⟩ := MatrixContinuity.potential_cutoff
      (GevreyBump.cutoff.smooth.of_le (by simp)) GevreyBump.cutoff.support
      (HeatKernel.coefficient α) α
    rw [LevelVelocity.Kd_matrix]
    exact (MatrixContinuity.velocity_hasFDerivAt (hh _ (d_pos hd)) h1 h.cont hb hi).differentiableAt
  rw [← scaled_derivative hd]
  change fderiv ℝ (Kper α δ w) 0 = _
  rw [he.fderiv_eq,fderiv_add hk hg]
  exact congrArg (_ + ·) ((scaled_derivative hd α F).trans (congrArg (δ^α • ·) hF.fderiv))

theorem actual (hα : 0 < α) (h1 : α < 1) (hd : 0 < δ) (hu : δ ≤ 1)
    (h : Supported w) (hw : ContDiff ℝ ∞ w)
    (hp : ∀ X Y, w (X+2*π/δ,Y) = w (X,Y)) :
    TorusKernel.velocity (kernel α) (lift δ w) = Synthesis.velocity α (lift δ w) :=
  HeatVelocity.velocity_eq_synthesis hα h1 ⟨FirstPeriodize.smooth hd hu h.vanish hw,
    FirstPeriodize.periodic hd hu h.vanish hp⟩

theorem matrix_actual (hα : 0 < α) (h1 : α < 1) (hd : 0 < δ) (hu : δ ≤ 1)
    (h : Supported w) (hw : ContDiff ℝ ∞ w)
    (hp : ∀ X Y, w (X+2*π/δ,Y) = w (X,Y))
    (hb : ∀ z, w z ∈ Icc (0:ℝ) 1) (hi : ∀ z : Point, |z.2| ≤ 17/20 → w z = 1) :
    δ^α • fderiv ℝ (Synthesis.velocity α (lift δ w)) 0 =
      fderiv ℝ (Kd ρ α (d δ) w) 0 + R α δ w := by
  rw [← actual hα h1 hd hu h hw hp]
  exact matrix_kernel hα h1 hd hu h hb hi

theorem Uniform.actual_velocity (hc : Uniform α C) (hα : 0 < α) (h1 : α < 1)
    (hd : 0 < δ) (hu : δ ≤ 1) (h : Supported w) (hs : ContDiff ℝ ∞ w)
    (hw : ∀ z, ‖w z‖ ≤ B) (hp : ∀ X Y, w (X+2*π/δ,Y) = w (X,Y))
    (x : Point) (hx : |x.2| ≤ 3/2) :
    ‖δ^(α-1) • Synthesis.velocity α (lift δ w) (δ • x) -
      Kd ρ α (d δ) w x‖ ≤ 8*π*C*B*δ^α := by
  rw [← actual hα h1 hd hu h hs hp]
  exact hc.velocity hα h1 hd hu h hw hp x hx

theorem jacobian_integrable (hα : 0 < α) (h1 : α < 1) (hf : ContinuousOn f cell) :
    IntegrableOn (fun z => f z • fderiv ℝ (error α) (-z)) cell := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  apply hf.smul
  refine ((smooth hα h1).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).comp
    continuous_neg.continuousOn ?_
  intro z hz
  rw [← zero_sub z]
  exact zone_sub (in_zone (by simp; positivity) hz)

theorem R_sub {u : Field} (hα : 0 < α) (h1 : α < 1) (hd : 0 < δ) (hu : δ ≤ 1)
    (hw : Supported w) (hv : Supported u) :
    R α δ (w-u) = R α δ w - R α δ u := by
  have hi := jacobian_integrable hα h1 (hw.cont_lift hd hu).continuousOn
  have hi' := jacobian_integrable hα h1 (hv.cont_lift hd hu).continuousOn
  have he : jacobian α (lift δ (w-u)) = jacobian α (lift δ w) - jacobian α (lift δ u) := by
    unfold jacobian
    rw [← integral_sub hi hi']
    exact integral_congr_ae (.of_forall fun z =>
      sub_smul (lift δ w z) (lift δ u z) (fderiv ℝ (error α) (-z)))
  rw [R,R,R,he]
  exact smul_sub (δ^α) (jacobian α (lift δ w)) (jacobian α (lift δ u))

theorem Uniform.difference {u : Field} (hc : Uniform α C) (hα : 0 < α) (h1 : α < 1)
    (hd : 0 < δ) (hu : δ ≤ 1) (hw : Supported w) (hv : Supported u)
    (hb : ∀ z, ‖w z - u z‖ ≤ B) :
    ‖R α δ w - R α δ u‖ ≤ 8*π*C*B*δ^(1+α) := by
  rw [← R_sub hα h1 hd hu hw hv]
  exact hc.matrix hd hu ⟨fun z hz => by rw [Pi.sub_apply,hw.vanish z hz,hv.vanish z hz,sub_zero],
    hw.cont.sub hv.cont⟩ hb

end Gsqg.FirstVelocityError
