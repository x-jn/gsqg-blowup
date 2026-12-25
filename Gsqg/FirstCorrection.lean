module

public import Gsqg.FirstKernel
public import Gsqg.FirstVelocityError
public import Gsqg.Quotient

@[expose] public section

/-!
# The actual scalar correction for the first strip

For Proposition 5.13 the graph initially gives only a continuous
periodic source. We remove the pole before differentiating the
convolution. This identifies the velocity at that regularity, so
spatial smoothing by transport can be applied afterwards.
-/

noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace Gsqg.FirstCorrection

open GevreyBump (ρ)
open FirstVelocityError (Supported d Kper correction shift)
open HeatRegularity (box box_mem)
open HeatCutoff (recover)
open FirstPeriodize (lift)
open MatrixContinuity (rotatedGradient turn)
open LevelVelocity (Kd)

variable {α δ P : ℝ} {w f : Field} {x z : Point}

def potential (α P : ℝ) (w : Field) (u : Point) : ℝ :=
  ∫ r in Icc (-(P/2)) (P/2), ∫ v : ℝ,
    FirstKernel.E ρ α P r v * w (u.1-r,u.2-v)

def M : MovingFrame.Mat := (π/4)⁻¹ • ContinuousLinearMap.id ℝ Point

def cutoff (α : ℝ) := HeatCutoff.matrixPotential α ρ M

theorem cutoff_eq (α : ℝ) : cutoff α =
    Kernel.potential α (HeatKernel.coefficient α) ρ (π/4)⁻¹ := by
  funext z
  simp [cutoff,Kernel.potential,HeatCutoff.matrixPotential,M,HeatAnalytic.planePotential,mul_assoc]

theorem cutoff_support (α : ℝ) (z : Point) (h : cutoff α z ≠ 0) : ‖z‖ ≤ π/4 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  have hn (a : ℝ) (ha : π/4 < |a|) : ρ ((π/4)⁻¹*a) = 0 := by
    apply GevreyBump.cutoff.support
    rw [inv_mul_eq_div,abs_div,abs_of_pos (by positivity : 0 < π/4),le_div_iff₀ (by positivity)]
    simpa using ha.le
  change ρ ((π/4)⁻¹*z.1) * ρ ((π/4)⁻¹*z.2) * HeatAnalytic.planePotential α z ≠ 0 at h
  exact ⟨le_of_not_gt fun hg => h (by rw [hn _ hg,zero_mul,zero_mul]),
    le_of_not_gt fun hg => h (by rw [hn _ hg,mul_zero,zero_mul])⟩

open scoped Classical in
/-- A periodic representative with the actual finite value of the
smooth difference assigned at each lattice point. -/
def kernel (α : ℝ) (x : Point) : ℝ :=
  if Quotient.project x = 0 then FirstKernel.core α 0 else
    HeatPotential.potential α x - StripMap.periodize (cutoff α) x

theorem periodic (α : ℝ) : Periodic (kernel α) := by
  have hp := StripMap.periodize_periodic (show π/4 < π by linarith [pi_pos]) (cutoff_support α)
  intro z k
  simp only [kernel,map_add,Quotient.project_lattice,add_zero,
    HeatPotential.potential_periodic α z k,hp z k]

theorem off (hz : z ∈ box) (hn : z ≠ 0) : z ∉ range lattice := by
  rintro ⟨k,rfl⟩
  have hk : k ≠ 0 := by intro h; exact hn (by simp [h,lattice])
  apply HeatRegularity.image_ne hz (neg_ne_zero.mpr hk)
  ext <;> simp [lattice]

theorem regular (α : ℝ) (hz : z ∈ box) (hn : z ≠ 0) :
    kernel α z = HeatPotential.potential α z - cutoff α z := by
  have h : ‖z - lattice 0‖ < 2*π-π/4 := by
    rw [show lattice 0 = 0 by simp [lattice],sub_zero]
    linarith [mem_ball_zero_iff.mp hz]
  rw [kernel,ite_eq_right (mt (Quotient.project_zero_iff z).mp (off hz hn)),
    StripMap.periodize_chart (by linarith [pi_pos] : π/4 < π) (cutoff_support α) h,
    show lattice 0 = 0 by simp [lattice],sub_zero]

theorem near (ha : 0 < α) (h1 : α < 1) :
    kernel α =ᶠ[𝓝 (0:Point)] FirstKernel.core α := by
  have hz : (0:Point) ∈ box := box_mem (by simp; positivity)
  have hm : ‖M 0‖ < 1/2 := by simp
  filter_upwards [isOpen_ball.mem_nhds hz,HeatCutoff.matrix_near GevreyBump.cutoff hm α] with z h h'
  by_cases hn : z = 0
  · simp [hn,kernel]
  rw [regular _ h hn,FirstKernel.split ha h1 h hn,cutoff,h',add_sub_cancel_left]

theorem kernel_derivative (ha : 0 < α) (h1 : α < 1) (hz : z ∈ box) :
    HasFDerivAt (kernel α) (recover (FirstVelocityError.error α z)) z := by
  by_cases hn : z = 0
  · subst z
    have he : FirstVelocityError.error α 0 = HeatCutoff.errorMatrix α ρ M 0 := by
      rw [HeatCutoff.errorMatrix,← cutoff,cutoff_eq]
      rfl
    have hg := ((FirstKernel.core_smooth ha h1).contDiffAt
      (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    rw [he,HeatCutoff.errorMatrix_near ha h1 GevreyBump.cutoff hz (by simp),
      ← FirstKernel.core_velocity ha h1 hz]
    have ht := hg.hasFDerivAt
    rw [HeatCutoff.recover_eq] at ht
    exact ht.congr_of_eventuallyEq (near ha h1)
  have he : kernel α =ᶠ[𝓝 z] fun u => HeatPotential.potential α u - cutoff α u := by
    filter_upwards [isOpen_ball.mem_nhds hz,eventually_ne_nhds hn] with u hu hu'
    exact regular _ hu hu'
  have hc : ContDiffAt ℝ ∞ (cutoff α) z :=
    (HeatCutoff.matrix_smooth GevreyBump.cutoff α M hn).comp z
      (contDiffAt_const.prodMk contDiffAt_id)
  have ht := (ExteriorRotation.potential_derivative ha h1 (off hz hn)).sub
    (hc.differentiableAt (by simp)).hasFDerivAt
  rw [HeatCutoff.recover_eq,Function.comp_apply,cutoff_eq,← map_sub] at ht
  rw [cutoff_eq] at he
  exact ht.congr_of_eventuallyEq he

theorem kernel_continuous (ha : 0 < α) (h1 : α < 1) :
    ContinuousOn (kernel α) box :=
  fun _ hz => (kernel_derivative ha h1 hz).continuousAt.continuousWithinAt

theorem kernel_base (α : ℝ) (ha : 0 < α) (h1 : α < 1)
    (hz : z ∈ box) (hy : |z.2| ≤ π/8) :
    kernel α z = FirstKernel.base ρ α z := by
  by_cases hn : z = 0
  · subst z
    have hp := GevreyBump.cutoff.plateau 0 (by simp)
    simp [kernel,FirstKernel.base,hp]
  have h : ρ ((π/4)⁻¹*z.2) = 1 := by
    apply GevreyBump.cutoff.plateau
    rw [inv_mul_eq_div,abs_div,abs_of_pos (by positivity : 0 < π/4),div_le_iff₀ (by positivity)]
    linarith
  rw [regular _ hz hn,FirstKernel.base_eq ha h1 ρ hz hn]
  change _ - ρ ((π/4)⁻¹*z.1) * ρ ((π/4)⁻¹*z.2) * _ = _
  rw [h,mul_one,inv_mul_eq_div]

def conv (α : ℝ) (f : Field) (x : Point) := ∫ z in cell, kernel α z * f (x-z)

theorem conv_eq (ha : 0 < α) (h1 : α < 1) (hf : Continuous f) (hp : Periodic f) (x : Point) :
    conv α f x = ∫ z in cell, f z * kernel α (x-z) := by
  let g := fun z : Point => kernel α (-z) * f (x+z)
  have hper : Periodic g := by
    intro z k
    simp only [g,neg_add,← add_assoc,hp _ k,
      show -(lattice k) = lattice (-k) by ext <;> simp [lattice],periodic α _ (-k)]
  have hc : ContinuousOn g cell := by
    apply ContinuousOn.mul _ (hf.comp (continuous_const.add continuous_id)).continuousOn
    apply (kernel_continuous ha h1).comp continuous_neg.continuousOn
    intro z hz
    rw [TorusKernel.cell_eq,mem_closedBall_zero_iff] at hz
    apply box_mem
    rw [norm_neg]
    linarith [pi_pos]
  have hn : (∫ z in cell, g (-z)) = ∫ z in cell, g z := by
    have h : MeasurePreserving Neg.neg (volume : Measure Point) volume := by
      rw [Measure.volume_eq_prod]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
        (Measure.measurePreserving_neg (volume : Measure ℝ))
    simpa only [show Neg.neg ⁻¹' cell = cell by ext; simp [cell]] using
      h.setIntegral_preimage_emb measurableEmbedding_neg g cell
  have h := hn.trans (TorusConvolution.integral_sub_right hper
    (hc.integrableOn_compact isCompact_Icc) x).symm
  simpa only [conv,g,neg_neg,← sub_eq_add_neg,neg_sub,add_sub_cancel,mul_comm] using h

def D (α : ℝ) (f : Field) (x z : Point) : Point →L[ℝ] ℝ :=
  f z • recover (FirstVelocityError.error α (x-z))

theorem cont_D (ha : 0 < α) (h1 : α < 1) (hf : Continuous f) :
    ContinuousOn (Function.uncurry (D α f)) (ball (0:Point) (π/2) ×ˢ cell) := by
  have hc : ContinuousOn (fun p : Point × Point => FirstVelocityError.error α (p.1-p.2))
      (ball (0:Point) (π/2) ×ˢ cell) :=
    (FirstVelocityError.smooth ha h1).continuousOn.comp
      (f := fun p : Point × Point => p.1-p.2) (continuous_fst.sub continuous_snd).continuousOn
      (fun _ hp => FirstVelocityError.zone_sub
        (FirstVelocityError.in_zone (mem_ball_zero_iff.mp hp.1).le hp.2))
  exact (hf.comp continuous_snd).continuousOn.smul (recover.continuous.comp_continuousOn hc)

theorem conv_derivative (ha : 0 < α) (h1 : α < 1) (hf : Continuous f) (hp : Periodic f)
    (hx : ‖x‖ < π/2) : HasFDerivAt (conv α f) (recover (correction α f x)) x := by
  let U := ball (0:Point) (π/2)
  let F := fun y z : Point => f z * kernel α (y-z)
  have hU : U ∈ 𝓝 x := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)
  have hk : IsCompact cell := isCompact_Icc
  have hm : MapsTo (fun p : Point × Point => p.1-p.2) (U ×ˢ cell) box :=
    fun _ h => FirstVelocityError.zone_sub
      (FirstVelocityError.in_zone (mem_ball_zero_iff.mp h.1).le h.2)
  have hc : ContinuousOn F.uncurry (U ×ˢ cell) :=
    (hf.comp continuous_snd).continuousOn.mul ((kernel_continuous ha h1).comp
      (continuous_fst.sub continuous_snd).continuousOn hm)
  have hd (y : Point) (hy : y ∈ U) (z : Point) (hz : z ∈ cell) :
      HasFDerivAt (fun a => F a z) (D α f y z) y := by
    have h := ((kernel_derivative ha h1 (hm (show (y,z) ∈ U ×ˢ cell from ⟨hy,hz⟩))).comp
      (f := fun a => a-z) y (hasFDerivAt_sub_const z)).const_mul (f z)
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have hd' : ContinuousOn (fun p => fderiv ℝ (fun a => F a p.2) p.1) (U ×ˢ cell) :=
    (cont_D ha h1 hf).congr (fun p h => (hd p.1 h.1 p.2 h.2).fderiv)
  have ht := hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space (μ := volume)
    (F := F) hU hk hk.measure_lt_top.ne Subset.rfl hc
    (fun z hz y hy => (hd y hy z hz).differentiableAt.differentiableWithinAt) hd'
  have hi : ContinuousOn (fun z => f z • FirstVelocityError.error α (x-z)) cell :=
    hf.continuousOn.smul ((FirstVelocityError.smooth ha h1).continuousOn.comp
      (f := fun z => x-z) (continuous_const.sub continuous_id).continuousOn
      (fun _ hz => FirstVelocityError.zone_sub (FirstVelocityError.in_zone hx.le hz)))
  have he : (∫ z in cell, fderiv ℝ (fun a => F a z) x) = recover (correction α f x) := by
    rw [correction,TorusKernel.velocity,← recover.integral_comp_comm (hi.integrableOn_compact hk)]
    apply setIntegral_congr_fun hk.measurableSet
    intro z hz
    dsimp only
    rw [(hd x (mem_of_mem_nhds hU) z hz).fderiv,map_smul]
    rfl
  rw [he] at ht
  exact ht.congr_of_eventuallyEq (Eventually.of_forall (conv_eq ha h1 hf hp))

theorem dilation (hp : 0 < P) (he : δ = 2*π/P) {g : Field} (hg : IntegrableOn g cell) :
    (∫ r in Icc (-(P/2)) (P/2), ∫ v in Icc (-(P/2)) (P/2), g (δ • (r,v))) =
    (δ^2)⁻¹ * ∫ z in cell, g z := by
  have hd : 0 < δ := he.symm ▸ (show 0 < 2*π/P by positivity)
  have ht : δ * (P/2) = π := by rw [he]; field_simp
  let I := Icc (-(P/2)) (P/2)
  have hm (z : Point) : δ • z ∈ cell ↔ z ∈ I ×ˢ I := by
    rw [TorusKernel.cell_eq,mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
      abs_of_pos hd,← ht,mul_le_mul_iff_right₀ hd,Prod.norm_def,Real.norm_eq_abs,
      Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
    rfl
  let F := fun z : Point => g (δ • z)
  have hEq : (I ×ˢ I).indicator F = fun p : Point => cell.indicator g (δ • p) := by
    funext z
    by_cases h : z ∈ I ×ˢ I
    · rw [indicator_of_mem h,indicator_of_mem ((hm z).mpr h)]
    rw [indicator_of_notMem h,indicator_of_notMem (mt (hm z).mp h)]
  have hPlane : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have hi : IntegrableOn F (I ×ˢ I) := by
    rw [← integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc),hEq]
    exact ((integrable_indicator_iff measurableSet_Icc).mpr hg).comp_smul hd.ne'
  have hx : (∫ z in I ×ˢ I, F z) = (δ^2)⁻¹ * ∫ z in cell, g z := by
    rw [← integral_indicator (measurableSet_Icc.prod measurableSet_Icc),hEq,
      Measure.integral_comp_smul_of_nonneg volume _ δ (hR := hd.le),
      show Module.finrank ℝ Point = 2 by simp [Point,Module.finrank_prod],
      integral_indicator (show MeasurableSet cell from measurableSet_Icc),smul_eq_mul]
  rw [← hx,Measure.volume_eq_prod,← Measure.prod_restrict]
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  exact (integral_prod F hi).symm

section Scaling

variable (ha : 0 < α) (h1 : α < 1) (hp : 64 ≤ P) (hd : 0 < δ)
  (he : δ = 2*π/P) (hw : Supported w)

include hp he in
theorem small : δ ≤ 1 := by
  rw [he,div_le_iff₀ (by linarith : 0 < P)]
  linarith [Real.pi_lt_four]

include hd he hp hw in
theorem shifted_lift (hx : |x.2| ≤ 3/2) {r v : ℝ} (hv : |v| ≤ P/2) :
    lift δ w (δ • (x-(r,v))) = w (x-(r,v)) := by
  have hP : 0 < P := by linarith
  have hh : δ*(P/2) = π := by rw [he]; field_simp
  have hc : |(δ • (x-(r,v))).2-2*π*(0:ℤ)| < 2*π-6/5*δ := by
    simp only [Int.cast_zero,mul_zero,sub_zero]
    change |δ*(x.2-v)| < _
    rw [abs_mul,abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hx hv)) hd.le).trans_lt ?_
    rw [mul_add,hh]
    linarith [small hp he,Real.pi_gt_three]
  rw [FirstPeriodize.lift_chart hd (small hp he) hw.vanish hc,FirstPeriodize.chart,
    show FirstPeriodize.offset 0 = 0 by ext <;> simp [FirstPeriodize.offset],
    sub_zero,inv_smul_smul₀ hd.ne']

include ha h1 hd he hp hw in
theorem product (hx : |x.2| ≤ 3/2) {r v : ℝ} (hr : |r| ≤ P/2) (hv : |v| ≤ P/2) :
    FirstKernel.E ρ α P r v * w (x.1-r,x.2-v) =
    δ^α * (kernel α (δ • (r,v)) * lift δ w (δ • x - δ • (r,v))) := by
  rw [← smul_sub,shifted_lift hp hd he hw hx hv]
  by_cases hn : 6/5 ≤ |x.2-v|
  · have hz : w (x.1-r,x.2-v) = 0 := hw.vanish _ hn
    change _ * w (x.1-r,x.2-v) = _ * (_ * w (x.1-r,x.2-v))
    rw [hz,mul_zero,mul_zero,mul_zero]
  have hP : 0 < P := by linarith
  have hh : δ*(P/2) = π := by rw [he]; field_simp
  have hy : |v| ≤ P/16 := by
    have hi := abs_sub x.2 (x.2-v)
    rw [sub_sub_cancel] at hi
    linarith
  have hy' : |(δ • (r,v)).2| ≤ π/8 := by
    change |δ*v| ≤ _
    rw [abs_mul,abs_of_pos hd]
    linarith [mul_le_mul_of_nonneg_left hy hd.le]
  have hz : δ • (r,v) ∈ box := by
    apply box_mem
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    have h : ‖(r,v)‖ ≤ P/2 := by simpa [Prod.norm_def] using And.intro hr hv
    linarith [mul_le_mul_of_nonneg_left h hd.le,pi_pos]
  rw [kernel_base _ ha h1 hz hy',← mul_assoc,FirstKernel.E,← he]
  rfl

include ha h1 hd he hp hw in
/-- Correct Jacobian for the regular potential under z ↦ δ z.
The only relevant vertical displacement is less than P/16. -/
theorem potential_eq (hx : |x.2| ≤ 3/2) :
    potential α P w x = δ^(α-2) * conv α (lift δ w) (δ • x) := by
  let g : Field := fun z => kernel α z * lift δ w (δ • x-z)
  have hc : ContinuousOn g cell := by
    refine ((kernel_continuous ha h1).mono ?_).mul
      (((hw.cont_lift hd (small hp he)).comp (continuous_const.sub continuous_id)).continuousOn)
    intro z hz
    rw [TorusKernel.cell_eq,mem_closedBall_zero_iff] at hz
    apply box_mem
    linarith [pi_pos]
  have hP : 0 < P := by linarith
  have hi := dilation hP he (hc.integrableOn_compact isCompact_Icc)
  have hr : δ^(α-2) = δ^α * (δ^2)⁻¹ := by
    rw [Real.rpow_sub hd,div_eq_mul_inv,Real.rpow_two]
  change _ = δ^(α-2) * ∫ z in cell, g z
  rw [hr,mul_assoc,← hi,← integral_const_mul]
  unfold potential
  apply setIntegral_congr_fun measurableSet_Icc
  intro r hr'
  dsimp only
  rw [← integral_const_mul]
  have hy : ∀ v ∉ Icc (-(P/2)) (P/2), FirstKernel.E ρ α P r v * w (x.1-r,x.2-v) = 0 := by
    intro v hv
    have hlt : P/2 < |v| := lt_of_not_ge (fun h => hv (abs_le.mp h))
    have h : 6/5 ≤ |x.2-v| := by
      have hb := abs_sub x.2 (x.2-v)
      rw [sub_sub_cancel] at hb
      linarith
    rw [hw.vanish (x.1-r,x.2-v) h,mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hy]
  exact setIntegral_congr_fun measurableSet_Icc fun v hv =>
    product ha h1 hp hd he hw hx (abs_le.mpr hr') (abs_le.mpr hv)

variable (hper : ∀ X Y, w (X+2*π/δ,Y) = w (X,Y))

include ha h1 hd he hp hw hper in
theorem central (hx : |x.2| < 3/2) (hn : ‖δ • x‖ < π/2) :
    HasFDerivAt (potential α P w) (recover (Kper α δ w x - Kd ρ α (d δ) w x)) x := by
  have hg := conv_derivative ha h1 (hw.cont_lift hd (small hp he))
    (FirstPeriodize.periodic hd (small hp he) hw.vanish hper) hn
  have hdil : HasFDerivAt (fun z : Point => δ • z) (δ • ContinuousLinearMap.id ℝ Point) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul δ
  have ht := (hg.comp x hdil).const_mul (δ^(α-2))
  have ho : potential α P w =ᶠ[𝓝 x] fun y => δ^(α-2) * conv α (lift δ w) (δ • y) :=
    ((continuous_snd.abs.continuousAt.eventually (gt_mem_nhds hx))).mono
      fun _ hy => potential_eq ha h1 hp hd he hw (le_of_lt hy)
  rw [FirstVelocityError.local_eq ha h1 hw hd (small hp he) hx.le hn.le,
    add_sub_cancel_left,map_smul]
  refine (ht.congr_of_eventuallyEq ho).congr_fderiv ?_
  have he' : δ^(α-1) = δ^(α-2) * δ := by
    rw [← Real.rpow_add_one hd.ne',show α-2+1 = α-1 by ring]
  apply ContinuousLinearMap.ext
  intro z
  let R := recover (correction α (lift δ w) (δ • x))
  change δ^(α-2) * R (δ • z) = δ^(α-1) * R z
  rw [map_smul,smul_eq_mul,he',mul_assoc]

theorem shift_eq (α P r : ℝ) (w : Field) (x : Point) :
    potential α P w (x+(r,0)) = potential α P (shift r w) x := by
  simp [potential,shift,add_sub_right_comm x.1 r]

theorem translate_derivative {F G : Field} {p q y : Point} {D : Point →L[ℝ] ℝ}
    (hd : HasFDerivAt G D y) (hs : ∀ u, F (u+q) = G u) (hh : y+q = p) :
    HasFDerivAt F D p := by
  rw [eq_sub_of_add_eq hh] at hd
  have h := hd.comp (f := fun u => u-q) p (hasFDerivAt_sub_const q)
  rw [ContinuousLinearMap.comp_id] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  simpa only [sub_add_cancel,Function.comp_apply] using hs (u-q)


include ha h1 hp hd he hw hper in
theorem derivative (hx : |x.2| < 3/2) :
    HasFDerivAt (potential α P w) (recover (Kper α δ w x - Kd ρ α (d δ) w x)) x := by
  let y : Point := (0,x.2)
  have hy : ‖δ • y‖ < π/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (small hp he))
    simpa [y,Prod.norm_def] using (hx.trans (by linarith [pi_gt_three] : (3:ℝ)/2 < π/2))
  have hh : y+(x.1,0) = x := by simp [y]
  have hp' (X Y : ℝ) : shift x.1 w (X+2*π/δ,Y) = shift x.1 w (X,Y) := by
    simp only [shift,Prod.mk_add_mk,add_zero,add_right_comm X (2*π/δ),hper]
  have hg := central ha h1 hp hd he (hw.shifted x.1) hp' (x := y) hx hy
  have ht := FirstVelocityError.kper_shift ha h1 hd (small hp he) hw hper x.1 y
  have ht' := FirstVelocityError.kd_shift α (d δ) x.1 y w
  rw [hh] at ht ht'
  rw [ht,ht']
  exact translate_derivative hg (shift_eq α P x.1 w) hh

theorem turn_recover (v : Point) : turn (recover v) = v := by
  change (-HeatGradient.dot (v.2,-v.1) (0,1),HeatGradient.dot (v.2,-v.1) (1,0)) = _
  simp [HeatGradient.dot_apply]

include ha h1 hp hd he hw hper in
theorem velocity (hx : |x.2| < 3/2) :
    Kper α δ w x = Kd ρ α (d δ) w x + rotatedGradient (potential α P w) x := by
  rw [rotatedGradient,(derivative ha h1 hp hd he hw hper hx).fderiv,turn_recover]
  abel

include ha h1 hp hd he hw hper in
theorem stream {R Ψ : Field} (hx : |x.2| < 3/2)
    (heq : R =ᶠ[𝓝 x] potential α P w) (hΨ : DifferentiableAt ℝ Ψ x) :
    DifferentiableAt ℝ (R+Ψ) x ∧
    Kper α δ w x + rotatedGradient Ψ x =
      Kd ρ α (d δ) w x + rotatedGradient (R+Ψ) x := by
  have hr := (derivative ha h1 hp hd he hw hper hx).congr_of_eventuallyEq heq
  refine ⟨hr.differentiableAt.add hΨ,?_⟩
  rw [velocity ha h1 hp hd he hw hper hx,add_assoc,rotatedGradient,rotatedGradient,
    rotatedGradient,fderiv_add hr.differentiableAt hΨ,heq.fderiv_eq,map_add]

end Scaling
end Gsqg.FirstCorrection
