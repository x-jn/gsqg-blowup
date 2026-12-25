module

public import Gsqg.HeatRegularity

@[expose] public section

/-!
# Analytic remainder of the periodic velocity kernel

Lemma 6.2(a). The difference of the periodic and planar kernels has three
regular parts. We estimate all three directly in the real variables. The
bounds use full iterated Fréchet derivatives, hence control each mixed
partial of the stated order.
-/

noncomputable section
open MeasureTheory Set Real Filter Metric
open scoped Real Topology ContDiff
namespace Gsqg.HeatAnalytic
open HeatKernel HeatBound HeatVelocity HeatSize HeatGradient HeatRegularity

variable {α p r : ℝ} {v z : Point}

def tail (p r : ℝ) := ∫ t in Ioi (1:ℝ), density p r t

theorem tail_bound (hp : 0 < p) (hr : 0 ≤ r) : ‖tail p r‖ ≤ 1/p := by
  have he : -p-1 < -1 := by linarith
  refine (norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt he zero_lt_one) ?_).trans_eq ?_
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht' : 0 < t := lt_trans zero_lt_one ht
    rw [density,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  rw [integral_Ioi_rpow_of_lt he zero_lt_one, one_rpow, sub_add_cancel, neg_div_neg_eq]

theorem tail_derivative (hp : 0 < p) (hr : 0 ≤ r) : HasDerivAt (tail p) (-tail (p+1) r) r := by
  have hm (p x : ℝ) : Measurable (density p x) := by unfold density; fun_prop
  have hi : IntegrableOn (density p r) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (show -p-1 < -1 by linarith) zero_lt_one).mono'
      (hm p r).aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht' : 0 < t := lt_trans zero_lt_one ht
    rw [density,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hb := (integrableOn_Ioi_rpow_of_lt (show -(p+1)-1 < -1 by linarith)
    zero_lt_one).mul_const (exp 1)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := density p) (F' := fun u t ↦ -density (p+1) u t)
    (Ioi_mem_nhds (show -1 < r by linarith)) (Eventually.of_forall fun u ↦
      (hm p u).aestronglyMeasurable) hi (hm _ _).neg.aestronglyMeasurable
    (bound := fun t : ℝ ↦ t ^ (-(p+1)-1) * exp 1)
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi (1:ℝ)), ∀ u ∈ Ioi (-1:ℝ),
      ‖-density (p+1) u t‖ ≤ t ^ (-(p+1)-1) * exp 1 := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    intro u hu
    have ht' : 0 < t := lt_trans zero_lt_one ht
    rw [norm_neg, density, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [← neg_div,div_le_iff₀ ht']
    linarith [mem_Ioi.mp hu,mem_Ioi.mp ht]
  have hd : ∀ᵐ t ∂volume.restrict (Ioi (1:ℝ)), ∀ u ∈ Ioi (-1:ℝ),
      HasDerivAt (fun x ↦ density p x t) (-density (p+1) u t) u := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht u _
    exact density_derivative p u (lt_trans zero_lt_one ht)
  have he := (h hbound hb hd).2
  rw [integral_neg] at he
  exact he

def tailRadial (p : ℝ) := tail p ∘ quadratic

theorem tailRadial_derivative (hp : 0 < p) (z : Point) :
    HasFDerivAt (tailRadial p) (tailRadial (p+1) z • linearGradient z) z := by
  have h := (tail_derivative hp (show 0 ≤ quadratic z by unfold quadratic; positivity)).comp_hasFDerivAt
    z (quadratic_derivative z)
  change HasFDerivAt (tail p ∘ quadratic)
    (tail (p+1) (quadratic z) • -((1/2:ℝ) • dot z)) z
  rwa [smul_neg, ← neg_smul]

theorem tailRadial_smooth (hp : 0 < p) : ContDiff ℝ ∞ (tailRadial p) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing p with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    exact fun y ↦ (tailRadial_derivative hp y).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun y ↦ (tailRadial_derivative hp y).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (tailRadial p) = _ from funext fun y ↦ (tailRadial_derivative hp y).fderiv]
    exact (ih (p := p+1) (by positivity)).smul linearGradient.contDiff

def envelope (n : ℕ) : ℝ := 16^n * n.factorial

theorem envelope_nonneg (n : ℕ) : 0 ≤ envelope n := by unfold envelope; positivity

theorem envelope_step (n : ℕ) : envelope (n+1) = 16 * (n+1) * envelope n := by
  rw [envelope,envelope,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  ring

theorem envelope_prev (n : ℕ) : n * envelope (n-1) ≤ envelope n := by
  cases n with
  | zero => simp [envelope]
  | succ n =>
    rw [Nat.succ_sub_one, Nat.cast_succ, envelope_step]
    exact mul_le_mul_of_nonneg_right (by linarith) (envelope_nonneg _)

private theorem radius_bound (hz : z ∈ box) : Kernel.radius z ≤ 14 := by
  rw [box,mem_ball_zero_iff] at hz
  linarith [Kernel.radius_le z,Real.pi_le_four]

theorem tailRadial_bound (hp : 1 ≤ p) (hz : z ∈ box) (hne : z ≠ 0) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (tailRadial p) z‖ ≤ envelope n := by
  have hp' : 0 < p := by linarith
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero,tailRadial,Function.comp_apply]
      refine (tail_bound hp' (by unfold quadratic; positivity)).trans ?_
      simpa [envelope] using (div_le_self zero_le_one hp)
    | succ n =>
      have he := funext fun y ↦ (tailRadial_derivative hp' y).fderiv
      rw [← norm_iteratedFDeriv_fderiv, he, envelope_step]
      have hp₁ : 1 ≤ p+1 := by linarith
      have hp₂ : 0 < p+1 := by linarith
      have ih₀ := ih n (by omega) hp₁ hp₂
      have ih₁ := ih (n-1) (by omega) hp₁ hp₂
      refine (linear_smul_bound linearGradient (tailRadial_smooth hp₂).contDiffOn hne n).trans ?_
      have hb := (mul_le_mul_of_nonneg_left ih₁ (Nat.cast_nonneg (α := ℝ) n)).trans (envelope_prev n)
      have hd := (linearGradient_bound z).trans (radius_bound hz)
      refine (add_le_add (mul_le_mul ih₀ hd (norm_nonneg _) (envelope_nonneg n))
        (mul_le_mul hb linearGradient_norm (norm_nonneg linearGradient) (envelope_nonneg n))).trans ?_
      nlinarith [envelope_nonneg n]


def tailPlane (α : ℝ) (v : Point) : Field :=
  fun y ↦ -(8*π)⁻¹ • (tailRadial (1+α/2) y • dot v y)

theorem tailPlane_smooth (hα : 0 < α) (v : Point) : ContDiff ℝ ∞ (tailPlane α v) :=
  (contDiff_const (c := -(8*π)⁻¹)).smul
    ((tailRadial_smooth (show 0 < 1+α/2 by positivity)).smul (dot v).contDiff)

private theorem tailPlane_bound_aux (hα : 0 < α) (hv : UnitDirection v)
    (hz : z ∈ box) (hne : z ≠ 0) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (tailPlane α v) z‖ ≤ (8*π)⁻¹ * 15 * envelope n := by
  have hp : 0 < 1+α/2 := by positivity
  have hp' : 1 ≤ 1+α/2 := by linarith
  have hs : ContDiffAt ℝ ∞ (fun y ↦ tailRadial (1+α/2) y • dot v y) z :=
    ((tailRadial_smooth hp).smul (dot v).contDiff).contDiffAt
  have hl : ‖dot v‖ ≤ 1 := (dot_norm v).trans hv
  have hl' := ((dot v).le_opNorm z).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hl).trans ((Kernel.norm_le_radius _).trans (radius_bound hz)))
  unfold tailPlane
  rw [iteratedFDeriv_const_smul_apply' (hs.of_le (by simp)), norm_smul, norm_neg,
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (8*π)⁻¹), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((linear_smul_bound (dot v)
    (tailRadial_smooth hp).contDiffOn hne n).trans ?_) (by positivity)
  have h := (mul_le_mul_of_nonneg_left (tailRadial_bound hp' hz hne (n-1))
    (Nat.cast_nonneg (α := ℝ) n)).trans (envelope_prev n)
  refine (add_le_add (mul_le_mul (tailRadial_bound hp' hz hne n) hl'
    (norm_nonneg _) (envelope_nonneg n)) (mul_le_mul h hl
      (norm_nonneg (dot v)) (envelope_nonneg n))).trans_eq ?_
  ring

theorem tailPlane_bound (hα : 0 < α) (hv : UnitDirection v) (hz : z ∈ box) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (tailPlane α v) z‖ ≤ (8*π)⁻¹ * 15 * envelope n := by
  by_cases hne : z = 0
  · subst z
    have hc := ((tailPlane_smooth hα v).continuous_iteratedFDeriv
      (show (n : WithTop ℕ∞) ≤ ∞ by simp)).norm
    refine le_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds
      (s := ({0}ᶜ : Set Point)))) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds hz)] with y hy hyb
    exact tailPlane_bound_aux hα hv hyb hy n
  exact tailPlane_bound_aux hα hv hz hne n

public abbrev normal := ((2*π)^2)⁻¹

theorem long_coeff_decay (hα : 0 < α) (hv : UnitDirection v) {k : Mode} (hk : k ≠ 0) :
    ‖longCoeff α v k‖ ≤ Decay.weight k * (normal * exp (-energy k)) := by
  have hE : 1 ≤ energy k := Decay.wavelength_lower hk
  have hneg : -energy k < 0 := by linarith
  have h0 : 0 ≤ normal := by unfold normal; positivity
  have hi : ‖∫ t in Ioi (1:ℝ), t ^ (-α/2) * response k t‖ ≤ exp (-energy k) := by
    refine (norm_integral_le_of_norm_le (integrableOn_exp_mul_Ioi hneg 1) ?_).trans ?_
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      have ht' : 0 < t := lt_trans zero_lt_one ht
      rw [response, ite_eq_right hk, Real.norm_of_nonneg (by positivity), neg_mul]
      exact mul_le_of_le_one_left (exp_pos _).le
        (Real.rpow_le_one_of_one_le_of_nonpos (mem_Ioi.mp ht).le (by linarith))
    · rw [integral_exp_mul_Ioi hneg, mul_one, neg_div_neg_eq]
      exact div_le_self (exp_pos _).le hE
  rw [longCoeff,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul (angle_bound hv k) ?_ (norm_nonneg _) (Decay.weight_pos _).le
  rw [HeatPotential.longCoeff,norm_smul,Real.norm_of_nonneg h0,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left hi h0

private theorem weight_exp {k : Mode} (hk : k ≠ 0) (n : ℕ) :
    Decay.weight k ^ n ≤ 6 ^ n * exp (energy k / 2) * n.factorial := by
  have hE : 1 ≤ energy k := Decay.wavelength_lower hk
  have hw : Decay.weight k ≤ 6 * (energy k / 2) := by
    unfold Decay.weight
    unfold energy at *
    nlinarith [sq_nonneg (|(k.1 : ℝ)|-1), sq_nonneg (|(k.2 : ℝ)|-1),
      sq_abs (k.1 : ℝ), sq_abs (k.2 : ℝ)]
  have he := (div_le_iff₀ (by positivity : (0:ℝ) < n.factorial)).mp
    (Real.pow_div_factorial_le_exp (energy k / 2) (by linarith) n)
  refine (pow_le_pow_left₀ (Decay.weight_pos k).le hw n).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

def longMajor (n : ℕ) (k : Mode) :=
  (6^5 * (5:ℕ).factorial * normal * 6^n * n.factorial) * (1 / Decay.weight k ^ 4)

theorem long_decay (hα : 0 < α) (hv : UnitDirection v) (n : ℕ) (k : Mode) :
    Decay.weight k ^ n * ‖longCoeff α v k‖ ≤ longMajor n k := by
  by_cases hk : k = 0
  · simp only [hk,longCoeff,Constant.angle_apply,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,
      zero_mul,add_zero,Complex.ofReal_zero,norm_zero,mul_zero]
    unfold longMajor normal
    positivity
  have hn : 0 ≤ normal := by unfold normal; positivity
  have hw := Decay.weight_pos k
  have hp := (Real.exp_pos (energy k / 2))
  unfold longMajor
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (Decay.weight k ^ n * (Decay.weight k * (normal * exp (-energy k)))) *
          Decay.weight k ^ 4 := by gcongr; exact long_coeff_decay hα hv hk
    _ = (Decay.weight k ^ n * Decay.weight k ^ 5) * (normal * exp (-energy k)) := by ring
    _ ≤ (6 ^ n * exp (energy k / 2) * n.factorial *
          (6 ^ 5 * exp (energy k / 2) * (5:ℕ).factorial)) * (normal * exp (-energy k)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (weight_exp hk n) (weight_exp hk 5) (by positivity) (by positivity))
        (by positivity)
    _ = _ := by
      have he : exp (energy k / 2) * exp (energy k / 2) * exp (-energy k) = 1 := by
        rw [← Real.exp_add,← Real.exp_add,show energy k / 2 + energy k / 2 + -energy k = 0 by ring,
          Real.exp_zero]
      linear_combination (6^5 * (5:ℕ).factorial * normal * 6^n * n.factorial) * he


def longFactor := 6^5 * (5:ℕ).factorial * normal * (∑' j, 1 / Decay.weight j ^ 4)

theorem long_bound (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v)
    (z : Point) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (long α v) z‖ ≤ longFactor * 6^n * n.factorial := by
  let F := fun (k : Mode) (y : Point) ↦ longCoeff α v k * Synthesis.basis k y
  have hf (k : Mode) : ContDiff ℝ ∞ (F k) :=
    contDiff_const.mul (Synthesis.basis_smooth k)
  have hu (m : ℕ) : Summable (longMajor m) := Decay.summable_plane.mul_left _
  have hb (m : ℕ) (k : Mode) (x : Point) :
      ‖iteratedFDeriv ℝ m (F k) x‖ ≤ longMajor m k := by
    change ‖iteratedFDeriv ℝ m (fun y ↦ longCoeff α v k • Synthesis.basis k y) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply'
      ((Synthesis.basis_smooth k).of_le (by simp)).contDiffAt, norm_smul,mul_comm]
    exact (mul_le_mul_of_nonneg_right (Synthesis.basis_bound k m x) (norm_nonneg _)).trans
      (long_decay hα hv m k)
  have he : Complex.ofRealLI ∘ long α v = fun x ↦ ∑' k, F k x :=
    funext (Synthesis.realSeries_eq (long_symmetric α v))
  rw [← Complex.ofRealLI.norm_iteratedFDeriv_comp_left (long_smooth hα h1 v).1.contDiffAt
    (by simp : (n : WithTop ℕ∞) ≤ ∞), he, iteratedFDeriv_tsum_apply (N := ⊤)
    hf (fun m _ ↦ hu m) (fun m k x _ ↦ hb m k x) (by simp)]
  refine (tsum_of_norm_bounded (hu n).hasSum (fun k ↦ hb n k z)).trans_eq ?_
  unfold longMajor longFactor
  rw [tsum_mul_left]
  ring


/-- With this normalization the planar kernel is exactly cα |z|^(-α). -/
def planePotential (α : ℝ) (z : Point) := coefficient α * Kernel.radius z ^ (-α)
def plane (α : ℝ) := Kernel.velocity (planePotential α)

public abbrev scale (α : ℝ) := (Gamma (1-α/2))⁻¹

theorem planePotential_eq (α : ℝ) (hz : z ≠ 0) :
    planePotential α z =
      (scale α * (4*π)⁻¹ * Gamma (α/2)) * quadratic z ^ (-(α/2)) := by
  have hr := Kernel.radius_pos hz
  rw [planePotential,quadratic,Real.div_rpow (sq_nonneg _) (by norm_num),
    ← Real.rpow_natCast_mul hr.le,Nat.cast_ofNat,show 2 * -(α/2) = -α by ring,
    Real.rpow_neg (show (0:ℝ) ≤ 4 by norm_num),div_inv_eq_mul,coefficient,
    Real.rpow_sub_one (by norm_num : (4:ℝ) ≠ 0)]
  unfold scale
  ring

theorem full_profile (hp : 0 < p) (hr : 0 < r) :
    profile p r + tail p r = r ^ (-p) * Gamma p := by
  obtain ⟨hi,he⟩ := inverted_laplace hp hr
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi zero_le_one))] at he
  exact he

def planeComponent (α : ℝ) (v z : Point) :=
  scale α * (shortPlane α v z + tailPlane α v z)

theorem plane_derivative (hα : 0 < α) (v : Point) (hz : z ≠ 0) :
    fderiv ℝ (planePotential α) z v = planeComponent α v z := by
  have he : planePotential α =ᶠ[𝓝 z] fun y ↦
      (scale α * (4*π)⁻¹ * Gamma (α/2)) * quadratic y ^ (-(α/2)) := by
    filter_upwards [eventually_ne_nhds hz] with y hy
    exact planePotential_eq α hy
  have hd := (((quadratic_derivative z).rpow_const
    (p := -(α/2)) (Or.inl (quadratic_pos hz).ne')).const_mul
      (scale α * (4*π)⁻¹ * Gamma (α/2))).congr_of_eventuallyEq he
  have hp : 0 < α/2 := by positivity
  have hfull := full_profile (show 0 < 1+α/2 by positivity) (quadratic_pos hz)
  rw [show -(1+α/2) = -(α/2)-1 by ring,add_comm 1 (α/2),Gamma_add_one hp.ne'] at hfull
  rw [hd.fderiv,planeComponent,shortPlane_eq,tailPlane,tailRadial]
  simp [dot_apply]
  rw [add_comm 1 (α/2)]
  linear_combination (scale α * (8*π)⁻¹ * (v.1*z.1+v.2*z.2)) * hfull

theorem plane_eq (hα : 0 < α) (hz : z ≠ 0) :
    plane α z = (planeComponent α (0,-1) z, planeComponent α (1,0) z) := by
  have h := plane_derivative hα (0,-1) hz
  have he : ((0,-1) : Point) = -((0,1) : Point) := by ext <;> simp
  rw [he,map_neg] at h
  rw [← he] at h
  exact Prod.ext h (plane_derivative hα (1,0) hz)

def regularComponent (α : ℝ) (v z : Point) :=
  scale α * (remainder α v z + long α v z - tailPlane α v z)

def regular (α : ℝ) (z : Point) : Point :=
  (regularComponent α (0,-1) z, regularComponent α (1,0) z)

private theorem west : UnitDirection (0,-1) := by simp [UnitDirection]
private theorem north : UnitDirection (1,0) := by simp [UnitDirection]

theorem component_eq (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v) (hz : z ∈ box) :
    component α v z = planeComponent α v z + regularComponent α v z := by
  rw [component,planeComponent,regularComponent,short_decomposition hα h1 hv hz]
  unfold scale
  ring

/-- Actual kernel decomposition, with no implicit periodic choice for z. -/
theorem kernel_eq (hα : 0 < α) (h1 : α < 1) (hz : z ∈ box) (hne : z ≠ 0) :
    kernel α z = plane α z + regular α z := by
  rw [plane_eq hα hne]
  exact Prod.ext (component_eq hα h1 west hz) (component_eq hα h1 north hz)

theorem regularComponent_smooth (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v) :
    ContDiffOn ℝ ∞ (regularComponent α v) box :=
  contDiffOn_const.mul (((remainder_smooth hα h1 hv).add
    (long_smooth hα h1 v).1.contDiffOn).sub (tailPlane_smooth hα v).contDiffOn)

theorem regular_smooth (hα : 0 < α) (h1 : α < 1) : ContDiffOn ℝ ∞ (regular α) box :=
  (regularComponent_smooth hα h1 west).prodMk (regularComponent_smooth hα h1 north)

theorem regularComponent_odd (α : ℝ) (v z : Point) :
    regularComponent α v (-z) = -regularComponent α v z := by
  have hr : remainder α v (-z) = -remainder α v z := by
    unfold remainder
    rw [← (Equiv.neg Mode).tsum_eq (fun j ↦ copy α v j (-z)), ← tsum_neg]
    refine tsum_congr fun j ↦ ?_
    have h : -z + lattice (-j) = -(z + lattice j) := by
      ext <;> simp [lattice,add_comm]
    simp only [Equiv.neg_apply,copy,images,neg_eq_zero,h,shortPlane_odd]
    split <;> simp
  have hq : quadratic (-z) = quadratic z := by simp [quadratic, radius_sq]
  rw [regularComponent,regularComponent,hr,long_odd,tailPlane,tailPlane,tailRadial]
  simp only [Function.comp_apply,hq,map_neg,smul_eq_mul]
  ring

theorem regular_odd (α : ℝ) (z : Point) : regular α (-z) = -regular α z :=
  Prod.ext (regularComponent_odd α _ z) (regularComponent_odd α _ z)


private def block (n : ℕ) : ℝ := 144^n * n.factorial
private def smoothCost := |remainderFactor| + |longFactor| + (8*π)⁻¹ * 15
private def singularCost (α : ℝ) :=
  leading (1+α/2) + smoothCost * 14^(1+α)

private theorem smoothCost_pos : 0 < smoothCost := by unfold smoothCost; positivity

private theorem raise_bound {A b x : ℝ} {n : ℕ} (h : x ≤ A * b^n * n.factorial)
    (hb : 0 ≤ b) (hb' : b ≤ 144) : x ≤ |A| * block n := by
  rw [block, ← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hb hb' n)
      (pow_nonneg hb n) (abs_nonneg _)) (by positivity))

private theorem lower_terms (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v)
    (hz : z ∈ box) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (remainder α v + long α v) z‖ +
      ‖iteratedFDeriv ℝ n (tailPlane α v) z‖ ≤ smoothCost * block n := by
  have he : 24*(π/12)⁻¹ ≤ 144 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < π/12)]
    linarith [Real.two_le_pi]
  have hr := raise_bound (remainder_bound hα h1 hv hz n) (by positivity) he
  have hl := raise_bound (long_bound hα h1 hv z n) (by norm_num) (by norm_num)
  have ht := tailPlane_bound hα hv hz n
  rw [envelope,← mul_assoc] at ht
  have ht' := raise_bound ht (by norm_num) (by norm_num)
  rw [abs_of_pos (by positivity : 0 < (8*π)⁻¹ * 15)] at ht'
  have hs := (remainder_smooth hα h1 hv).contDiffAt (isOpen_ball.mem_nhds hz)
  rw [iteratedFDeriv_add_apply (hs.of_le (by simp))
    ((long_smooth hα h1 v).1.contDiffAt.of_le (by simp)), smoothCost, add_mul, add_mul]
  exact add_le_add ((norm_add_le _ _).trans (add_le_add hr hl)) ht'

private theorem regularComponent_bound (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v)
    (hz : z ∈ box) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (regularComponent α v) z‖ ≤ |scale α| * smoothCost * block n := by
  have hr := (remainder_smooth hα h1 hv).contDiffAt (isOpen_ball.mem_nhds hz)
  have hs : ContDiffAt ℝ ∞ (remainder α v + long α v) z := hr.add (long_smooth hα h1 v).1.contDiffAt
  have ht := (tailPlane_smooth hα v).contDiffAt (x := z)
  have he : regularComponent α v = scale α • (remainder α v + long α v - tailPlane α v) := rfl
  have hs' : ContDiffAt ℝ ∞ (remainder α v + long α v - tailPlane α v) z := hs.sub ht
  rw [he,iteratedFDeriv_const_smul_apply (hs'.of_le (by simp)),
    norm_smul,Real.norm_eq_abs,iteratedFDeriv_sub_apply (hs.of_le (by simp))
    (ht.of_le (by simp)),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (lower_terms hα h1 hv hz n))
    (abs_nonneg _)

private theorem regular_bound (hα : 0 < α) (h1 : α < 1) (hz : z ∈ box) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (regular α) z‖ ≤ |scale α| * smoothCost * block n := by
  have hs (v : Point) (hv : UnitDirection v) :=
    (regularComponent_smooth hα h1 hv).contDiffAt (isOpen_ball.mem_nhds hz)
  unfold regular
  rw [iteratedFDeriv_prodMk (hs _ west) (hs _ north) (by simp),ContinuousMultilinearMap.opNorm_prod]
  exact max_le (regularComponent_bound hα h1 west hz n) (regularComponent_bound hα h1 north hz n)

private def singularBlock (α : ℝ) (n : ℕ) (z : Point) :=
  (144*14:ℝ)^n * n.factorial * Kernel.radius z ^ (-1-α-n)

private theorem absorb_block (hα : 0 < α) (hz : z ∈ box) (hne : z ≠ 0) (n : ℕ) :
    block n ≤ 14^(1+α) * singularBlock α n z := by
  have hr := Kernel.radius_pos hne
  have hb := Real.rpow_le_rpow_of_nonpos hr (radius_bound hz)
    (by have h := Nat.cast_nonneg (α := ℝ) n; linarith : -1-α-(n:ℝ) ≤ 0)
  unfold singularBlock
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (by positivity)) (by positivity))
  rw [show -1-α-(n:ℝ) = -(1+α)-(n:ℝ) by ring, Real.rpow_sub (by norm_num : (0:ℝ) < 14),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 14),Real.rpow_natCast,mul_pow,block]
  field_simp
  exact le_rfl

private theorem central_bound (hα : 0 < α) (hv : UnitDirection v)
    (hne : z ≠ 0) (n : ℕ) (h1 : α < 1) :
    ‖iteratedFDeriv ℝ n (shortPlane α v) z‖ ≤ leading (1+α/2) * singularBlock α n z := by
  have h := shortPlane_all hα hv le_rfl (by linarith) hne n
  have hp := leading_pos (show 0 < 1+α/2 by positivity)
  have hr := Kernel.radius_pos hne
  rw [show 1-2*(1+α/2)-(n:ℝ) = -1-α-n by ring] at h
  unfold singularBlock
  rw [← mul_assoc,← mul_assoc]
  refine h.trans ?_
  gcongr
  norm_num

private theorem component_bound (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v)
    (hz : z ∈ box) (hne : z ≠ 0) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (component α v) z‖ ≤ |scale α| * singularCost α * singularBlock α n z := by
  have he : component α v =ᶠ[𝓝 z] scale α • (shortPlane α v + (remainder α v + long α v)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    simp only [component,short_decomposition hα h1 hv hy,Pi.smul_apply,Pi.add_apply,
      smul_eq_mul,scale,add_assoc]
  have hc := (shortPlane_smooth hα v).contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds (show z ∈ ({0}ᶜ : Set Point) from hne))
  have hr := (remainder_smooth hα h1 hv).contDiffAt (isOpen_ball.mem_nhds hz)
  have hs : ContDiffAt ℝ ∞ (remainder α v + long α v) z := hr.add (long_smooth hα h1 v).1.contDiffAt
  have hs' : ContDiffAt ℝ ∞ (shortPlane α v + (remainder α v + long α v)) z := hc.add hs
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_const_smul_apply
    (hs'.of_le (by simp)), norm_smul,Real.norm_eq_abs,
    iteratedFDeriv_add_apply (hc.of_le (by simp)) (hs.of_le (by simp)),mul_assoc,singularCost,add_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (central_bound hα hv hne n h1) ?_)) (abs_nonneg _)
  rw [mul_assoc]
  exact ((le_add_of_nonneg_right (norm_nonneg _)).trans (lower_terms hα h1 hv hz n)).trans
    (mul_le_mul_of_nonneg_left (absorb_block hα hz hne n) smoothCost_pos.le)

private theorem kernel_bound (hα : 0 < α) (h1 : α < 1)
    (hz : z ∈ box) (hne : z ≠ 0) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (kernel α) z‖ ≤ |scale α| * singularCost α * singularBlock α n z := by
  unfold kernel
  rw [iteratedFDeriv_prodMk (component_smooth hα h1 west hz hne)
    (component_smooth hα h1 north hz hne) (by simp),ContinuousMultilinearMap.opNorm_prod]
  exact max_le (component_bound hα h1 west hz hne n) (component_bound hα h1 north hz hne n)


private theorem merge_cost {a b C c : ℝ} (ha : a ≤ C) (hb : b ≤ C)
    (hb₀ : 0 ≤ b) (hc : 0 ≤ c) (n : ℕ) :
    a * (b^n * n.factorial * c) ≤ C^(n+1) * n.factorial * c := by
  rw [pow_succ,mul_comm (C^n),← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul ha (pow_le_pow_left₀ hb₀ hb n) (by positivity) (hb₀.trans hb))
    (by positivity)) hc

/-- Full derivative estimates in Lemma 6.2(a). The first estimate includes
the origin. In the second estimate the singularity is explicitly excluded. -/
theorem kernel_bounds (hα : 0 < α) (h1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Point, ‖z‖ ≤ 3*π/2 → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (regular α) z‖ ≤ C^(n+1) * n.factorial ∧
      (z ≠ 0 → ‖iteratedFDeriv ℝ n (plane α) z‖ + ‖iteratedFDeriv ℝ n (kernel α) z‖ ≤
        C^(n+1) * n.factorial * Kernel.radius z ^ (-1-α-n)) := by
  let A := |scale α| * smoothCost
  let B := |scale α| * singularCost α
  let C := max (max A (B + A * 14^(1+α) + B)) (144*14)
  have hA : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hB : B + A * 14^(1+α) + B ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC : 144*14 ≤ C := le_max_right _ _
  refine ⟨C,by linarith,fun z hz n ↦ ?_⟩
  have hbox := box_mem hz
  have hr := regular_bound hα h1 hbox n
  constructor
  · refine hr.trans ?_
    simpa only [mul_one,block] using merge_cost hA (show 144 ≤ C by linarith)
      (by norm_num) zero_le_one n
  intro hne
  have he : plane α =ᶠ[𝓝 z] kernel α - regular α := by
    filter_upwards [isOpen_ball.mem_nhds hbox,eventually_ne_nhds hne] with y hy hne'
    rw [Pi.sub_apply,kernel_eq hα h1 hy hne',add_sub_cancel_right]
  have hk : ContDiffAt ℝ ∞ (kernel α) z :=
    (component_smooth hα h1 west hbox hne).prodMk (component_smooth hα h1 north hbox hne)
  have hs := (regular_smooth hα h1).contDiffAt (isOpen_ball.mem_nhds hbox)
  have hkb := kernel_bound hα h1 hbox hne n
  have h₀ : 0 ≤ A := mul_nonneg (abs_nonneg _) smoothCost_pos.le
  have hr' := hr.trans (mul_le_mul_of_nonneg_left (absorb_block hα hbox hne n) h₀)
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_sub_apply
    (hk.of_le (by simp)) (hs.of_le (by simp))]
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add hkb hr')) hkb).trans ?_
  have hrad := Kernel.radius_pos hne
  refine le_trans ?_ (merge_cost hB hC (by norm_num)
    (by positivity : 0 ≤ Kernel.radius z ^ (-1-α-n)) n)
  unfold singularBlock A B
  exact le_of_eq (by ring)

end Gsqg.HeatAnalytic
