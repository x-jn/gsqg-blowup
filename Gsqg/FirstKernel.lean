module

public import Gsqg.ExteriorRotation
public import Gsqg.LevelVelocity
public import Gsqg.FirstPrimitive
public import Gsqg.GevreyBump

@[expose] public section

/-!
# Scalar periodic correction on the first strip

On the central horizontal period the planar potential is cut off at
scale P/8.  Its vertical cutoff is identically one on the band.  We
remove the pole before taking traces, including the trace through 0.
-/

noncomputable section
open MeasureTheory Set Real Filter Metric
open scoped Real Topology ContDiff

namespace Gsqg.FirstKernel
open HeatAnalytic HeatGradient HeatRegularity HeatPotentialBound HeatBound HeatKernel HeatCutoff

variable {α P K : ℝ} {ρ : ℝ → ℝ} {z : Point}

set_option maxHeartbeats 800000

/-- The smooth extension across the central pole. -/
def core (α : ℝ) (z : Point) : ℝ :=
  regularPart α z - (Gamma (1-α/2))⁻¹ * ((4*π)⁻¹ * tailRadial (α/2) z)

theorem core_smooth (ha : 0 < α) (h1 : α < 1) : ContDiffOn ℝ ∞ (core α) box :=
  (regularPart_smooth ha h1).sub (contDiffOn_const.mul
    (contDiffOn_const.mul (tailRadial_smooth (half_pos ha)).contDiffOn))

theorem split (ha : 0 < α) (h1 : α < 1) (hz : z ∈ box) (hn : z ≠ 0) :
    HeatPotential.potential α z = planePotential α z + core α z := by
  rw [HeatPotentialBound.split ha h1 hz hn,planePotential_eq α hn,core]
  change ((Gamma (1-α/2))⁻¹ * (4*π)⁻¹) * profile (α/2) (quadratic z) + regularPart α z =
    ((Gamma (1-α/2))⁻¹ * (4*π)⁻¹ * Gamma (α/2)) * quadratic z ^ (-(α/2)) +
      (regularPart α z - (Gamma (1-α/2))⁻¹ * ((4*π)⁻¹ * tail (α/2) (quadratic z)))
  linear_combination ((Gamma (1-α/2))⁻¹ * (4*π)⁻¹) *
    full_profile (half_pos ha) (quadratic_pos hn)

private theorem core_component (ha : 0 < α) (h1 : α < 1) (hz : z ∈ box) (v : Point) :
    fderiv ℝ (core α) z v = regularComponent α v z := by
  have ho := ((others_smooth ha h1).contDiffAt
    (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hl := (HeatPotential.long_smooth ha h1).1.differentiable (by simp) z
  have ht := tailRadial_derivative (half_pos ha) z
  have hd := ((((ho.hasFDerivAt.const_mul ((4*π)⁻¹)).sub_const
    (((2*π)^2)⁻¹ / (1-α/2))).add hl.hasFDerivAt).const_mul ((Gamma (1-α/2))⁻¹)).sub
      ((ht.const_mul ((4*π)⁻¹)).const_mul ((Gamma (1-α/2))⁻¹))
  have hlong : fderiv ℝ (HeatPotential.long α) z v = HeatVelocity.long α v z :=
    congrFun (ExteriorRotation.tail_component ha h1 v) z
  have he : fderiv ℝ (core α) z = _ := hd.fderiv
  rw [he, regularComponent,tailPlane]
  change (Gamma (1-α/2))⁻¹ * ((4*π)⁻¹ * fderiv ℝ (others α) z v +
    fderiv ℝ (HeatPotential.long α) z v) - (Gamma (1-α/2))⁻¹ * ((4*π)⁻¹ *
      (tailRadial (α/2+1) z * (-(1/2 * dot z v)))) =
      (Gamma (1-α/2))⁻¹ * (remainder α v z + HeatVelocity.long α v z -
        -(8*π)⁻¹ * (tailRadial (1+α/2) z * dot v z))
  rw [ExteriorRotation.images_component ha h1 hz,hlong,dot_apply,dot_apply,add_comm (α/2)]
  ring

theorem core_velocity (ha : 0 < α) (h1 : α < 1) (hz : z ∈ box) :
    Kernel.velocity (core α) z = regular α z := by
  have h := core_component ha h1 hz (0,-1)
  have he : ((0,-1) : Point) = -((0,1) : Point) := by ext <;> simp
  rw [he,map_neg] at h
  rw [← he] at h
  exact Prod.ext h (core_component ha h1 hz (1,0))

private def flip : Mode ≃ Mode := (Equiv.refl ℤ).prodCongr (Equiv.neg ℤ)

private theorem heat_flip (t x y : ℝ) : torusHeat t (x,-y) = torusHeat t (x,y) := by
  unfold torusHeat
  rw [← flip.tsum_eq (fun j ↦ heat t ((x,-y) + lattice j))]
  refine tsum_congr fun j ↦ ?_
  have h : (x,-y) + lattice (flip j) = (x+(lattice j).1,-(y+(lattice j).2)) := by
    ext <;> simp [flip,lattice,add_comm]
  rw [h]
  simp only [heat, Kernel.radius, Prod.fst_add, Prod.snd_add, neg_sq]

private theorem long_flip (α x y : ℝ) :
    HeatPotential.long α (x,-y) = HeatPotential.long α (x,y) := by
  unfold HeatPotential.long Synthesis.realSeries Synthesis.series
  apply congrArg Complex.re
  refine Eq.trans (flip.tsum_eq (fun k ↦ HeatPotential.longCoeff α k *
    Synthesis.basis k (x,-y))).symm ?_
  refine tsum_congr fun k ↦ ?_
  have he : energy (flip k) = energy k := by simp [flip,energy]
  have hb : Synthesis.basis (flip k) (x,-y) = Synthesis.basis k (x,y) := by
    simp [flip,Synthesis.basis,Synthesis.character,Constant.angle_apply]
  have hz : flip k = 0 ↔ k = 0 := by simp [flip,Prod.ext_iff]
  rw [hb]
  simp [HeatPotential.longCoeff,response,he,hz]

theorem potential_flip (α x y : ℝ) :
    HeatPotential.potential α (x,-y) = HeatPotential.potential α (x,y) := by
  simp only [HeatPotential.potential, HeatPotential.short, HeatPotential.integrand,
    centered, heat_flip, long_flip]


/-- Horizontal cutoff in heat-kernel coordinates, where one period is 2π. -/
def base (ρ : ℝ → ℝ) (α : ℝ) (z : Point) :=
  core α z + (1-ρ (z.1/(π/4))) * planePotential α z

theorem base_smooth (ha : 0 < α) (h1 : α < 1) (hc : Cutoff ρ K) :
    ContDiffOn ℝ ∞ (base ρ α) box := by
  intro z hz
  have hs := (core_smooth ha h1).contDiffAt (isOpen_ball.mem_nhds hz)
  apply ContDiffAt.contDiffWithinAt
  by_cases hn : z = 0
  · subst z
    refine hs.congr_of_eventuallyEq ?_
    have h : Continuous (fun z : Point => |z.1/(π/4)|) := by fun_prop
    filter_upwards [(h.continuousAt (x := (0:Point))).eventually
      (gt_mem_nhds (show |(0:Point).1/(π/4)| < 1/2 by simp))] with z hz
    simp [base,hc.plateau _ (le_of_lt hz)]
  · exact hs.add ((contDiffAt_const.sub (hc.smooth.contDiffAt.comp z
      (contDiffAt_fst.div_const _))).mul (plane_smooth α hn))

private theorem slice (f : Field) {U : Set Point} (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (x c y : ℝ) (hz : (x,c*y) ∈ U) (n : ℕ) :
    iteratedDeriv n (fun t => f (x,c*t)) y =
      c^n * iteratedFDeriv ℝ n f (x,c*y) (fun _ => (0,1)) := by
  let A : ℝ →L[ℝ] Point := (0 : ℝ →L[ℝ] ℝ).prod (c • ContinuousLinearMap.id ℝ ℝ)
  let b : Point := (x,0)
  let S := (fun w : Point => w + b) ⁻¹' U
  have ha (t : ℝ) : A t + b = (x,c*t) := by ext <;> simp [A,b]
  have hb : A y ∈ S := by simpa only [S,mem_preimage,ha]
  have hS : IsOpen S := ho.preimage (continuous_id.add continuous_const)
  have hg : ContDiffOn ℝ ∞ (fun z => f (z+b)) S :=
    hf.comp (contDiffOn_id.add contDiffOn_const) (fun _ h => h)
  have h := hS.preimage A.continuous
  have he := A.iteratedFDerivWithin_comp_right hg hS.uniqueDiffOn h.uniqueDiffOn hb
    (by simp : (n : WithTop ℕ∞) ≤ ∞)
  have hy : y ∈ A ⁻¹' S := hb
  rw [iteratedFDerivWithin_of_isOpen n h hy,iteratedFDerivWithin_of_isOpen n hS hb,
    iteratedFDeriv_comp_add_right,ha] at he
  have he' : (fun t => f (x,c*t)) = (fun z => f (z+b)) ∘ A := by
    ext t
    simp only [Function.comp_apply,ha]
  rw [iteratedDeriv_eq_iteratedFDeriv, he', he, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simpa [A] using (iteratedFDeriv ℝ n f (x,c*y)).map_smul_univ
    (fun _ => c) (fun _ => (0,1))

private theorem slice_bound (f : Field) {U : Set Point} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x y : ℝ} (hz : (x,y) ∈ U) (n : ℕ) :
    |iteratedDeriv n (fun t => f (x,t)) y| ≤ ‖iteratedFDeriv ℝ n f (x,y)‖ := by
  have he := slice f ho hf x 1 y (by simpa) n
  simp only [one_mul,one_pow] at he
  rw [he]
  simpa [Prod.norm_def] using
    (iteratedFDeriv ℝ n f (x,y)).le_opNorm (fun _ => (0,1))

private theorem plane_smooth_at (α : ℝ) (hne : z ≠ 0) : ContDiffAt ℝ ∞ (plane α) z := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (planePotential α)) z :=
    (plane_smooth α hne).fderiv_right (by simp)
  exact (hd.clm_apply (contDiffAt_const (c := ((0,1):Point)))).neg.prodMk
    (hd.clm_apply (contDiffAt_const (c := ((1,0):Point))))

theorem core_bound (ha : 0 < α) (h1 : α < 1) (hz : z ∈ box) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) (core α) z‖ ≤ 2 * ‖iteratedFDeriv ℝ n (regular α) z‖ := by
  have he : recover ∘ Kernel.velocity (core α) =ᶠ[𝓝 z] recover ∘ regular α := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp only [Function.comp_apply, core_velocity ha h1 hw]
  rw [← norm_iteratedFDeriv_fderiv,recover_eq,(he.iteratedFDeriv ℝ n).eq_of_nhds,
    recover.iteratedFDeriv_comp_left ((regular_smooth ha h1).contDiffAt
      (isOpen_ball.mem_nhds hz)) (by simp)]
  exact (recover.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_right recover_norm (norm_nonneg _))

theorem plane_bound (α : ℝ) (hn : z ≠ 0) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) (planePotential α) z‖ ≤ 2 * ‖iteratedFDeriv ℝ n (plane α) z‖ := by
  rw [← norm_iteratedFDeriv_fderiv,recover_eq,
    show Kernel.velocity (planePotential α) = plane α from rfl,
    recover.iteratedFDeriv_comp_left (plane_smooth_at α hn) (by simp)]
  exact (recover.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_right recover_norm (norm_nonneg _))

private theorem away (hc : Cutoff ρ K) {x : ℝ} (hx : ρ (x/(π/4)) ≠ 1) (y : ℝ) :
    1/4 ≤ Kernel.radius (x,y) := by
  have hb : 1/2 < |x/(π/4)| := lt_of_not_ge (fun h => hx (hc.plateau _ h))
  rw [abs_div,abs_of_pos (show 0 < π/4 by positivity),lt_div_iff₀ (by positivity)] at hb
  refine le_trans ?_ (Kernel.norm_le_radius _)
  simp only [Prod.norm_def,Real.norm_eq_abs]
  exact le_max_of_le_left (by linarith [Real.pi_gt_three])

theorem radius_bound (ha : 0 < α) (h1 : α < 1) (hr : 1/4 ≤ Kernel.radius z) (n : ℕ) :
    Kernel.radius z ^ (-1-α-n) ≤ 4 * (4:ℝ)^(n+1) := by
  refine (Real.rpow_le_rpow_of_nonpos (by norm_num) hr (by linarith : -1-α-(n:ℝ) ≤ 0)).trans ?_
  rw [show (-1-α-(n:ℝ)) = -(1+α+n) by ring,Real.rpow_neg_eq_inv_rpow,inv_div,div_one]
  calc
    _ ≤ (4:ℝ) ^ ((n+2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      push_cast; linarith)
    _ = _ := by rw [Real.rpow_natCast,pow_succ _ (n+1),mul_comm]

/-- Only the horizontal factor is differentiated by the horizontal variable.
The complementary part of the plane kernel vanishes throughout the plateau. -/
theorem base_bounds (ha : 0 < α) (h1 : α < 1) (hc : Cutoff ρ K) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ x y : ℝ, ‖(x,y)‖ ≤ 3*π/2 → ∀ q : ℕ,
      |iteratedDeriv q (fun t => base ρ α (x,t)) y| ≤ A * C^q * q.factorial := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Point) (3*π/2)).exists_bound_of_continuousOn
    ((base_smooth ha h1 hc).continuousOn.mono
      (show closedBall (0:Point) (3*π/2) ⊆ box from
        fun _ hz => box_mem (mem_closedBall_zero_iff.mp hz)))
  obtain ⟨D,hD,hb⟩ := kernel_bounds ha h1
  have hK := hc.positive
  let A := max M (2 + (1+K)*8)
  refine ⟨A,4*D,lt_max_of_lt_right (by positivity),by positivity,?_⟩
  intro x y hz q
  have hbox := box_mem hz
  cases q with
  | zero =>
    have hm := hM _ (mem_closedBall_zero_iff.mpr hz)
    simpa [A] using (hm.trans (le_max_left M (2+(1+K)*8)))
  | succ n =>
    let L := (4*D)^(n+1) * ((n+1).factorial : ℝ)
    have hL : 0 ≤ L := by unfold L; positivity
    have hfac : (n.factorial : ℝ) ≤ ((n+1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    have hsmall : D^(n+1) * n.factorial ≤ L :=
      mul_le_mul (pow_le_pow_left₀ hD.le (by linarith) _) hfac (by positivity) (by positivity)
    have hcore : |iteratedDeriv (n+1) (fun t => core α (x,t)) y| ≤ 2*L :=
      (slice_bound _ isOpen_ball (core_smooth ha h1) hbox _).trans
        ((core_bound ha h1 hbox n).trans
          (mul_le_mul_of_nonneg_left ((hb _ hz n).1.trans hsmall) (by norm_num)))
    rw [mul_assoc]
    refine le_trans (b := 2*L + (1+K)*(8*L)) ?_ ?_
    · by_cases hx : ρ (x/(π/4)) = 1
      · simp only [base,hx,sub_self,zero_mul,add_zero]
        exact hcore.trans (le_add_of_nonneg_right (by positivity))
      have hr := away hc hx y
      have hn : (x,y) ≠ (0:Point) := by
        intro he
        rw [he] at hr
        norm_num [Kernel.radius] at hr
      have hp : ContDiffOn ℝ ∞ (planePotential α) ({0}ᶜ : Set Point) :=
        fun z hz => (plane_smooth α hz).contDiffWithinAt
      have hb' : ‖iteratedFDeriv ℝ n (plane α) (x,y)‖ ≤ 4*L := by
        refine ((le_add_of_nonneg_right (norm_nonneg _)).trans ((hb _ hz n).2 hn)).trans ?_
        refine (mul_le_mul_of_nonneg_left (radius_bound ha h1 hr n) (by positivity :
          0 ≤ D^(n+1) * n.factorial)).trans ?_
        unfold L
        rw [mul_pow]
        calc
          _ = 4 * (4^(n+1) * D^(n+1) * (n.factorial : ℝ)) := by ring
          _ ≤ _ := by gcongr
      have hplane : |iteratedDeriv (n+1) (fun t => planePotential α (x,t)) y| ≤ 8*L := by
        refine (slice_bound _ isClosed_singleton.isOpen_compl hp hn _).trans
          ((plane_bound α hn n).trans ?_)
        linarith
      have hρ : |1-ρ (x/(π/4))| ≤ 1+K := by
        refine (abs_sub _ _).trans (add_le_add (by simp) ?_)
        simpa using hc.gevrey 0 (x/(π/4))
      have hs : ContDiffAt ℝ (↑(n+1:ℕ)) (fun t => core α (x,t)) y :=
        (((core_smooth ha h1).contDiffAt (isOpen_ball.mem_nhds hbox)).comp y
          (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
      have ht : ContDiffAt ℝ (↑(n+1:ℕ))
          (fun t => (1-ρ (x/(π/4))) * planePotential α (x,t)) y :=
        contDiffAt_const.mul (((plane_smooth α hn).comp y
          (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp))
      change |iteratedDeriv (n+1) ((fun t => core α (x,t)) +
        fun t => (1-ρ (x/(π/4))) * planePotential α (x,t)) y| ≤ _
      rw [iteratedDeriv_add hs ht,iteratedDeriv_const_mul_field]
      refine (abs_add_le _ _).trans (add_le_add hcore ?_)
      rw [abs_mul]
      exact mul_le_mul hρ hplane (abs_nonneg _) (by positivity)
    · calc
        _ = (2 + (1+K)*8) * L := by ring
        _ ≤ A * L := mul_le_mul_of_nonneg_right (le_max_right _ _) hL

theorem base_eq (ha : 0 < α) (h1 : α < 1) (ρ : ℝ → ℝ) (hz : z ∈ box) (hn : z ≠ 0) :
    base ρ α z = HeatPotential.potential α z - ρ (z.1/(π/4)) * planePotential α z := by
  rw [base,split ha h1 hz hn]
  ring

private theorem base_flip (ha : 0 < α) (h1 : α < 1) (ρ : ℝ → ℝ) {x y : ℝ}
    (hz : (x,y) ∈ box) : base ρ α (x,-y) = base ρ α (x,y) := by
  by_cases hn : (x,y) = (0:Point)
  · have hy : y = 0 := congrArg Prod.snd hn
    simp [hy]
  have hz' : (x,-y) ∈ box := by simpa [box,mem_ball_zero_iff,Prod.norm_def] using hz
  have hn' : (x,-y) ≠ (0:Point) := by simpa [Prod.ext_iff] using hn
  rw [base_eq ha h1 ρ hz hn,base_eq ha h1 ρ hz' hn',potential_flip]
  simp only [planePotential,Kernel.radius,neg_sq]

private theorem base_neg (ha : 0 < α) (h1 : α < 1) (he : ∀ x, ρ (-x) = ρ x)
    (hz : z ∈ box) : base ρ α (-z) = base ρ α z := by
  by_cases hn : z = 0
  · simp [hn]
  have hz' : -z ∈ box := by simpa [box,mem_ball_zero_iff] using hz
  rw [base_eq ha h1 ρ hz hn,base_eq ha h1 ρ hz' (neg_ne_zero.mpr hn),
    HeatPotential.potential_even,Prod.fst_neg,neg_div,he]
  simp only [planePotential,Kernel.radius,Prod.fst_neg,Prod.snd_neg,neg_sq]

/-- Central-period representative of the regular difference in (st:Eper). -/
def E (ρ : ℝ → ℝ) (α P r v : ℝ) : ℝ :=
  (2*π/P)^α * base ρ α (2*π/P*r,2*π/P*v)

theorem scaling (ρ : ℝ → ℝ) (α : ℝ) (hp : 0 < P) (r v : ℝ) :
    E ρ α P r v = P ^ (-α) * E ρ α 1 (r/P) (v/P) := by
  have h (t : ℝ) : 2*π/P*t = 2*π*(t/P) := by ring
  rw [E,E,div_one,h r,h v,Real.div_rpow (by positivity) hp.le,Real.rpow_neg hp.le]
  ring

theorem scaled_bound (hp : 64 ≤ P) {r v : ℝ} (hr : r ∈ Icc (-(P/2)) (P/2))
    (hv : |v| ≤ 4) : ‖(2*π/P*r,2*π/P*v)‖ ≤ 3*π/2 := by
  have hp' : 0 < P := by linarith
  have h (w : ℝ) (hw : |w| ≤ P/2) : |2*π/P*w| ≤ 3*π/2 := by
    rw [abs_mul,abs_of_pos (show 0 < 2*π/P by positivity)]
    refine (mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*π/P by positivity)).trans ?_
    rw [show 2*π/P*(P/2) = π by field_simp]
    linarith [pi_pos]
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (h r (abs_le.mpr hr)) (h v (by linarith))

/-- Agreement with the physical kernels away from the central pole.
Values on the pole itself are fixed by the smooth extension. -/
theorem eq_green_sub (ha : 0 < α) (h1 : α < 1) (hc : Cutoff ρ K) (hp : 64 ≤ P)
    {r v : ℝ} (hr : r ∈ Icc (-(P/2)) (P/2)) (hv : |v| ≤ 4) (hn : (r,v) ≠ (0:Point)) :
    E ρ α P r v = ExteriorPeriodic.green α P r v - LevelVelocity.Gd ρ α (P/8) (r,v) := by
  have hp' : 0 < P := by linarith
  have hd : 0 < 2*π/P := by positivity
  have hn' : (2*π/P*r,2*π/P*v) ≠ (0:Point) := smul_ne_zero hd.ne' hn
  have he : ρ ((P/8)⁻¹ * v) = 1 := by
    apply hc.plateau
    rw [inv_mul_eq_div,abs_div,abs_of_pos (show 0 < P/8 by positivity),div_le_iff₀ (by positivity)]
    linarith
  have hs : (2*π/P*r)/(π/4) = (P/8)⁻¹ * r := by field_simp; ring
  have hl : Kernel.radius (2*π/P*r,2*π/P*v) = 2*π/P * Kernel.radius (r,v) :=
    Kernel.radius_smul hd (r,v)
  rw [E,base_eq ha h1 ρ (box_mem (scaled_bound hp hr hv)) hn',ExteriorPeriodic.green,
    LevelVelocity.Gd,LevelVelocity.kernel_eq,Kernel.potential,planePotential]
  simp only [he,hs,mul_one,hl]
  rw [Real.mul_rpow hd.le (Kernel.radius_pos hn).le,Real.rpow_neg hd.le]
  field_simp

/-- The exceptional horizontal set can be chosen independently of the
vertical coordinate, in particular along a varying graph. -/
theorem ae_slices (ha : 0 < α) (h1 : α < 1) (hc : Cutoff ρ K) (hp : 64 ≤ P) :
    ∀ᵐ r ∂volume.restrict (FirstIntegral.R P), ∀ v : ℝ, |v| ≤ 4 →
      E ρ α P r v = ExteriorPeriodic.green α P r v - LevelVelocity.Gd ρ α (P/8) (r,v) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) 0)] with r hr hn v hv
  exact eq_green_sub ha h1 hc hp hr hv (fun h => hn (congrArg Prod.fst h))

theorem ae_eq_green_sub (ha : 0 < α) (h1 : α < 1) (hc : Cutoff ρ K) (hp : 64 ≤ P)
    {v : ℝ} (hv : |v| ≤ 4) :
    (fun r => E ρ α P r v) =ᵐ[volume.restrict (Icc (-(P/2)) (P/2))]
      fun r => ExteriorPeriodic.green α P r v - LevelVelocity.Gd ρ α (P/8) (r,v) := by
  exact (ae_slices ha h1 hc hp).mono fun _ h => h _ hv

theorem joint_smooth (ha : 0 < α) (h1 : α < 1) (hc : Cutoff ρ K) (hp : 64 ≤ P)
    {z : Point} (hr : z.1 ∈ FirstIntegral.R P) (hv : |z.2| ≤ 4) :
    ContDiffAt ℝ ∞ (Function.uncurry (E ρ α P)) z := by
  have hz := box_mem (scaled_bound hp hr hv)
  have hi : ContDiffAt ℝ ∞ (fun x : Point => (2*π/P*x.1,2*π/P*x.2)) z :=
    (contDiffAt_const.mul contDiffAt_fst).prodMk (contDiffAt_const.mul contDiffAt_snd)
  have hg := ((base_smooth ha h1 hc).contDiffAt (isOpen_ball.mem_nhds hz)).comp z hi
  exact (contDiffAt_const (c := (2*π/P)^α)).mul hg

theorem smooth (ha : 0 < α) (h1 : α < 1) (hc : Cutoff ρ K) (hp : 64 ≤ P)
    {r : ℝ} (hr : r ∈ Icc (-(P/2)) (P/2)) : ContDiffOn ℝ ∞ (E ρ α P r) (Ioo (-4) 4) := by
  refine contDiffOn_const.mul ((base_smooth ha h1 hc).comp
    (contDiffOn_const.prodMk (contDiffOn_const.mul contDiffOn_id)) ?_)
  intro v hv
  exact box_mem (scaled_bound hp hr (abs_lt.mpr hv).le)

theorem even (ha : 0 < α) (h1 : α < 1) (ρ : ℝ → ℝ) (hp : 64 ≤ P)
    {r v : ℝ} (hr : r ∈ Icc (-(P/2)) (P/2)) (hv : |v| ≤ 4) :
    E ρ α P r (-v) = E ρ α P r v := by
  rw [E,E,mul_neg,base_flip ha h1 ρ (box_mem (scaled_bound hp hr hv))]

theorem horizontal_even (ha : 0 < α) (h1 : α < 1) (he : ∀ x, ρ (-x) = ρ x) (hp : 64 ≤ P)
    {r v : ℝ} (hr : r ∈ Icc (-(P/2)) (P/2)) (hv : |v| ≤ 4) :
    E ρ α P (-r) v = E ρ α P r v := by
  have hr' : -r ∈ Icc (-(P/2)) (P/2) := abs_le.mp (by rw [abs_neg]; exact abs_le.mpr hr)
  have h := base_neg ha h1 he (box_mem (scaled_bound hp hr hv))
  have heq : (2*π/P*(-r),2*π/P*(-v)) = -((2*π/P*r,2*π/P*v):Point) := by
    ext <;> simp
  rw [← even ha h1 ρ hp hr' hv,E,E,heq,h]

theorem derivative (ha : 0 < α) (h1 : α < 1) (hc : Cutoff ρ K) (hp : 64 ≤ P)
    {r v : ℝ} (hr : r ∈ Icc (-(P/2)) (P/2)) (hv : |v| ≤ 4) (q : ℕ) :
    iteratedDeriv q (E ρ α P r) v = (2*π/P)^α * ((2*π/P)^q *
      iteratedFDeriv ℝ q (base ρ α) (2*π/P*r,2*π/P*v) (fun _ => (0,1))) := by
  unfold E
  rw [iteratedDeriv_const_mul_field,slice _ isOpen_ball (base_smooth ha h1 hc)
    _ _ _ (box_mem (scaled_bound hp hr hv))]

theorem traces (ha : 0 < α) (h1 : α < 1) (hc : Cutoff ρ K) (hp : 64 ≤ P) (q : ℕ) :
    ContinuousOn (fun r => iteratedDeriv q (E ρ α P r) 0) (Icc (-(P/2)) (P/2)) := by
  have hh := (base_smooth ha h1 hc).differentiableOn_iteratedFDerivWithin
    (show (q : WithTop ℕ∞) < ∞ by simp) isOpen_ball.uniqueDiffOn
  have h := (hh.congr (iteratedFDerivWithin_of_isOpen q isOpen_ball).symm).continuousOn
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin q => Point) ℝ (fun _ => (0,1))
  have hw : ContinuousOn (fun r => L (iteratedFDeriv ℝ q (base ρ α) (2*π/P*r,2*π/P*0)))
      (Icc (-(P/2)) (P/2)) := L.continuous.comp_continuousOn
    (h.comp ((continuousOn_const.mul continuousOn_id).prodMk continuousOn_const)
      fun _ hr => box_mem (scaled_bound hp hr (by norm_num)))
  refine ((continuousOn_const (c := (2*π/P)^α)).mul
    ((continuousOn_const (c := (2*π/P)^q)).mul hw)).congr ?_
  intro r hr
  exact derivative ha h1 hc hp hr (by norm_num) q

/-- Uniform constants for the primitive on every sufficiently large period. -/
theorem data (ha : 0 < α) (h1 : α < 1) (hc : Cutoff ρ K) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ P : ℝ, 64 ≤ P →
      FirstPrimitive.Data P α A C (E ρ α P) := by
  obtain ⟨A,C,hA,hC,hb⟩ := base_bounds ha h1 hc
  refine ⟨(2*π)^α * A, 2*π*C, by positivity, by positivity, fun P hp =>
    ⟨fun _ hr => smooth ha h1 hc hp hr,
      fun _ hr _ hv => even ha h1 ρ hp hr (abs_lt.mpr hv).le, traces ha h1 hc hp, ?_⟩⟩
  intro r hr q v hv
  have hp' : 0 < P := by linarith
  have hd : 0 < 2*π/P := by positivity
  have hv' : |v| ≤ 4 := by linarith
  have hz := scaled_bound hp hr hv'
  have hs := slice _ isOpen_ball (base_smooth ha h1 hc) (2*π/P*r) 1 (2*π/P*v)
    (by rw [one_mul]; exact box_mem hz) q
  simp only [one_mul,one_pow] at hs
  rw [derivative ha h1 hc hp hr hv' q, ← hs,abs_mul,abs_mul,
    abs_of_pos (by positivity : 0 < (2*π/P)^α),abs_of_pos (by positivity : 0 < (2*π/P)^q)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hb _ _ hz q) (pow_nonneg hd.le _)) (by positivity : 0 ≤ (2*π/P)^α)).trans_eq ?_
  rw [Real.div_rpow (by positivity) hp'.le,div_pow,Real.rpow_sub hp',Real.rpow_natCast,
    Real.rpow_neg hp'.le,mul_pow]
  ring

/-- The constants are chosen before taking the period to infinity. -/
theorem eventual_data (ha : 0 < α) (h1 : α < 1) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ᶠ P : ℝ in atTop,
      FirstPrimitive.Regime P A C ∧ FirstPrimitive.Data P α A C (E GevreyBump.ρ α P) := by
  obtain ⟨A,C,hA,hC,hb⟩ := data ha h1 GevreyBump.cutoff
  refine ⟨A,C,hA,hC,?_⟩
  filter_upwards [eventually_ge_atTop (64:ℝ),eventually_ge_atTop (6*C)] with P hp hp'
  exact ⟨⟨hp',by linarith,hA.le,hC.le⟩, hb P hp⟩

end Gsqg.FirstKernel
