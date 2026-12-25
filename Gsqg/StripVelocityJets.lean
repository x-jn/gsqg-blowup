module

public import Gsqg.StripVelocityCore
public import Gsqg.EarlyStretch

@[expose] public section

/-!
# Every derivative in the central band, Lemma 5.11(i)

We retain the reciprocal cutoff as an argument of the kernel. A joint
scaling law then passes from a kernel to its derivative. The signed
difference is merely measurable and no derivative of it is used.
-/

noncomputable section
open Set Filter MeasureTheory Real Metric
open scoped Topology ContDiff
namespace Gsqg.StripVelocityJets

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p σ : ℝ} {F : ℝ → Point → E}

/-- Homogeneity when space and reciprocal cutoff are rescaled together. -/
structure Family (p : ℝ) (F : ℝ → Point → E) : Prop where
  degree : p < -1
  joint : ∀ σ z, z ≠ 0 → ContDiffAt ℝ ∞ F.uncurry (σ,z)
  support : ∀ σ z, 1 < σ*‖z‖ → F σ =ᶠ[𝓝 z] 0
  scaling : ∀ σ {r : ℝ}, 0 < r → ∀ z, F (σ/r) (r • z) = r^p • F σ z

def jac (F : ℝ → Point → E) (σ : ℝ) := fderiv ℝ (F σ)

theorem partial_smooth {z : Point} (h : ContDiffAt ℝ ∞ F.uncurry (σ,z)) :
    ContDiffAt ℝ ∞ (jac F).uncurry (σ,z) := by
  refine ContDiffAt.fderiv_succ (f := fun w : ℝ × Point => F w.1) (g := Prod.snd)
    ?_ (by fun_prop)
  rw [show (∞ : WithTop ℕ∞) + 1 = ∞ by simp]
  exact h.comp ((σ,z),z) (g := F.uncurry)
    (f := fun w : (ℝ × Point) × Point => (w.1.1,w.2))
    (show ContDiffAt ℝ ∞ (fun w : (ℝ × Point) × Point => (w.1.1,w.2)) ((σ,z),z) by fun_prop)

theorem Family.smooth (h : Family p F) (σ : ℝ) {z : Point} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (F σ) z :=
  (h.joint σ z hz).comp z (contDiffAt_const.prodMk contDiffAt_id)

theorem Family.derivative (h : Family p F) : Family (p-1) (jac F) := by
  refine ⟨by linarith [h.degree],fun σ z hz => partial_smooth (h.joint σ z hz),?_,?_⟩
  · intro σ z hz
    simpa only [jac,fderiv_zero] using (h.support σ z hz).fderiv (𝕜 := ℝ)
  intro σ r hr z
  have he : (fun w => F (σ/r) (r • w)) = r^p • F σ := funext (h.scaling σ hr)
  have hd := congrArg (fun g => fderiv ℝ g z) he
  rw [fderiv_comp_smul,fderiv_const_smul_field,Pi.smul_apply] at hd
  rw [jac,jac,Real.rpow_sub_one hr.ne',div_eq_inv_mul (r^p) r,mul_smul,← hd,inv_smul_smul₀ hr.ne']

/-- The single compact set [0,1] times the unit sphere works for
arbitrary cutoff lengths. -/
theorem Family.size (h : Family p F) :
    ∃ K : ℝ, 0 < K ∧ ∀ σ : ℝ, 0 ≤ σ → ∀ z : Point, z ≠ 0 → ‖F σ z‖ ≤ K * ‖z‖ ^ p := by
  have hC : ContinuousOn F.uncurry (Icc 0 1 ×ˢ sphere (0:Point) 1) := by
    rintro ⟨σ,z⟩ ⟨_,hz⟩
    apply (h.joint σ z _).continuousAt.continuousWithinAt
    rintro rfl
    simp at hz
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hC
  have hk : 0 < max 1 K := lt_max_of_lt_left zero_lt_one
  refine ⟨_,hk,fun σ hσ z hz => ?_⟩
  by_cases hh : 1 < σ*‖z‖
  · rw [(h.support _ _ hh).eq_of_nhds,Pi.zero_apply,norm_zero]
    positivity
  have hn := norm_pos_iff.mpr hz
  let w := ‖z‖⁻¹ • z
  have hw : w ∈ sphere (0:Point) 1 := by
    rw [mem_sphere,dist_zero_right]
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  have hb : ‖F (σ*‖z‖) w‖ ≤ max 1 K :=
    (hK (σ*‖z‖,w) ⟨⟨by positivity,le_of_not_gt hh⟩,hw⟩).trans (le_max_right _ _)
  have he := h.scaling (σ*‖z‖) hn w
  rw [mul_div_cancel_right₀ _ hn.ne',show ‖z‖ • w = z from smul_inv_smul₀ hn.ne' _] at he
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem Family.measurable (h : Family p F) (σ : ℝ) (x : Point) :
    AEStronglyMeasurable (fun z => F σ (x-z)) volume := by
  have hc : ContinuousOn (fun z => F σ (x-z)) ({x}ᶜ : Set Point) := by
    intro z hz
    exact ((h.smooth σ (sub_ne_zero.mpr (Ne.symm hz))).continuousAt.comp
      (f := fun z => x-z) (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  rw [← restrict_compl_singleton (μ := volume) x]
  exact hc.aestronglyMeasurable (measurableSet_singleton _).compl

end Scaling

/-- The actual cutoff family, with σ equal to 1/d. -/
def velocity (ρ : ℝ → ℝ) (α σ : ℝ) :=
  Kernel.velocity (Kernel.potential α (HeatKernel.coefficient α) ρ σ)

theorem velocity_family {α C : ℝ} {ρ : ℝ → ℝ} (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) :
    Family (-1-α) (velocity ρ α) := by
  refine ⟨by linarith,?_,Kernel.velocity_support _ _ (fun _ ht => hρ.support _ ht.le),?_⟩
  · intro σ z hz
    have hg : ContDiffAt ℝ ∞ (fun q : ℝ × Point => ρ (q.1*q.2.1) * ρ (q.1*q.2.2)) (σ,z) := by
      have := hρ.smooth
      fun_prop
    have hp : ContDiffAt ℝ ∞ (Kernel.potential α (HeatKernel.coefficient α) ρ).uncurry (σ,z) := by
      have h := hg.mul ((HeatCutoff.plane_smooth α hz).comp (σ,z)
        (g := HeatAnalytic.planePotential α) (f := Prod.snd) contDiffAt_snd)
      change ContDiffAt ℝ ∞ (fun q : ℝ × Point =>
        Kernel.potential α (HeatKernel.coefficient α) ρ q.1 q.2) (σ,z)
      simpa only [Function.comp_apply,Kernel.potential,HeatAnalytic.planePotential,mul_assoc] using h
    have h := partial_smooth hp
    exact (h.clm_apply (contDiffAt_const (c := ((0,1) : Point)))).neg.prodMk
      (h.clm_apply (contDiffAt_const (c := ((1,0) : Point))))
  exact fun σ _ hr => Kernel.velocity_scale _ _ ρ σ hr

section Convolution

def zone := {x : Point | |x.2| < 3/4}

theorem open_zone : IsOpen zone := isOpen_lt continuous_snd.abs continuous_const

structure Gap (f : Field) (B : ℝ) : Prop where
  meas : AEStronglyMeasurable f volume
  bound : ∀ z, |f z| ≤ B
  zero : ∀ z : Point, |z.2| ≤ 17/20 → f z = 0
  far : ∀ z : Point, 5/4 < |z.2| → f z = 0

variable {B p σ : ℝ} {f : Field} {x : Point}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → Point → E}

theorem Gap.nonneg (h : Gap f B) : 0 ≤ B := (abs_nonneg _).trans (h.bound 0)

theorem Gap.distance (h : Gap f B) (hx : x ∈ zone) {z : Point} (hz : f z ≠ 0) :
    1/10 < ‖x-z‖ := by
  have h₁ : 17/20 < |z.2| := lt_of_not_ge (mt (h.zero z) hz)
  have h₂ : |x.2-z.2| ≤ ‖x-z‖ := norm_snd_le (x-z)
  have h₃ := abs_sub_abs_le_abs_sub z.2 x.2
  rw [abs_sub_comm] at h₃
  linarith [show |x.2| < 3/4 from hx]

/-- One integrable derivative majorant in a full ball about x. The
tail exponent is positive precisely because p is below -1. -/
theorem Family.majorant (h : Family p F) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ, 0 ≤ σ → ∀ x ∈ zone, ∀ y ∈ ball x (1/32),
      ∀ {B f}, Gap f B → ∀ z, ‖f z • jac F σ (y-z)‖ ≤
        B * C * Kernel.tail (-1-p) (1/16) (x-z) := by
  obtain ⟨K,hK,hb⟩ := h.derivative.size
  refine ⟨K * 2 ^ (-(p-1)),by positivity,?_⟩
  intro σ hσ x hx y hy B f hf z
  have hB := hf.nonneg
  by_cases hz : f z = 0
  · rw [hz,zero_smul,norm_zero]
    exact mul_nonneg (by positivity) (Kernel.tail_nonneg _ _ _)
  have hd := hf.distance hx hz
  have h₁ : ‖y-x‖ < 1/32 := by rwa [mem_ball,dist_eq_norm] at hy
  have ht : ‖x-z‖/2 ≤ ‖y-z‖ := by
    have h₂ := norm_sub_le (y-z) (y-x)
    rw [sub_sub_sub_cancel_left] at h₂
    linarith
  have he : y-z ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [Kernel.tail,indicator_of_mem (show ‖x-z‖ ∈ Ioi (1/16:ℝ) from by
    rw [mem_Ioi]; linarith),norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul (hf.bound z) (hb σ hσ _ he) (norm_nonneg _) hB).trans ?_
  have hu := rpow_le_rpow_of_nonpos (by linarith : 0 < ‖x-z‖/2) ht
    (by linarith [h.degree] : p-1 ≤ 0)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hK.le) hB).trans_eq ?_
  rw [Real.div_rpow (norm_nonneg _) (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    show -2-(-1-p) = p-1 by ring]
  ring

def convolution (F : ℝ → Point → E) (σ : ℝ) (f : Field) (x : Point) :=
  ∫ z, f z • F σ (x-z)

structure Bounded (F : ℝ → Point → E) (D : ℝ) : Prop where
  pos : 0 < D
  bound : ∀ σ, 0 < σ → ∀ {B f}, Gap f B → ∀ x ∈ zone,
    Integrable (fun z => f z • F σ (x-z)) ∧ ‖convolution F σ f x‖ ≤ D * B

theorem Family.bounded_derivative (h : Family p F) :
    ∃ D, Bounded (jac F) D := by
  obtain ⟨C,hC,hb⟩ := h.majorant
  have he : 0 < -1-p := sub_pos.mpr h.degree
  obtain ⟨hi,hm⟩ := Kernel.tail_integral he (by norm_num : (0:ℝ) < 1/16)
  refine ⟨C * (8 / (-1-p) * (1/16:ℝ)^(-(-1-p))),by positivity,?_⟩
  intro σ hσ B f hf x hx
  have ha := (hi.comp_sub_left x).const_mul (B*C)
  have hn := hf.meas.smul (h.derivative.measurable σ x)
  have hv := ae_of_all volume (hb σ hσ.le x hx x (mem_ball_self (by norm_num)) hf)
  refine ⟨ha.mono' hn hv,(norm_integral_le_of_norm_le ha hv).trans_eq ?_⟩
  rw [integral_const_mul,integral_sub_left_eq_self,hm]
  ring

theorem Family.differentiate {D : ℝ} (h : Family p F) (hd : Bounded F D) (hσ : 0 < σ)
    (hf : Gap f B) (hx : x ∈ zone) :
    HasFDerivAt (convolution F σ f) (convolution (jac F) σ f x) x := by
  obtain ⟨C,_,hb⟩ := h.majorant
  have he : 0 < -1-p := sub_pos.mpr h.degree
  have hi := (Kernel.tail_integral he (by norm_num : (0:ℝ) < 1/16)).1.comp_sub_left x
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y z => f z • F σ (y-z)) (F' := fun y z => f z • jac F σ (y-z))
    (ball_mem_nhds x (by norm_num : (0:ℝ) < 1/32))
    (.of_forall fun y => hf.meas.smul (h.measurable σ y))
    (hd.bound σ hσ hf x hx).1 (hf.meas.smul (h.derivative.measurable σ x))
    (.of_forall fun z y hy => hb σ hσ.le x hx y hy hf z) (hi.const_mul (B*C)) ?_
  filter_upwards with z y hy
  by_cases hz : f z = 0
  · simp only [hz,zero_smul]
    exact hasFDerivAt_const 0 y
  have hne : y-z ≠ 0 := sub_ne_zero.mpr (by
    rintro rfl
    rw [mem_ball,dist_comm,dist_eq_norm] at hy
    linarith [hf.distance hx hz])
  have hs := ((h.smooth σ hne).differentiableAt (by simp)).hasFDerivAt
  have hv := (hs.comp (f := fun w => w-z) y (hasFDerivAt_sub_const z)).const_smul (f z)
  rw [ContinuousLinearMap.comp_id] at hv
  exact hv

theorem Family.smooth_convolution {D : ℝ} (h : Family p F) (hd : Bounded F D) (hσ : 0 < σ)
    (hf : Gap f B) : ContDiffOn ℝ ∞ (convolution F σ f) zone := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing p D E with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx => (h.differentiate hd hσ hf hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen open_zone]
    obtain ⟨L,hL⟩ := h.bounded_derivative
    exact ⟨fun x hx => (h.differentiate hd hσ hf hx).differentiableAt.differentiableWithinAt,
      by simp,(ih h.derivative hL).congr (fun x hx => (h.differentiate hd hσ hf hx).fderiv)⟩

theorem Family.all_orders {D : ℝ} (h : Family p F) (hd : Bounded F D) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ σ, 0 < σ → ∀ {B f}, Gap f B → ∀ x ∈ zone,
      ‖iteratedFDeriv ℝ n (convolution F σ f) x‖ ≤ K * B := by
  induction n generalizing p D E with
  | zero =>
    refine ⟨D,hd.pos,fun σ hσ _ _ hf x hx => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact (hd.bound σ hσ hf x hx).2
  | succ n ih =>
    obtain ⟨L,hL⟩ := h.bounded_derivative
    obtain ⟨K,hK,hb⟩ := ih h.derivative hL
    refine ⟨K,hK,?_⟩
    intro σ hσ B f hf x hx
    have he : fderiv ℝ (convolution F σ f) =ᶠ[𝓝 x] convolution (jac F) σ f :=
      eventuallyEq_of_mem (open_zone.mem_nhds hx)
        (fun y hy => (h.differentiate hd hσ hf hy).fderiv)
    rw [← norm_iteratedFDeriv_fderiv,(he.iteratedFDeriv ℝ n).eq_of_nhds]
    exact hb σ hσ hf x hx

end Convolution

section Physical
variable {α d C e B : ℝ} {ρ p : ℝ → ℝ}

theorem velocity_bounded (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1) :
    ∃ D, Bounded (velocity ρ α) D := by
  obtain ⟨D,hD,hK⟩ := EarlyVelocity.strip_gsqg hα ha (by norm_num : (0:ℝ) < 5/4)
    (HeatKernel.coefficient α) (hρ.smooth.of_le (by simp)) (fun t ht => hρ.support t ht.le)
  refine ⟨D,hD,?_⟩
  intro σ hσ B f hf x hx
  have hi : Integrable (velocity ρ α σ) :=
    Kernel.velocity_integrable α _ hα ha (hρ.smooth.of_le (by simp))
      (fun t ht => hρ.support t ht.le) hσ
  refine ⟨(hi.comp_sub_left x).bdd_smul B hf.meas
    (ae_of_all _ (fun z => by rw [Real.norm_eq_abs]; exact hf.bound z)),?_⟩
  rw [convolution,← Kernel.convolve_eq]
  exact hK σ hσ.le f B hf.nonneg hf.bound hf.far x

/-- The bounds for the central difference hold at *all* horizontal
positions and all orders, with a constant chosen before d or W. -/
theorem central_difference (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1)
    (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {d B : ℝ} {f : Field}, 0 < d → Gap f B →
      ContDiffOn ℝ ∞ (LevelVelocity.Kd ρ α d f) zone ∧
      ∀ x : Point, |x.2| ≤ 1/2 →
        ‖iteratedFDeriv ℝ n (LevelVelocity.Kd ρ α d f) x‖ ≤ K * B := by
  obtain ⟨D,hD⟩ := velocity_bounded hρ hα ha
  have hh := velocity_family hρ hα
  obtain ⟨K,hK,hb⟩ := hh.all_orders hD n
  refine ⟨K,hK,?_⟩
  intro d B f hd hf
  have he : LevelVelocity.Kd ρ α d f = convolution (velocity ρ α) d⁻¹ f :=
    funext (Kernel.convolve_eq _ _)
  rw [he]
  exact ⟨hh.smooth_convolution hD (inv_pos.mpr hd) hf,
    fun x hx => hb _ (inv_pos.mpr hd) hf x (show |x.2| < 3/4 by linarith)⟩

end Physical

section Background

open StripVelocityCore (background background_support shear)
open KernelProfile (Signed)
open ModeLeibniz (plus)

variable {e B d α C : ℝ} {p ρ : ℝ → ℝ} {W : Field}

theorem plateau (hp : Signed e p) (z : Point) (hz : |z.2| ≤ 17/20) :
    background p z = 1 := by
  rw [background,LevelGraph.tail,← hp.mass,← integral_indicator measurableSet_Ioi,
    ← integral_indicator (show MeasurableSet (plus e) from measurableSet_Icc)]
  refine integral_congr_ae (.of_forall fun u => ?_)
  by_cases hu : u ∈ plus e
  · have h : u ∈ Ioi z.2 := by
      rw [mem_Ioi]
      linarith [hu.1,hp.small.2,(abs_le.mp hz).2]
    rw [indicator_of_mem h,indicator_of_mem hu]
  rw [indicator_of_notMem hu]
  by_cases hv : u ∈ ModeLeibniz.minus e
  · exact indicator_of_notMem (show u ∉ Ioi z.2 by
      rw [mem_Ioi,not_lt]
      linarith [hv.2,hp.small.2,(abs_le.mp hz).1]) _
  simp [indicator,hp.supported u (not_or.mpr ⟨hu,hv⟩)]

theorem difference_gap (hp : Signed e p) (hw : AEStronglyMeasurable W volume)
    (hi : ∀ z : Point, |z.2| ≤ 85/100 → W z = 1)
    (hs : ∀ z : Point, 115/100 ≤ |z.2| → W z = 0)
    (hb : ∀ z, |W z - background p z| ≤ B) :
    Gap (W - background p) B := by
  refine ⟨hw.sub (StripVelocityCore.background_C1 hp).continuous.aestronglyMeasurable,hb,?_,?_⟩
  · intro z hz
    rw [Pi.sub_apply,hi z (by linarith),plateau hp z hz,sub_self]
  intro z hz
  rw [Pi.sub_apply,hs z (by linarith),background_support hp z hz,sub_self]

theorem difference_shear (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1)
    (hd : 0 < d) (hp : Signed e p) (hw : AEStronglyMeasurable W volume)
    (hb : ∀ z, W z ∈ Icc (0:ℝ) 1) :
    LevelVelocity.Kd ρ α d (W - background p) =
      LevelVelocity.Kd ρ α d W - fun z => (TruncatedDrift.Ud ρ α e d p z.2,0) := by
  funext z
  have hi := LevelVelocity.Kd_integrable hρ ha hd
  have hc : HasCompactSupport (LevelVelocity.Gd ρ α d) :=
    LevelVelocity.compact hρ.support hd
  have hv : HasCompactSupport (MatrixContinuity.rotatedGradient (LevelVelocity.Gd ρ α d)) :=
    (hc.fderiv ℝ).comp_left (g := MatrixContinuity.turn) (map_zero _)
  rw [Pi.sub_apply,← shear hρ hα ha hd hp]
  simp_rw [LevelVelocity.Kd_eq,Kernel.convolve,Pi.sub_apply,sub_smul]
  exact integral_sub (StripVelocityCore.measurable_pairing hi hw (fun z =>
    (abs_of_nonneg (hb z).1).trans_le (hb z).2) z)
    (LevelVelocity.smul_left hi hv (StripVelocityCore.background_C1 hp).continuous z)

/-- Lemma 5.11(i), the derivative assertion. The real number B may be
any uniform bound on |W-b|. In particular the bound applies to every
component partial derivative by evaluation on coordinate vectors. -/
theorem st_vel_jets (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {d e B : ℝ} {p : ℝ → ℝ} {W : Field},
      0 < d → Signed e p → AEStronglyMeasurable W volume →
      (∀ z, W z ∈ Icc (0:ℝ) 1) → (∀ z : Point, |z.2| ≤ 85/100 → W z = 1) →
      (∀ z : Point, 115/100 ≤ |z.2| → W z = 0) →
      (∀ z, |W z - background p z| ≤ B) →
      let g := LevelVelocity.Kd ρ α d W - fun z => (TruncatedDrift.Ud ρ α e d p z.2,0)
      ContDiffOn ℝ ∞ g zone ∧
      ∀ x : Point, |x.2| ≤ 1/2 → ‖iteratedFDeriv ℝ n g x‖ ≤ K * B := by
  obtain ⟨K,hK,hb⟩ := central_difference hρ hα ha n
  refine ⟨K,hK,?_⟩
  intro d e B p W hd hp hw hr hi hs he g
  unfold g
  rw [← difference_shear hρ hα ha hd hp hw hr]
  exact hb hd (difference_gap hp hw hi hs he)

def distance (p : ℝ → ℝ) (W : Field) := ⨆ z, |W z - background p z|

theorem le_distance (hp : Signed e p) (hr : ∀ z, W z ∈ Icc (0:ℝ) 1) (z : Point) :
    |W z - background p z| ≤ distance p W := by
  have hi := StripVelocityCore.profile_integrable hp
  have hm (x : Point) : |background p x| ≤ ∫ u, ‖p u‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral hi.norm
      (.of_forall fun u => norm_nonneg (p u)))
  apply le_ciSup (f := fun x => |W x - background p x|) _ z
  refine ⟨1 + ∫ u, ‖p u‖,forall_mem_range.mpr fun x => ?_⟩
  exact (abs_sub _ _).trans (add_le_add
    ((abs_of_nonneg (hr x).1).trans_le (hr x).2) (hm x))

/-- The simultaneous statement of Lemma 5.11(i) with the exact
pointwise supremum, including finite cutoffs in the
transition region. -/
theorem st_vel_i (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1) :
    ∃ D : ℝ, ∃ K : ℕ → ℝ, 0 < D ∧ (∀ n, 0 < K n) ∧
      ∀ {d e : ℝ} {p : ℝ → ℝ} {W : Field}, 0 < d → Signed e p →
      AEStronglyMeasurable W volume → (∀ z, W z ∈ Icc (0:ℝ) 1) →
      (∀ z : Point, |z.2| ≤ 85/100 → W z = 1) →
      (∀ z : Point, 115/100 ≤ |z.2| → W z = 0) →
      let V := LevelVelocity.Kd ρ α d W
      let g := V - fun z => (TruncatedDrift.Ud ρ α e d p z.2,0)
      (∀ x, ‖V x‖ ≤ D ∧ |(V x).2| ≤ D * distance p W) ∧
      ContDiffOn ℝ ∞ g zone ∧
      ∀ n : ℕ, ∀ x : Point, |x.2| ≤ 1/2 → ‖iteratedFDeriv ℝ n g x‖ ≤ K n * distance p W := by
  obtain ⟨D,hD,hb⟩ := StripVelocityCore.measurable_velocity hρ hα ha
  choose K hK hk using st_vel_jets hρ hα ha
  refine ⟨D,K,hD,hK,?_⟩
  intro d e p W hd hp hw hr hi hs V g
  have h := le_distance hp hr
  exact ⟨hb hd hp hw hr hs h,(hk 0 hd hp hw hr hi hs h).1,
    fun n => (hk n hd hp hw hr hi hs h).2⟩

/-- The reference matrix used in the outer stretching argument. The
two costs are kept separate, so an arbitrary power of Q may be absorbed
in either term on the early interval of (S4). -/
theorem matrix_error (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1)
    (hχ : TruncatedDrift.Window ρ) (hp : Signed e p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {d B : ℝ} {W : Field}, 8 ≤ d →
      AEStronglyMeasurable W volume → (∀ z, W z ∈ Icc (0:ℝ) 1) →
      (∀ z : Point, |z.2| ≤ 85/100 → W z = 1) →
      (∀ z : Point, 115/100 ≤ |z.2| → W z = 0) →
      (∀ z, |W z - background p z| ≤ B) →
      ‖fderiv ℝ (LevelVelocity.Kd ρ α d W) 0 - EarlyStretch.base (StripVelocityCore.beta α e p)‖ ≤
        K * B + TruncatedDrift.errorConst α p 1 * d ^ (-1-α) := by
  obtain ⟨K,hK,hj⟩ := st_vel_jets hρ hα ha 1
  refine ⟨K,hK,?_⟩
  intro d B W hd hw hr hi hs hb
  have hd' : 0 < d := by linarith
  obtain ⟨hc,hb'⟩ := hj hd' hp hw hr hi hs hb
  let u := TruncatedDrift.Ud ρ α e d p
  let g := LevelVelocity.Kd ρ α d W - fun z => (u z.2,0)
  have h₀ : (0:Point) ∈ zone := by change |(0:ℝ)| < 3/4; norm_num
  have hg : DifferentiableAt ℝ g 0 :=
    (hc.contDiffAt (open_zone.mem_nhds h₀)).differentiableAt (by simp)
  have hg' : ‖fderiv ℝ g 0‖ ≤ K * B := by
    rw [← norm_iteratedFDeriv_one]
    exact hb' 0 (by simp)
  obtain ⟨hu,he⟩ := StripVelocityCore.drift_error hα ha hp hχ hd
  have hu' : HasDerivAt u (deriv u 0) 0 := hu.hasDerivAt
  have hdU := (hu'.comp_hasFDerivAt (0:Point) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    ).prodMk (hasFDerivAt_const (0:ℝ) (0:Point))
  have hU : HasFDerivAt (fun z : Point => (u z.2,0)) (EarlyStretch.base (deriv u 0)) 0 := hdU
  have h := hg.hasFDerivAt.add hU
  unfold g at h
  rw [sub_add_cancel] at h
  rw [h.fderiv,add_sub_assoc]
  refine (norm_add_le _ _).trans (add_le_add hg' (le_trans ?_ he))
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro v
  change ‖(deriv u 0 * v.2,(0:ℝ)) - (StripVelocityCore.beta α e p * v.2,(0:ℝ))‖ ≤ _
  rw [Prod.mk_sub_mk,sub_zero,← sub_mul,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),
    norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_snd_le v) (abs_nonneg _)

end Background

end Gsqg.StripVelocityJets
