module

public import Gsqg.LevelVelocity
public import Gsqg.FirstScale
public import Gsqg.FirstStretch
public import Gsqg.Multilinear
public import Gsqg.WaveOrientation
public import Gsqg.ModeGraph
public import Gsqg.TruncatedGeneral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# The first variation of the central matrix, Lemma 5.11(ii)

The label and the physical height are distinct integration variables.
All remainders below are in the operator norm of real 2 by 2 matrices.
-/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff Real
namespace Gsqg.StripVelocityMatrix

open MatrixContinuity LevelVelocity
abbrev Matrix := Plane →L[ℝ] Plane

section Generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The horizontal envelope is independent of the cutoff. Only its
integral enters the final Taylor estimate. -/
structure Envelope (D : Plane → E) (B : ℝ → ℝ) : Prop where
  meas : StronglyMeasurable D
  integrable : Integrable B
  nonneg : ∀ x, 0 ≤ B x
  bound : ∀ x y, 17/20 ≤ |y| → |y| ≤ 23/20 → ‖D (x,y)‖ ≤ B x
  lip : ∀ x y Y, 9/10 ≤ |y| → |y| ≤ 11/10 → |Y-y| ≤ 1/32 →
    ‖D (x,Y) - D (x,y)‖ ≤ B x * |Y-y|

/-- The linear term, written in the physical horizontal coordinate X'=-r. -/
def variation (D : Plane → E) (p : ℝ → ℝ) (V : Plane → ℝ) : E :=
  ∫ z, (p z.2 * V z) • D z

variable {D : Plane → E} {B p : ℝ → ℝ} {η δ M : ℝ} {V Z : Plane → ℝ}

def Bands (p : ℝ → ℝ) : Prop :=
  ∀ y, p y ≠ 0 → 9/10 ≤ |y| ∧ |y| ≤ 11/10

omit [CompleteSpace E] in
theorem variation_bound (h : Envelope D B) (hp : Integrable p) (hs : Bands p)
    (hv : Measurable V) (hb : ∀ x y, p y ≠ 0 → |V (x,y)| ≤ M) (_hM : 0 ≤ M) :
    Integrable (fun z : Plane ↦ (p z.2 * V z) • D z) ∧
    ‖variation D p V‖ ≤ (∫ x, B x) * (∫ y, ‖p y‖) * M := by
  have major := (h.integrable.mul_prod hp.norm).mul_const M
  have limit : ∀ z : Plane, ‖(p z.2 * V z) • D z‖ ≤ B z.1 * ‖p z.2‖ * M := by
    rintro ⟨x,y⟩
    by_cases hy : p y = 0
    · simp [hy]
    have ⟨hl,hu⟩ := hs y hy
    rw [norm_smul,norm_mul,mul_comm, mul_assoc (B x)]
    exact mul_le_mul (h.bound x y (by linarith) (by linarith))
      (mul_le_mul_of_nonneg_left (hb x y hy) (norm_nonneg _)) (by positivity) (h.nonneg _)
  constructor
  · refine major.mono' ?_ (.of_forall limit)
    exact ((hp.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).mul hv.aestronglyMeasurable).smul
        h.meas.aestronglyMeasurable
  · refine (norm_integral_le_of_norm_le major (.of_forall limit)).trans_eq ?_
    rw [integral_mul_const, integral_prod_mul B (fun y ↦ ‖p y‖)]

/-- Vertical Fubini using an integrable slice, before expanding in Z.
No regularity of the graph in either coordinate is used here. -/
theorem vertical {k : ℝ → ℝ} {g : ℝ → E} (hp : Integrable p)
    (hg : Integrable g) (hk : Measurable k) :
    Integrable (fun y ↦ p y • (∫ v in Iio (k y), g v)) ∧
    (∫ v, MovingJoin.profile p k v • g v) =
      ∫ y, p y • (∫ v in Iio (k y), g v) := by
  let F := fun y v ↦ p y • (Iio (k y)).indicator g v
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hm : MeasurableSet {q : Plane | q.2 < k q.1} :=
      measurableSet_lt measurable_snd (hk.comp measurable_fst)
    refine ((hp.smul_prod hg).indicator hm).congr (Eventually.of_forall fun q ↦ ?_)
    simp only [F, Function.uncurry, indicator, mem_Iio, mem_ofPred_eq]
    split <;> simp
  have hi (y : ℝ) : (∫ v, F y v) = p y • (∫ v in Iio (k y), g v) := by
    rw [← integral_indicator measurableSet_Iio,← integral_smul]
  constructor
  · simp_rw [← hi]
    exact hF.integral_prod_left
  · simp_rw [← hi]
    rw [integral_integral_swap hF]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    simp only [MovingJoin.profile]
    rw [← integral_smul_const]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [F,indicator,mem_Iio,mem_ofPred_eq]
    split <;> simp

set_option maxHeartbeats 600000 in
theorem column (h : Envelope D B) (hp : Integrable p) (hs : Bands p)
    (hz : Measurable Z) (hη : 0 ≤ η) (ht : η ≤ 1/32)
    (hb : ∀ x y, p y ≠ 0 → |Z (x,y)| ≤ η) (x : ℝ)
    (hi : Integrable (fun v ↦ D (x,v))) :
    Integrable (fun y ↦ p y • (∫ v in y..y + Z (x,y), D (x,v))) ∧
    (∫ v, (MovingJoin.profile p (fun y ↦ y + Z (x,y)) v - LevelGraph.tail p v) • D (x,v)) =
      (∫ y, p y • (∫ v in y..y + Z (x,y), D (x,v))) ∧
    (∀ y, ‖p y • (∫ v in y..y + Z (x,y), D (x,v)) - (p y * Z (x,y)) • D (x,y)‖ ≤
      B x * ‖p y‖ * η^2) := by
  let k := fun y ↦ y + Z (x,y)
  have hk : Measurable k := measurable_id.add (hz.comp (measurable_const.prodMk measurable_id))
  have ⟨hA,hA'⟩ := vertical hp hi hk
  have ⟨hB,hB'⟩ := vertical hp hi (measurable_id : Measurable (fun y : ℝ ↦ y))
  have he (v : ℝ) : LevelGraph.tail p v = MovingJoin.profile p (fun y ↦ y) v := by
    rw [LevelGraph.tail,← integral_indicator measurableSet_Ioi]
    rfl
  have hint (l : ℝ → ℝ) (hl : Measurable l) :
      Integrable (fun v ↦ MovingJoin.profile p l v • D (x,v)) := by
    have hm : MeasurableSet {q : Plane | q.2 < l q.1} :=
      measurableSet_lt measurable_snd (hl.comp measurable_fst)
    refine ((hp.smul_prod hi).indicator hm).integral_prod_right.congr (.of_forall fun v ↦ ?_)
    simp only [MovingJoin.profile]
    rw [← integral_smul_const]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [indicator,mem_ofPred_eq]
    split <;> simp
  have hu (y : ℝ) : p y • (∫ v in y..y + Z (x,y), D (x,v)) =
      p y • (∫ v in Iio (k y), D (x,v)) - p y • (∫ v in Iio y, D (x,v)) := by
    rw [← intervalIntegral.integral_Iio_sub_Iio' hi.integrableOn hi.integrableOn,smul_sub]
  refine ⟨?_,?_,?_⟩
  · simp_rw [hu]
    exact hA.sub hB
  · simp only [hu,he,sub_smul]
    exact (integral_sub (hint k hk) (hint _ measurable_id)).trans
      ((congrArg₂ (· - ·) hA' hB').trans (integral_sub hA hB).symm)
  · intro y
    have hn := h.nonneg x
    by_cases hy : p y = 0
    · simp [hy]
    have ⟨hl,hh⟩ := hs y hy
    have hv := hb x y hy
    have he' : (∫ v in y..y + Z (x,y), D (x,v) - D (x,y)) =
        (∫ v in y..y + Z (x,y), D (x,v)) - Z (x,y) • D (x,y) := by
      rw [intervalIntegral.integral_sub hi.intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const,add_sub_cancel_left]
    rw [mul_smul,← smul_sub,← he',norm_smul]
    have hs' : ‖∫ v in y..y + Z (x,y), D (x,v) - D (x,y)‖ ≤ B x * η * η := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B x * η) ?_).trans ?_
      · intro v hv'
        have hw := uIcc_subset_Icc (show y ∈ Icc (y-η) (y+η) from ⟨by linarith,by linarith⟩)
          (show y + Z (x,y) ∈ Icc (y-η) (y+η) from
            ⟨by linarith [(abs_le.mp hv).1],by linarith [(abs_le.mp hv).2]⟩)
          (uIoc_subset_uIcc hv')
        have hm : |v-y| ≤ η := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
        exact (h.lip x y v hl hh (hm.trans ht)).trans (mul_le_mul_of_nonneg_left hm hn)
      · rw [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left hv (mul_nonneg hn hη)
    exact (mul_le_mul_of_nonneg_left hs' (norm_nonneg _)).trans_eq (by ring)

/-- Taylor expansion of the matrix integral. In particular the error uses
only the uniform graph displacement, independently of all derivatives. -/
theorem taylor (h : Envelope D B) (hp : Integrable p) (hs : Bands p)
    (hz : Measurable Z) (hη : 0 ≤ η) (ht : η ≤ 1/32)
    (hb : ∀ x y, p y ≠ 0 → |Z (x,y)| ≤ η) (hi : Integrable D)
    {F : Plane → ℝ} (hf : ∀ x v, F (x,v) =
      MovingJoin.profile p (fun y ↦ y + Z (x,y)) v - LevelGraph.tail p v)
    (hg : Integrable fun z ↦ F z • D z) :
    ‖(∫ z, F z • D z) - variation D p Z‖ ≤ (∫ x, B x) * (∫ y, ‖p y‖) * η^2 := by
  have hv := (variation_bound h hp hs hz hb hη).1
  unfold variation
  rw [Measure.volume_eq_prod] at hi hg hv ⊢
  rw [integral_prod _ hg, integral_prod _ hv, ← integral_sub hg.integral_prod_left hv.integral_prod_left]
  refine (norm_integral_le_of_norm_le
    ((h.integrable.mul_const (∫ y, ‖p y‖)).mul_const (η^2)) ?_).trans_eq
    (by rw [integral_mul_const,integral_mul_const])
  filter_upwards [hi.prod_right_ae,hv.prod_right_ae] with x hix hvx
  obtain ⟨hc,he,hr⟩ := column h hp hs hz hη ht hb x hix
  simp only [hf]
  rw [he, ← integral_sub hc hvx]
  refine (norm_integral_le_of_norm_le
    ((hp.norm.const_mul (B x)).mul_const (η^2)) (.of_forall hr)).trans_eq ?_
  rw [integral_mul_const,integral_const_mul]

omit [CompleteSpace E] in
theorem variation_sub (h : Envelope D B) (hp : Integrable p) (hs : Bands p)
    (hz : Measurable Z) (hv : Measurable V) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hb : ∀ x y, p y ≠ 0 → |Z (x,y)| ≤ η)
    (hr : ∀ x y, p y ≠ 0 → |Z (x,y) - V (x,y)| ≤ δ) :
    ‖variation D p Z - variation D p V‖ ≤ (∫ x, B x) * (∫ y, ‖p y‖) * δ := by
  have hV (x y : ℝ) (hy : p y ≠ 0) : |V (x,y)| ≤ η + δ := by
    linarith [abs_sub_abs_le_abs_sub (V (x,y)) (Z (x,y)),abs_sub_comm (Z (x,y)) (V (x,y)),hr x y hy,hb x y hy]
  have h1 := (variation_bound h hp hs hz hb hη).1
  have h2 := (variation_bound h hp hs hv hV (add_nonneg hη hδ)).1
  have he := (variation_bound h hp hs (hz.sub hv) hr hδ).2
  unfold variation at he ⊢
  rw [← integral_sub h1 h2]
  simpa only [Pi.sub_apply, mul_sub,sub_smul] using he


omit [CompleteSpace E] in
/-- The map is genuinely linear in its argument. -/
theorem variation_smul (D : Plane → E) (p : ℝ → ℝ) (r : ℝ) (V : Plane → ℝ) :
    variation D p (fun z ↦ r * V z) = r • variation D p V := by
  unfold variation
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [mul_left_comm (p z.2) r,mul_smul]

omit [CompleteSpace E] in
theorem variation_add (h : Envelope D B) (hp : Integrable p) (hs : Bands p)
    (hz : Measurable Z) (hv : Measurable V) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hb : ∀ x y, p y ≠ 0 → |Z (x,y)| ≤ η) (hr : ∀ x y, p y ≠ 0 → |V (x,y)| ≤ δ) :
    variation D p (Z+V) = variation D p Z + variation D p V := by
  have h1 := (variation_bound h hp hs hz hb hη).1
  have h2 := (variation_bound h hp hs hv hr hδ).1
  unfold variation
  simp only [Pi.add_apply,mul_add,add_smul,integral_add h1 h2]

end Generic

section Kernel

variable {ρ : ℝ → ℝ} {α C d : ℝ}
open HeatKernel (coefficient)

/-- Reciprocal cutoff length as in the kernel identity in §6. -/
def J (ρ : ℝ → ℝ) (α σ : ℝ) :=
  Kernel.velocity (Kernel.potential α (coefficient α) ρ σ)

private theorem partial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Plane → E} {σ : ℝ} {z : Plane}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (σ,z)) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun σ ↦ fderiv ℝ (F σ))) (σ,z) := by
  refine ContDiffAt.fderiv_succ (f := fun w : ℝ × Plane ↦ F w.1) (g := Prod.snd) ?_ (by fun_prop)
  rw [show (∞ : WithTop ℕ∞) + 1 = ∞ by simp]
  exact hf.comp ((σ,z),z) (g := Function.uncurry F)
    (f := fun w : (ℝ × Plane) × Plane ↦ (w.1.1,w.2))
    (show ContDiffAt ℝ ∞ (fun w : (ℝ × Plane) × Plane ↦ (w.1.1,w.2)) ((σ,z),z) by fun_prop)

private theorem potential_joint (hρ : HeatCutoff.Cutoff ρ C) (α σ : ℝ) {z : Plane} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (Kernel.potential α (coefficient α) ρ)) (σ,z) := by
  have h : ContDiffAt ℝ ∞ (fun q : ℝ × Plane ↦ ρ (q.1*q.2.1) * ρ (q.1*q.2.2)) (σ,z) := by
    have := hρ.smooth
    fun_prop
  have hg := h.mul ((HeatCutoff.plane_smooth α hz).comp (σ,z)
    (g := HeatAnalytic.planePotential α) (f := Prod.snd) contDiffAt_snd)
  change ContDiffAt ℝ ∞ (fun q : ℝ × Plane ↦ Kernel.potential α (coefficient α) ρ q.1 q.2) (σ,z)
  simpa only [Function.comp_apply,Kernel.potential,HeatAnalytic.planePotential,mul_assoc] using hg

theorem J_joint (hρ : HeatCutoff.Cutoff ρ C) (α σ : ℝ) {z : Plane} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (J ρ α)) (σ,z) := by
  have h := partial_smooth (potential_joint hρ α σ hz)
  exact (h.clm_apply (contDiffAt_const (c := ((0,1) : Plane)))).neg.prodMk
    (h.clm_apply (contDiffAt_const (c := ((1,0) : Plane))))

theorem J_smooth (hρ : HeatCutoff.Cutoff ρ C) (α σ : ℝ) {z : Plane} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (J ρ α σ) z :=
  (J_joint hρ α σ hz).comp z (contDiffAt_const.prodMk contDiffAt_id)

private theorem jac_smooth (hρ : HeatCutoff.Cutoff ρ C) (α σ : ℝ) {z : Plane} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fderiv ℝ (J ρ α σ)) z :=
  (J_smooth hρ α σ hz).fderiv_right (by simp)

theorem J_scale₂ (ρ : ℝ → ℝ) (α σ : ℝ) {r : ℝ} (hr : 0 < r) (z : Plane) :
    fderiv ℝ (fderiv ℝ (J ρ α (σ/r))) (r • z) =
      r ^ (-3-α) • fderiv ℝ (fderiv ℝ (J ρ α σ)) z := by
  have h : (fun w ↦ fderiv ℝ (J ρ α (σ/r)) (r • w)) =
      r ^ (-2-α) • fderiv ℝ (J ρ α σ) :=
    funext (Kernel.velocity_deriv_scale α (coefficient α) ρ σ hr)
  have hd := congrArg (fun G ↦ fderiv ℝ G z) h
  rw [fderiv_comp_smul, fderiv_const_smul_field, Pi.smul_apply] at hd
  rw [show -3-α = -2-α-1 by ring, Real.rpow_sub_one hr.ne',
    div_eq_inv_mul (r ^ (-2-α)) r, mul_smul, ← hd, inv_smul_smul₀ hr.ne']

private theorem envelope_of_scaling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ) (hp : p ≤ -2) (F : ℝ → Plane → E)
    (hc : ∀ σ z, z ≠ 0 → ContinuousAt (Function.uncurry F) (σ,z))
    (hs : ∀ σ z, 1 < σ * ‖z‖ → F σ z = 0)
    (ht : ∀ σ {r : ℝ}, 0 < r → ∀ z, F (σ/r) (r • z) = r ^ p • F σ z) :
    ∃ K : ℝ, 0 < K ∧ ∀ σ : ℝ, 0 ≤ σ → ∀ z : Plane, 17/20 ≤ |z.2| →
      ‖F σ z‖ ≤ K * (1 + z.1^2)⁻¹ := by
  have hm : ContinuousOn (Function.uncurry F)
      (Icc 0 2 ×ˢ Metric.sphere (0:Plane) (1/2)) := by
    rintro ⟨σ,z⟩ ⟨_,hz⟩
    apply (hc σ z _).continuousWithinAt
    rintro rfl
    norm_num [Metric.mem_sphere] at hz
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hm
  let C := max 1 A
  have hC : 0 < C := lt_max_of_lt_left zero_lt_one
  refine ⟨2*C,by positivity,fun σ hσ z hz ↦ ?_⟩
  by_cases hcut : 1 < σ * ‖z‖
  · rw [hs _ _ hcut, norm_zero]; positivity
  let r := 2 * ‖z‖
  have hr : 1 ≤ r := by
    have h2 : |z.2| ≤ ‖z‖ := norm_snd_le z
    unfold r
    linarith
  have hpos : 0 < r := zero_lt_one.trans_le hr
  let w := r⁻¹ • z
  have hw : w ∈ Metric.sphere (0:Plane) (1/2) := by
    rw [Metric.mem_sphere, dist_zero_right,show w = r⁻¹ • z from rfl,norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹), inv_mul_eq_div, div_eq_div_iff hpos.ne' (by norm_num : (2:ℝ) ≠ 0)]
    unfold r
    ring
  have ht' := ht (σ*r) hpos w
  rw [mul_div_cancel_right₀ _ hpos.ne', show r • w = z from smul_inv_smul₀ hpos.ne' z] at ht'
  have hh : ‖F (σ*r) w‖ ≤ C := (hA (σ*r,w)
    ⟨⟨by positivity,by unfold r; nlinarith⟩,hw⟩).trans (le_max_right _ _)
  have hg : 1 + z.1^2 ≤ 2 * r^2 := by
    have h1 := sq_le_sq.mpr ((show |z.1| ≤ ‖z‖ from norm_fst_le z).trans (le_abs_self _))
    unfold r at *
    nlinarith [norm_nonneg z]
  rw [ht',norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r ^ p)]
  refine (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hr hp) hh (norm_nonneg _) (by positivity)).trans ?_
  rw [Real.rpow_neg hpos.le, Real.rpow_two,inv_mul_eq_div,← div_eq_mul_inv,div_le_div_iff₀
    (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hg hC.le]

/-- The cutoff in this definition merely omits the singularity and a zero
tail. It has no effect in the entire region traversed by a displaced level. -/
def kernel (ρ : ℝ → ℝ) (α d : ℝ) : Plane → Matrix :=
  (region d).indicator (fun z ↦ fderiv ℝ (J ρ α d⁻¹) (-z))

theorem kernel_eq (hρ : HeatCutoff.Cutoff ρ C) (α : ℝ) (hd : 0 < d)
    {z : Plane} (hz : 17/20 ≤ |z.2|) :
    kernel ρ α d z = fderiv ℝ (J ρ α d⁻¹) (-z) := by
  by_cases h : z ∈ region d
  · exact indicator_of_mem h _
  have hfar : d < ‖z‖ := by
    have hn : z ∉ Metric.closedBall 0 (d+1) := fun hx ↦ h ⟨hx,hz⟩
    rw [mem_closedBall_zero_iff] at hn
    linarith
  have hh : J ρ α d⁻¹ =ᶠ[𝓝 (-z)] 0 :=
    Kernel.velocity_support _ _ (fun t ht ↦ hρ.support t ht.le) _ _
      (by rw [norm_neg,inv_mul_eq_div,lt_div_iff₀ hd,one_mul]; exact hfar)
  rw [kernel,indicator_of_notMem h,hh.fderiv_eq,fderiv_zero,Pi.zero_apply]

theorem kernel_integrable (hρ : HeatCutoff.Cutoff ρ C) (α : ℝ) (hd : 0 < d) :
    Integrable (kernel ρ α d) := by
  obtain ⟨_,_,hk⟩ := potential_cutoff (hρ.smooth.of_le (by simp)) hρ.support
    (coefficient α) α
  have hi := integrable_derivative (hk d hd)
  rw [kernel_eq_aux] at hi
  exact hi.integrable_indicator (compact_region d).measurableSet
where
  kernel_eq_aux : rotatedGradient (potential ρ (coefficient α) α d) = J ρ α d⁻¹ := by
    rw [LevelVelocity.kernel_eq]
    rfl

/-- Uniform horizontal decay of the Jacobian and its first spatial derivative.
This retains the actual finite-cutoff potential, including its transition annulus. -/
theorem uniform_kernel (hρ : HeatCutoff.Cutoff ρ C) (ha : 0 < α) :
    ∃ B : ℝ → ℝ, ∀ d : ℝ, 0 < d → Envelope (kernel ρ α d) B := by
  have vanish (σ : ℝ) (z : Plane) (hz : 1 < σ * ‖z‖) : J ρ α σ =ᶠ[𝓝 z] 0 :=
    Kernel.velocity_support _ _ (fun t ht ↦ hρ.support t ht.le) _ _ hz
  obtain ⟨K,hK,hb⟩ := envelope_of_scaling (-2-α) (by linarith)
    (fun σ ↦ fderiv ℝ (J ρ α σ))
    (fun σ z hz ↦ (partial_smooth (J_joint hρ α σ hz)).continuousAt)
    (fun σ z hz ↦ by rw [(vanish σ z hz).fderiv_eq,fderiv_zero, Pi.zero_apply])
    (fun σ _ hr ↦ Kernel.velocity_deriv_scale α (coefficient α) ρ σ hr)
  obtain ⟨L,hL,hl⟩ := envelope_of_scaling (-3-α) (by linarith)
    (fun σ ↦ fderiv ℝ (fderiv ℝ (J ρ α σ)))
    (fun σ z hz ↦ (partial_smooth (partial_smooth (J_joint hρ α σ hz))).continuousAt)
    (fun σ z hz ↦ by rw [((vanish σ z hz).fderiv (𝕜 := ℝ)).fderiv_eq,
      fderiv_zero, fderiv_zero, Pi.zero_apply])
    (fun σ _ hr ↦ J_scale₂ ρ α σ hr)
  let B := fun x : ℝ ↦ (K+L) * (1+x^2)⁻¹
  refine ⟨B,fun d hd ↦ ⟨?_,integrable_inv_one_add_sq.const_mul _,fun x ↦ by unfold B; positivity,
    ?_,?_⟩⟩
  · have hm := measurable_of_continuousOn_compl_singleton 0
      (f := fderiv ℝ (J ρ α d⁻¹)) (fun z hz ↦
        (jac_smooth hρ α d⁻¹ hz).continuousAt.continuousWithinAt)
    exact ((hm.comp measurable_neg).indicator (compact_region d).measurableSet).stronglyMeasurable
  · intro x y hy _
    rw [kernel_eq hρ α hd hy]
    have hh := hb d⁻¹ (by positivity) (-(x,y)) (by simpa using hy)
    simp only [Prod.fst_neg,neg_sq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL.le) (by positivity))
  · intro x y Y hy _ hY
    let s := Icc (y-1/32) (y+1/32)
    have hs (v : ℝ) (hv : v ∈ s) : 17/20 ≤ |v| := by
      have he : |v-y| ≤ 1/32 := abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩
      linarith [abs_sub_abs_le_abs_sub y v,abs_sub_comm v y]
    have hy' : y ∈ s := ⟨by linarith,by linarith⟩
    have hY' : Y ∈ s := ⟨by linarith [(abs_le.mp hY).1],by linarith [(abs_le.mp hY).2]⟩
    let F := fun v : ℝ ↦ fderiv ℝ (J ρ α d⁻¹) (-(x,v))
    let P := fun v : ℝ ↦ fderiv ℝ (fderiv ℝ (J ρ α d⁻¹)) (-(x,v)) (-(0,1))
    have hf (v : ℝ) (hv : v ∈ s) : HasDerivWithinAt F (P v) s v := by
      have hn : -(x,v) ≠ (0:Plane) := by
        intro he
        have hx := congrArg Prod.snd he
        simp at hx
        have h' := hs v hv
        rw [hx,abs_zero] at h'
        linarith
      have hf := (jac_smooth hρ α d⁻¹ hn).differentiableAt (by simp)
      exact (hf.hasFDerivAt.comp_hasDerivAt v
        ((hasDerivAt_const v x).prodMk (hasDerivAt_id' v)).neg).hasDerivWithinAt
    have hp (v : ℝ) (hv : v ∈ s) : ‖P v‖ ≤ B x := by
      have hh := hl d⁻¹ (by positivity) (-(x,v)) (by simpa using hs v hv)
      simp only [Prod.fst_neg,neg_sq] at hh
      unfold P
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_neg,show ‖((0,1):Plane)‖ = 1 by simp [Prod.norm_def],mul_one]
      exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (by positivity))
    rw [kernel_eq hρ α hd (hs Y hY'),kernel_eq hρ α hd (hs y hy')]
    exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hf hp hy' hY'

def background (p : ℝ → ℝ) (z : Plane) := LevelGraph.tail p z.2

def matrix (ρ : ℝ → ℝ) (α d : ℝ) (W : Plane → ℝ) : Matrix := fderiv ℝ (Kd ρ α d W) 0

theorem matrix_difference (hρ : HeatCutoff.Cutoff ρ C) (h1 : α < 1) (hd : 0 < d)
    {f b : Plane → ℝ} (hf : Continuous f) (hb : Continuous b)
    (hff : ∀ z, f z ∈ Icc (0:ℝ) 1) (hbb : ∀ z, b z ∈ Icc (0:ℝ) 1)
    (hi : ∀ z, |z.2| ≤ 17/20 → f z = 1 ∧ b z = 1) :
    matrix ρ α d f - matrix ρ α d b = ∫ z, (f z-b z) • kernel ρ α d z := by
  obtain ⟨_,_,hk⟩ := potential_cutoff (hρ.smooth.of_le (by simp)) hρ.support
    (coefficient α) α
  have he : rotatedGradient (Gd ρ α d) = J ρ α d⁻¹ := by
    rw [Gd,LevelVelocity.kernel_eq]
    rfl
  rw [matrix,matrix,Kd_matrix,Kd_matrix,Gd,
    gradient_split (hk d hd) h1 hf hb hff hbb hi, add_sub_cancel_left]
  rw [← integral_indicator (compact_region d).measurableSet]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [kernel,indicator]
  split
  · rw [← he]; rfl
  · simp

open LevelGraph (Admissible bands W)

variable {I : Set ℝ} {e t η : ℝ} {p lam : ℝ → ℝ} {Z : LevelGraph.Point → ℝ}

/-- Zero extension is used only to give a measurable representative on the
whole plane. All nonzero weights in the variation lie on the two bands. -/
def displacement (e t l : ℝ) (Z : LevelGraph.Point → ℝ) : Plane → ℝ :=
  (univ ×ˢ bands e).indicator (fun q ↦ Z ((t,l*q.1),q.2))

theorem displacement_measurable (A : Admissible e I p Z) (ht : t ∈ I) (l : ℝ) :
    Measurable (displacement e t l Z) := by
  let S := (univ : Set ℝ) ×ˢ bands e
  have hm : MeasurableSet S := MeasurableSet.univ.prod (measurableSet_Icc.union measurableSet_Icc)
  refine measurable_of_restrict_of_restrict_compl hm ?_ ?_
  · have hc : Continuous (fun q : S ↦ Z ((t,l*q.val.1),q.val.2)) :=
      A.smooth.continuousOn.comp_continuous (by fun_prop)
        (fun q ↦ ⟨⟨ht,trivial⟩,q.property.2⟩)
    convert hc.measurable using 1
    funext q
    exact indicator_of_mem q.property (fun q : Plane ↦ Z ((t,l*q.1),q.2))
  · have he : Sᶜ.domRestrict (displacement e t l Z) = fun _ ↦ (0:ℝ) := by
      funext q
      exact indicator_of_notMem q.property (fun q : Plane ↦ Z ((t,l*q.1),q.2))
    rw [he]
    exact measurable_const

theorem bands_p (A : Admissible e I p Z) : Bands p := by
  intro y hy
  have h : y ∈ bands e := by_contra fun hn ↦ hy (A.support_bands hn)
  rcases h with h|h
  · rw [abs_of_nonneg (by linarith [A.narrow,h.1])]
    constructor <;> linarith [A.narrow,h.1,h.2]
  · rw [abs_of_nonpos (by linarith [A.narrow,h.2])]
    constructor <;> linarith [A.narrow,h.1,h.2]

theorem at_slice (A : Admissible e I p Z) (t x v : ℝ) (lam : ℝ → ℝ) :
    slice (W p lam Z) t (x,v) =
      MovingJoin.profile p (fun y ↦ y + displacement e t (lam t) Z (x,y)) v := by
  rw [slice,LevelGraph.W_eq_profile]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ bands e
  · simp [displacement,indicator,hy]
  · simp [indicator,A.support_bands hy]

theorem slice_bounds (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    (ht : t ∈ I) (hl : ContDiffOn ℝ 1 lam I) (hp : ContDiff ℝ ∞ p)
    (hz : ∀ x, ∀ y ∈ bands e, Z ((t,-x),-y) = -Z ((t,x),y))
    (hpos : ∀ y ∈ LevelGraph.plus e, 0 ≤ p y)
    (hmass : (∫ y in LevelGraph.plus e, p y) = 1) :
    Continuous (slice (W p lam Z) t) ∧
      (∀ z, slice (W p lam Z) t z ∈ Icc (0:ℝ) 1) ∧
      (∀ z : Plane, |z.2| ≤ 17/20 → slice (W p lam Z) t z = 1) := by
  have hc := A.W_smooth hi 0 (lam := lam) (by simpa using hl) hp (by simpa using A.smooth)
  have H (z : Plane) := A.W_bounds (lam := lam) hi ht z.1 z.2 hz hpos hmass
  exact ⟨(slice_smooth (by simpa using hc) ht).continuous,fun z ↦ (H z).1,
    fun z h ↦ (H z).2.1 (by linarith)⟩

/-- The actual central derivative of the level solution has a quadratic
remainder with a constant independent of d, λ and the graph. -/
theorem st_vel_taylor (hρ : HeatCutoff.Cutoff ρ C) (h1 : α < 1) (hd : 0 < d)
    {B : ℝ → ℝ} (h : Envelope (kernel ρ α d) B)
    (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (hl : ContDiffOn ℝ 1 lam I) (hp : ContDiff ℝ ∞ p)
    (hz : ∀ x, ∀ y ∈ bands e, Z ((t,-x),-y) = -Z ((t,x),y))
    (hpos : ∀ y ∈ LevelGraph.plus e, 0 ≤ p y)
    (hmass : (∫ y in LevelGraph.plus e, p y) = 1)
    (hη : 0 ≤ η) (hu : η ≤ 1/32) (hb : ∀ x, ∀ y ∈ bands e, |Z ((t,x),y)| ≤ η) :
    ‖matrix ρ α d (slice (W p lam Z) t) - matrix ρ α d (background p) -
      variation (kernel ρ α d) p (displacement e t (lam t) Z)‖ ≤
      (∫ x, B x) * (∫ y, ‖p y‖) * η^2 := by
  have A₀ : Admissible e I p 0 := by
    refine ⟨A.positive,A.narrow,A.density,A.odd,A.support,contDiffOn_const,?_,?_⟩
    · intros; norm_num
    · intros; simp
  have he : slice (W p lam 0) t = background p := by
    funext z
    rw [slice,LevelGraph.W_eq_profile,MovingJoin.profile,background,LevelGraph.tail,
      ← integral_indicator measurableSet_Ioi]
    simp only [Pi.zero_apply,add_zero]
    rfl
  obtain ⟨hf,hff,hf'⟩ := slice_bounds A hi ht hl hp hz hpos hmass
  have hg := slice_bounds A₀ hi ht hl hp (by simp) hpos hmass
  rw [he] at hg
  obtain ⟨hg,hgg,hg'⟩ := hg
  rw [matrix_difference hρ h1 hd hf hg hff hgg (fun z hy ↦ ⟨hf' z hy,hg' z hy⟩)]
  refine taylor h A.integrable (bands_p A) (displacement_measurable A ht (lam t)) hη hu ?_
    (kernel_integrable hρ α hd) (F := fun z ↦ slice (W p lam Z) t z - background p z)
    (fun x v ↦ congrArg (· - LevelGraph.tail p v) (at_slice A t x v lam)) ?_
  · intro x y hy
    have hmem : y ∈ bands e := by_contra fun hn ↦ hy (A.support_bands hn)
    rw [displacement,indicator_of_mem (show (x,y) ∈ (univ : Set ℝ) ×ˢ bands e from ⟨trivial,hmem⟩)]
    exact hb _ _ hmem
  · refine (kernel_integrable hρ α hd).bdd_smul 1 (hf.sub hg).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs,Pi.sub_apply]
    exact abs_le.mpr ⟨by linarith [(hff z).1,(hgg z).2],by linarith [(hff z).2,(hgg z).1]⟩

end Kernel

section Horizontal

open HeatKernel (coefficient)

variable {ρ : ℝ → ℝ} {α C d y : ℝ}

def entry21 : Matrix →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ Plane (1,0))

theorem entry21_apply (A : Matrix) : entry21 A = (A (1,0)).2 := rfl

theorem entry21_bound (A : Matrix) : |entry21 A| ≤ ‖A‖ := by
  exact (norm_snd_le (A (1,0))).trans ((A.le_opNorm _).trans_eq (by simp [Prod.norm_def]))

/-- For any background independent of X, the entire first column vanishes. -/
theorem background_column (ρ : ℝ → ℝ) (α d : ℝ) (p : ℝ → ℝ) :
    matrix ρ α d (background p) (1,0) = 0 := by
  let U := Kd ρ α d (background p)
  change fderiv ℝ U 0 (1,0) = 0
  by_cases h : DifferentiableAt ℝ U 0
  · have he : (fun x : ℝ ↦ U (x,0)) = fun _ ↦ U 0 := by
      funext x
      simp only [U,Kd,Kernel.convolve,background,Prod.snd_sub,Prod.snd_zero]
    have ht := h.hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ ↦ (u,(0:ℝ))) (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ)))
    change HasDerivAt (fun x : ℝ ↦ U (x,0)) (fderiv ℝ U 0 (1,0)) 0 at ht
    rw [he] at ht
    exact ht.unique (hasDerivAt_const _ _)
  · simp [fderiv_zero_of_not_differentiableAt h]

private theorem parts₂ {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (l θ : ℝ) :
    (∫ x, deriv (deriv f) x * Real.cos (l*x+θ)) =
      -(l^2 * ∫ x, f x * Real.cos (l*x+θ)) := by
  have h₁ := KernelTailGeneral.parts hf hc l θ
  have hd : ContDiff ℝ ∞ (deriv f) := ContDiff.deriv' (by simpa using hf)
  have h₂ := KernelTailGeneral.parts hd hc.deriv l (θ-π/2)
  simp_rw [show ∀ x : ℝ, l*x+(θ-π/2-π/2) = l*x+θ-π by intro; ring,
    Real.cos_sub_pi,mul_neg,integral_neg,neg_neg] at h₂
  rw [← h₂,sq,mul_assoc,h₁,mul_neg,neg_neg]

private theorem test_wave {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : ∀ x, f (-x) = f x) (l : ℝ) (u : ℂ) :
    (∫ x, -(2 * (u * Complex.exp (Complex.I * ((l*x:ℝ) : ℂ))).re) * deriv (deriv f) x) =
      2*l^2 * (∫ x, Real.cos (l*x) * f x) * u.re := by
  have h₁ := parts₂ hf hc l 0
  simp only [add_zero] at h₁
  have h₂ := parts₂ hf hc l (-π/2)
  simp_rw [neg_div,← sub_eq_add_neg,Real.cos_sub_pi_div_two] at h₂
  have hz : (∫ x, f x * Real.sin (l*x)) = 0 := by
    have he := integral_neg_eq_self (fun x ↦ f x * Real.sin (l*x)) volume
    simp only [hs,mul_neg,Real.sin_neg,integral_neg] at he
    linarith
  rw [hz,mul_zero,neg_zero] at h₂
  have hd : ContDiff ℝ ∞ (deriv f) := ContDiff.deriv' (by simpa using hf)
  have hd' : ContDiff ℝ ∞ (deriv (deriv f)) := ContDiff.deriv' (by simpa using hd)
  have hi (g : ℝ → ℝ) (hg : Continuous g) : Integrable (fun x ↦ deriv (deriv f) x * g x) :=
    (hd'.continuous.mul hg).integrable_of_hasCompactSupport hc.deriv.deriv.mul_right
  have he (x : ℝ) :
      -(2 * (u * Complex.exp (Complex.I * ((l*x:ℝ) : ℂ))).re) * deriv (deriv f) x =
        (-2*u.re) * (deriv (deriv f) x * Real.cos (l*x)) +
        (2*u.im) * (deriv (deriv f) x * Real.sin (l*x)) := by
    simp only [Complex.mul_re,Complex.exp_re,Complex.exp_im,Complex.mul_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,zero_add,
      one_mul,Real.exp_zero]
    ring
  simp_rw [he]
  rw [integral_add ((hi (fun x ↦ Real.cos (l*x)) (by fun_prop)).const_mul _)
    ((hi (fun x ↦ Real.sin (l*x)) (by fun_prop)).const_mul _),integral_const_mul,
    integral_const_mul,h₁,h₂]
  simp_rw [mul_comm (Real.cos _)]
  ring

def row (ρ : ℝ → ℝ) (α d y x : ℝ) := Gd ρ α d (-(x,y))

theorem row_eq (hen : ∀ r, ρ (-r) = ρ r) (α d y x : ℝ) :
    row ρ α d y x = CauchyKernel.cutoff ρ d α (coefficient α) x y := by
  change Gd ρ α d (-x,-y) = _
  rw [Gd_eq]
  simp only [CauchyKernel.cutoff,neg_div,hen,CauchyKernel.potential,neg_sq]

theorem row_compact (hρ : HeatCutoff.Cutoff ρ C) (α y : ℝ) (hd : 0 < d) :
    HasCompactSupport (row ρ α d y) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -d) (b := d))
  intro x hx
  apply abs_le.mp
  by_contra! h
  have hfar : d < ‖-(x,y)‖ := by rw [norm_neg]; exact h.trans_le (norm_fst_le (x,y))
  exact hx (potential_vanish hρ.support hd (-(x,y)) hfar)

theorem row_smooth (hρ : HeatCutoff.Cutoff ρ C) (α d : ℝ) (hy : y ≠ 0) :
    ContDiff ℝ ∞ (row ρ α d y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hn : -(x,y) ≠ (0:Plane) := by simp [hy]
  have h := potential_joint hρ α d⁻¹ hn
  unfold row Gd
  rw [LevelVelocity.kernel_eq]
  exact h.comp x (g := Function.uncurry (Kernel.potential α (coefficient α) ρ))
    (f := fun v ↦ (d⁻¹,-(v,y))) (by fun_prop)

theorem row_deriv₂ (hρ : HeatCutoff.Cutoff ρ C) (α : ℝ) (hd : 0 < d)
    (hy : 17/20 ≤ |y|) (x : ℝ) :
    deriv (deriv (row ρ α d y)) x = entry21 (kernel ρ α d (x,y)) := by
  have hn (u : ℝ) : -(u,y) ≠ (0:Plane) := by
    have h : y ≠ 0 := abs_pos.mp (by linarith)
    simp [h]
  let F := Kernel.potential α (coefficient α) ρ d⁻¹
  have hh (u : ℝ) : DifferentiableAt ℝ F (-(u,y)) := by
    have h : ContDiffAt ℝ ∞ F (-(u,y)) :=
      (potential_joint hρ α d⁻¹ (hn u)).comp _ (contDiffAt_const.prodMk contDiffAt_id)
    exact h.differentiableAt (by simp)
  have hg (u : ℝ) := ((hasDerivAt_id' u).prodMk (hasDerivAt_const u y)).neg
  have he : deriv (row ρ α d y) = fun u ↦ -(J ρ α d⁻¹ (-(u,y))).2 := by
    funext u
    unfold row Gd
    rw [LevelVelocity.kernel_eq]
    have ht := ((hh u).hasFDerivAt.comp_hasDerivAt u (hg u)).deriv
    rw [map_neg] at ht
    exact ht
  rw [he,kernel_eq hρ α hd hy]
  have h := ((J_smooth hρ α d⁻¹ (hn x)).differentiableAt (by simp)).hasFDerivAt
  have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (h.comp_hasDerivAt (f := fun u ↦ -(u,y)) x (hg x))
  have ht := hs.neg.deriv
  rw [map_neg,map_neg,neg_neg] at ht
  exact ht

/-- Two integrations by parts against the physical first wave. The two
minus signs, from the seed and the cosine, cancel. -/
theorem horizontal (hρ : HeatCutoff.Cutoff ρ C) (hen : ∀ r, ρ (-r) = ρ r) (α l : ℝ)
    (hd : 0 < d) (hy : 17/20 ≤ |y|) (u : ℂ) :
    (∫ x, -(2 * (u * Complex.exp (Complex.I * ((l*x:ℝ) : ℂ))).re) *
      entry21 (kernel ρ α d (x,y))) =
      2*l^2 * TruncatedGeneral.finite ρ α d l y * u.re := by
  have he (x : ℝ) : row ρ α d y (-x) = row ρ α d y x := by
    simp only [row_eq hen,CauchyKernel.cutoff,CauchyKernel.potential,neg_div,hen,neg_sq]
  have h := test_wave (row_smooth hρ α d (abs_pos.mp (by linarith : 0 < |y|)))
    (row_compact hρ α y hd) he l u
  simp_rw [row_deriv₂ hρ α hd hy,row_eq hen] at h
  exact h

end Horizontal

section Uniform

open FrozenKernel TruncatedGeneral

/-- A compact interval of strictly positive frequencies suffices.
The constants do not depend on the choice of a center frequency in the
interval. In particular no rate-of-convergence hypothesis on λ is needed. -/
theorem finite_positive {α C a b : ℝ} {ρ : ℝ → ℝ} (hρ : HeatCutoff.Cutoff ρ C)
    (hw : TruncatedDrift.Window ρ) (hen : ∀ r, ρ (-r) = ρ r)
    (ha : 0 < α) (h1 : α < 1) (ha' : 0 < a) (hab : a ≤ b) :
    ∃ d₀ c M : ℝ, 8 ≤ d₀ ∧ 0 < c ∧ 0 < M ∧
      ∀ d l y, d₀ ≤ d → l ∈ Icc a b → |y| ≤ 2 →
        TruncatedGeneral.finite ρ α d l y ∈ Icc c M := by
  obtain ⟨K,hK,hk⟩ := Gdiff hw ha h1 0
  obtain ⟨L,hL,hl⟩ := gdiff hw hρ.smooth hen ha h1 1
  let m := G α b 2
  let A := L * a^(α-1) * a⁻¹
  have hm : 0 < m := G_pos h1 (ha'.trans_le hab) _
  have hA : 0 < A := by unfold A; positivity
  refine ⟨max 8 (2*(K+A)/m),m/2,G α a 0 + m/2,le_max_left _ _,by positivity,
    add_pos (G_pos h1 ha' _) (by positivity),?_⟩
  intro d l y hd h hv
  have hp := ha'.trans_le h.1
  have hd8 := (le_max_left _ _).trans hd
  have hd' : 0 < d := by linarith
  have htail := hk d l y hd8 (by linarith)
  rw [iteratedDeriv_zero,abs_of_pos hp] at htail
  have htail' : |TruncatedGeneral.finite ρ α d l y - G α l y - TruncatedGeneral.gamma ρ α d l +
      G α l 0| ≤ K * d⁻¹ := by
    refine htail.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ d)
      (by linarith : -1-α ≤ -1)
  have hmass := hl d l hd' hp.ne'
  rw [abs_of_pos hp,pow_one] at hmass
  have hmass' : |TruncatedGeneral.gamma ρ α d l - G α l 0| ≤ A * d⁻¹ := by
    refine hmass.trans ?_
    unfold A
    rw [mul_assoc _ a⁻¹,← mul_inv]
    have hx : (1+l*d)⁻¹ ≤ (a*d)⁻¹ := by
      have hh : a*d ≤ 1+l*d := by nlinarith [h.1]
      simpa only [one_div] using one_div_le_one_div_of_le (mul_pos ha' hd') hh
    have hh := Real.rpow_le_rpow_of_nonpos ha' h.1 (by linarith : α-1 ≤ 0)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hh hL.le) hx (by positivity) (by positivity)
  have hsmall : K*d⁻¹ + A*d⁻¹ ≤ m/2 := by
    have hh := (div_le_iff₀ hm).mp ((le_max_right _ _).trans hd)
    rw [← add_mul,← div_eq_mul_inv,div_le_iff₀ hd']
    nlinarith
  have hv' := G_antitoneOn ha h1 hp.le
  have hlo : m ≤ G α l y := by
    rw [← G_abs α l y]
    have hz : G α b 2 ≤ G α l 2 :=
      (G_frequency_strictAntiOn h1 2).antitoneOn
        (show l ∈ Ioi 0 from hp) (show b ∈ Ioi 0 from ha'.trans_le hab) h.2
    exact hz.trans (hv' (show |y| ∈ Ici 0 from abs_nonneg y)
      (show (2:ℝ) ∈ Ici 0 from by norm_num) hv)
  have hhi : G α l y ≤ G α a 0 := by
    rw [← G_abs α l y]
    have hz : G α l 0 ≤ G α a 0 :=
      (G_frequency_strictAntiOn h1 0).antitoneOn
        (show a ∈ Ioi 0 from ha') (show l ∈ Ioi 0 from hp) h.1
    exact (hv' (show (0:ℝ) ∈ Ici 0 by simp)
      (show |y| ∈ Ici 0 from abs_nonneg y) (abs_nonneg y)).trans hz
  constructor <;> linarith [(abs_le.mp htail').1,(abs_le.mp htail').2,
    (abs_le.mp hmass').1,(abs_le.mp hmass').2]

end Uniform


section Leading

open Weighted (Front both plus p μ)
open GraphEnergy (toFun)
open WaveResolvent (Space)
open scoped GraphFront

variable {ρ : ℝ → ℝ} {α C d : ℝ} {F : Front} {v : Space F 0}

theorem mem_both {y : ℝ} (hy : p F y ≠ 0) : y ∈ both F := by
  by_contra h
  exact hy (by simp [p,GraphFront.phi_out F h])

theorem front_bands (he : F.ε ≤ 1/10) : Bands (p F) := by
  intro y hy
  rcases mem_both hy with hy|hy
  · rw [abs_of_nonneg (by linarith [hy.1])]
    constructor <;> linarith [hy.1,hy.2]
  · change -y ∈ plus F at hy
    rw [abs_of_nonpos (by linarith [hy.1])]
    constructor <;> linarith [hy.1,hy.2]

theorem front_integrable (F : Front) : Integrable (p F) :=
  (integrableOn_iff_integrable_of_support_subset
    (show Function.support (p F) ⊆ both F from fun _ hy ↦ mem_both hy)).mp
      ((smooth_p F).continuous.continuousOn.integrableOn_compact (GraphFront.both_compact F))

def leading (F : Front) (v : Space F 0) (l : ℝ) (z : Plane) :=
  WavePhase.first F v (l*z.1) z.2

theorem leading_measurable (v : Space F 0) (l : ℝ) : Measurable (leading F v l) := by
  unfold leading WavePhase.first
  have hm := GraphEnergy.measurable_toFun F 0 v
  fun_prop

theorem value_bound (hn : ‖v‖ = 1) {y : ℝ} (hy : y ∈ both F) : ‖toFun F 0 v y‖ ≤ 1 := by
  rw [toFun,Compactness.rep_of_mem _ hy,← hn]
  exact VerticalJet.norm_coordCLM_le _ _ _ ⟨y,hy⟩ _

theorem leading_bound (hn : ‖v‖ = 1) (l x y : ℝ) (hy : p F y ≠ 0) :
    |leading F v l (x,y)| ≤ 2 := by
  rw [leading,WavePhase.first,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [norm_mul,Complex.norm_exp]
  simpa using mul_le_mul_of_nonneg_left (value_bound hn (mem_both hy)) (by norm_num : (0:ℝ) ≤ 2)

/-- The full signed density of the first variation. -/
def weight (ρ : ℝ → ℝ) (α d l : ℝ) (F : Front) (v : Space F 0) (y : ℝ) :=
  p F y * (2*l^2 * TruncatedGeneral.finite ρ α d l y * (toFun F 0 v y).re)

/-- Formula over the positive branch in terms of the normalized graph. -/
def beta (ρ : ℝ → ℝ) (α d l : ℝ) (F : Front) (v : Space F 0) :=
  2 * ∫ y, weight ρ α d l F v y ∂μ F

theorem weight_formula (hρ : HeatCutoff.Cutoff ρ C) (hen : ∀ r, ρ (-r) = ρ r)
    (ha : 0 < α) (hd : 0 < d) (he : F.ε ≤ 1/10) (hn : ‖v‖ = 1) (l : ℝ) :
    Integrable (weight ρ α d l F v) ∧
    entry21 (variation (kernel ρ α d) (p F) (leading F v l)) =
      ∫ y, weight ρ α d l F v y := by
  obtain ⟨B,h⟩ := uniform_kernel hρ ha
  let H := fun z : Plane ↦ (p F z.2 * leading F v l z) • kernel ρ α d z
  have hi : Integrable H := (variation_bound (h d hd) (front_integrable F) (front_bands he)
    (leading_measurable v l) (leading_bound hn l) (by norm_num)).1
  have hi' : Integrable (fun z : Plane ↦ entry21 (H z)) (volume.prod volume) :=
    entry21.integrable_comp hi
  have heq (y : ℝ) : (∫ x, entry21 (H (x,y))) = weight ρ α d l F v y := by
    simp only [H, map_smul, smul_eq_mul, weight,mul_assoc (p F y),integral_const_mul]
    by_cases hy : p F y = 0
    · simp [hy]
    exact congrArg (p F y * ·) (horizontal hρ hen α l hd
      (by linarith [(front_bands he y hy).1] : 17/20 ≤ |y|) (toFun F 0 v y))
  constructor
  · exact hi'.integral_prod_right.congr (.of_forall heq)
  · change entry21 (∫ z, H z) = _
    rw [← entry21.integral_comp_comm hi,Measure.volume_eq_prod,integral_prod_symm _ hi']
    exact integral_congr_ae (.of_forall heq)

theorem st_vel_first (hρ : HeatCutoff.Cutoff ρ C) (hen : ∀ r, ρ (-r) = ρ r)
    (ha : 0 < α) (hd : 0 < d) (he : F.ε ≤ 1/10)
    (hn : ‖v‖ = 1) (hv : WavePhase.Symmetric F v) (l r : ℝ) :
    entry21 (variation (kernel ρ α d) (p F) (fun z ↦ r * leading F v l z)) =
      r * beta ρ α d l F v := by
  obtain ⟨hi,hf⟩ := weight_formula hρ hen ha hd he hn l
  rw [variation_smul,map_smul,smul_eq_mul,hf]
  have heq : (∫ y, weight ρ α d l F v y) = ∫ y, weight ρ α d l F v y ∂Weighted.ν F :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ by
      simp [weight,p,GraphFront.phi_out F hy])).symm
  have hiν : Integrable (weight ρ α d l F v) (Weighted.ν F) := hi.integrableOn
  rw [Weighted.measure_split] at hiν
  rw [heq,Weighted.measure_split,integral_add_measure hiν.left_of_add_measure
    hiν.right_of_add_measure,measurableEmbedding_neg.integral_map,beta,two_mul]
  have hr : (∫ y, weight ρ α d l F v (-y) ∂μ F) = ∫ y, weight ρ α d l F v y ∂μ F := by
    apply integral_congr_ae
    filter_upwards [Weighted.ae_plus F] with y hy
    simp only [weight,Weighted.p_odd,TruncatedGeneral.finite_even hen,hv y (Or.inl hy),
      Complex.neg_re,Complex.conj_re]
    ring
  rw [hr]


theorem beta_bounds (hρ : HeatCutoff.Cutoff ρ C) (hen : ∀ r, ρ (-r) = ρ r)
    (ha : 0 < α) (hd : 0 < d) (he : F.ε ≤ 1/10) (hn : ‖v‖ = 1)
    {a b l c M k : ℝ} (ha' : 0 < a) (hl : l ∈ Icc a b) (hc : 0 < c)
    (hk : 0 < k) (hv : ∀ y ∈ plus F, k ≤ (toFun F 0 v y).re)
    (hg : ∀ y, |y| ≤ 2 → TruncatedGeneral.finite ρ α d l y ∈ Icc c M) :
    beta ρ α d l F v ∈ Icc (4*a^2*c*k) (4*b^2*M) := by
  have hi : Integrable (weight ρ α d l F v) (μ F) :=
    (weight_formula hρ hen ha hd he hn l).1.integrableOn
  have hm : Integrable (p F) (μ F) := (front_integrable F).integrableOn
  have hp : (∫ y, p F y ∂μ F) = 1 := mass_p F
  have h : ∀ᵐ y ∂μ F, p F y * (2*a^2*c*k) ≤ weight ρ α d l F v y ∧
      weight ρ α d l F v y ≤ p F y * (2*b^2*M) := by
    filter_upwards [Weighted.ae_plus F] with y hy
    have hyy : 0 < y := (Weighted.left_pos F).trans_le hy.1
    have hh := hg y (by rw [abs_of_pos hyy]; linarith [hy.2])
    have hpy : 0 ≤ p F y := by rw [positive_p F y hy]; positivity
    have hp' := hv y hy
    have hvg : (toFun F 0 v y).re ≤ 1 :=
      (Complex.re_le_norm _).trans (value_bound hn (Or.inl hy))
    have hh' := hc.trans_le hh.1
    have hl' := ha'.trans_le hl.1
    unfold weight
    constructor
    · apply mul_le_mul_of_nonneg_left _ hpy
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ha'.le hl.1 2) (by norm_num)) hh.1 hc.le (by positivity))
          hp' hk.le (by positivity)
    · apply mul_le_mul_of_nonneg_left _ hpy
      exact (mul_le_of_le_one_right (by positivity) hvg).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl'.le hl.2 2)
          (by norm_num)) hh.2 hh'.le (by positivity))
  have hlo := integral_mono_ae (hm.mul_const _) hi (h.mono fun _ hy ↦ hy.1)
  have hhi := integral_mono_ae hi (hm.mul_const _) (h.mono fun _ hy ↦ hy.2)
  rw [integral_mul_const,hp] at hlo hhi
  unfold beta
  constructor <;> linarith

open WeightedBlock (Data)
open Weighted (H)
open ModeSmooth (Representatives)
open ModeGraph (graph GraphBounds)
open ModeScale (amp Sizes)

variable {P : Data} {w : H F × H F} {τ N δ A B M R : ℝ}

/-- Normalization by the C⁰ norm fixes the sign of the physical seed.
In particular a choice of unspecified eigenline phase would be insufficient. -/
def Normalized (F : Front) (P : Data) (w : H F × H F) (τ R : ℝ) (v : Space F 0) : Prop :=
  ‖v‖ = 1 ∧ 0 < R ∧ ∀ y ∈ both F, toFun F 0 v y = graph F P w τ τ y / (R:ℂ)


/-- This is the seed used *both* by the selected evolution and by the
nonlinear recurrence. Its normalization does not require any phase choice
after solving the evolution. -/
theorem normalized_seed {α f K G : ℝ} {ha : 0 < α} {h1 : α < 1}
    (g : WaveCone.Frozen F ha h1 f τ K G w) :
    Normalized F (Dispersion.input ha h1 le_rfl f) w τ (WaveAssembly.normal g)
      (WaveAssembly.seed g 0) := by
  have h := WaveOrientation.normal_pos g
  refine ⟨WaveAssembly.seed_norm g h,h,?_⟩
  intro y hy
  let r := Dispersion.regime ha h1 (le_refl 0) f
  let u := GraphTerminal.modeJet F 0 r g.pos g.eigen τ
  have he : toFun F 0 u y = graph F (Dispersion.input ha h1 le_rfl f) w τ τ y := by
    unfold u
    rw [GraphTerminal.modeJet_apply F 0 r g.pos g.eigen τ hy]
    unfold Dispersion.input
    rcases hy with hy|hy
    · have hz : 0 < y := (Weighted.left_pos F).trans_le hy.1
      rw [abs_of_pos hz,Real.sign_of_pos hz,Complex.ofReal_one,one_mul]
      rw [graph,ite_eq_left hz,ModeGraph.rightGraph]
    · change -y ∈ plus F at hy
      have hz : y < 0 := neg_pos.mp ((Weighted.left_pos F).trans_le hy.1)
      rw [abs_of_neg hz,Real.sign_of_neg hz,Complex.ofReal_neg,Complex.ofReal_one,
        neg_one_mul,graph,ite_eq_right hz.not_gt,ModeGraph.leftGraph]
      rw [sub_eq_neg_add]
  change toFun F 0 ((WaveAssembly.normal g)⁻¹ • u) y = _
  rw [← he,RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_inv,div_eq_inv_mul]
  simp only [toFun,map_smul,VerticalJet.rep_smul,Pi.smul_apply,smul_eq_mul]

theorem normalized_exists (hr : Representatives F P τ w N δ) :
    ∃ (R : ℝ) (v : Space F 0), Normalized F P w τ R v := by
  let g : C(both F,ℂ) := ⟨fun y ↦ graph F P w τ τ y,
    continuousOn_iff_continuous_domRestrict.mp
      (fun x hx ↦ (ModeGraph.smooth_graph F P w hr τ x hx).continuousAt.continuousWithinAt)⟩
  let u := VerticalJet.ofPieces (both F) 0 (fun _ ↦ g) (fun i ↦ Fin.elim0 i)
  have he (y : ℝ) (hy : y ∈ both F) : toFun F 0 u y = graph F P w τ τ y := by
    rw [toFun,Compactness.rep_of_mem _ hy]
    rfl
  have h1 : (1:ℝ) ∈ plus F := ⟨by linarith [F.small.1],by linarith [F.small.1]⟩
  have hu : 0 < ‖u‖ := by
    have hp := hr.positive 1 h1
    have hl : (toFun F 0 u 1).re = ModeSmooth.first F P τ w 1 := by
      rw [he 1 (Or.inl h1)]
      simp [graph,ModeGraph.rightGraph]
    have h' : ‖toFun F 0 u 1‖ ≤ ‖u‖ := by
      rw [toFun,Compactness.rep_of_mem _ (Or.inl h1 : (1:ℝ) ∈ both F)]
      exact VerticalJet.norm_coordCLM_le (both F) 0 0 ⟨1,Or.inl h1⟩ u
    exact (show 0 < (toFun F 0 u 1).re by rw [hl]; exact hp).trans_le
      ((Complex.re_le_norm _).trans h')
  refine ⟨‖u‖,(‖u‖:ℂ)⁻¹ • u,?_,hu,?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hu.le,inv_mul_cancel₀ hu.ne']
  · intro y hy
    rw [← he y hy,toFun,toFun,Compactness.rep_of_mem _ hy,Compactness.rep_of_mem _ hy,
      map_smul,smul_apply,smul_eq_mul,div_eq_inv_mul]

theorem Normalized.symm (hn : Normalized F P w τ R v) : WavePhase.Symmetric F v := by
  intro y hy
  have hn' : -y ∈ both F := by
    rcases hy with hy|hy
    · exact Or.inr (by simpa using (show - -y ∈ plus F by simpa using hy))
    · exact Or.inl hy
  rw [hn.2.2 y hy,hn.2.2 (-y) hn']
  have hs : y ≠ 0 := by
    rcases hy with hy|hy
    · exact ((Weighted.left_pos F).trans_le hy.1).ne'
    · change -y ∈ plus F at hy
      exact neg_ne_zero.mp ((Weighted.left_pos F).trans_le hy.1).ne'
  rcases lt_or_gt_of_ne hs with hy'|hy'
  · simp [graph,hy'.not_gt,neg_pos.mpr hy',ModeGraph.rightGraph,ModeGraph.leftGraph,
      map_div₀]; ring
  · simp [graph,hy',not_lt_of_ge (neg_nonpos.mpr hy'.le),ModeGraph.rightGraph,
      ModeGraph.leftGraph,map_div₀]; ring

theorem Normalized.real (hn : Normalized F P w τ R v) (y : ℝ) (hy : y ∈ plus F) :
    (toFun F 0 v y).re = ModeSmooth.first F P τ w y / R := by
  rw [hn.2.2 y (Or.inl hy),Complex.div_ofReal_re]
  simp [graph,(Weighted.left_pos F).trans_le hy.1, ModeGraph.rightGraph]

theorem Normalized.denominator (hn : Normalized F P w τ R v)
    (hb : GraphBounds F P w τ τ A B M 0) :
    R ≤ M*A*B / P.κ * ‖w.1‖ := by
  let S := M*A*B / P.κ * ‖w.1‖
  have hu (y : ℝ) (hy : y ∈ both F) : ‖graph F P w τ τ y‖ ≤ S := by
    simpa only [iteratedDerivWithin_zero] using ((hb.jets 0 le_rfl y hy).trans hb.energy).trans hb.frequency
  have hmem : 1 ∈ both F := Or.inl ⟨by linarith [F.small.1],by linarith [F.small.1]⟩
  have hs : 0 ≤ S := (norm_nonneg _).trans (hu 1 hmem)
  have h : ‖v‖ ≤ S / R := by
    rw [VerticalJet.norm_eq_sum,Fin.sum_univ_one, ContinuousMap.norm_le _ (div_nonneg hs hn.2.1.le)]
    intro y
    have h' := hn.2.2 y y.property
    rw [toFun,Compactness.rep_of_mem _ y.property] at h'
    rw [h',norm_div,Complex.norm_real,Real.norm_of_nonneg hn.2.1.le]
    exact div_le_div_of_nonneg_right (hu y y.property) hn.2.1.le
  rw [hn.1,le_div_iff₀ hn.2.1,one_mul] at h
  exact h

/-- A quantitative lower bound on the normalized real part, supplied by
the spectral estimates at order zero, uniform on P.κ ≥ a. -/
theorem Normalized.lower (hn : Normalized F P w τ R v)
    (hr : Representatives F P τ w N δ) (hb : GraphBounds F P w τ τ A B M 0)
    {c C k ε : ℝ} (hs : Sizes F P w c C k ε)
    (hA : 0 < A) (hB : 0 < B) (hM : 0 < M) {a : ℝ} (ha : 0 < a) (hk : a ≤ P.κ)
    (y : ℝ) (hy : y ∈ plus F) :
    a / (4*(M*A*B)) ≤ (toFun F 0 v y).re := by
  rw [hn.real y hy,le_div_iff₀ hn.2.1]
  have hN := (hn.denominator hb).trans (mul_le_mul
    (div_le_div_of_nonneg_left (by positivity) ha hk) hs.width.2 (norm_nonneg _) (by positivity))
  have hlow : amp F w.1 / 2 ≤ ModeSmooth.first F P τ w y := by
    linarith [(abs_le.mp (hr.close y hy)).1,hr.small]
  refine (mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ a / (4*(M*A*B)))).trans ?_
  refine le_trans (b := amp F w.1 / 2) ?_ hlow
  exact le_of_eq (by field_simp; ring)


/-- The normalized integral is the original formula with ξ in L²(E₊),
without assigning a trace to that equivalence class. -/
theorem beta_formula (hn : Normalized F P w τ R v)
    (hr : Representatives F P τ w N δ) (ρ : ℝ → ℝ) (α d l : ℝ) :
    beta ρ α d l F v =
      2*l^2 * (2 * ∫ y, TruncatedGeneral.finite ρ α d l y * F.φ y * (w.1 y).re ∂μ F) / R := by
  rw [beta,← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_div]
  apply integral_congr_ae
  filter_upwards [Weighted.ae_plus F,hr.represents₁] with y hy hr'
  simp only [weight,hn.real y hy,hr',Complex.ofReal_re,positive_p F y hy]
  ring

/-- The lower bound for β₁ is uniform over the whole admissible range of
frequencies, for every sufficiently large physical cutoff. -/
theorem beta_uniform (hρ : HeatCutoff.Cutoff ρ C) (hw : TruncatedDrift.Window ρ)
    (hen : ∀ r, ρ (-r) = ρ r) (ha : 0 < α) (h1 : α < 1)
    {a b : ℝ} (ha' : 0 < a) (hab : a ≤ b)
    (hA : 0 < A) (hB : 0 < B) (hM : 0 < M) :
    ∃ d₀ c K : ℝ, 8 ≤ d₀ ∧ 0 < c ∧ 0 < K ∧
      ∀ {F : Front} {P : Data} {w : H F × H F} {v : Space F 0} {τ N δ R : ℝ},
      F.ε ≤ 1/10 → a ≤ P.κ → Normalized F P w τ R v →
      Representatives F P τ w N δ → GraphBounds F P w τ τ A B M 0 →
      ∀ {c' C' k ε : ℝ}, Sizes F P w c' C' k ε →
      ∀ d l, d₀ ≤ d → l ∈ Icc a b → beta ρ α d l F v ∈ Icc c K := by
  obtain ⟨d₀,c,K,hd,hc,hK,hg⟩ := finite_positive hρ hw hen ha h1 ha' hab
  have hb := ha'.trans_le hab
  refine ⟨d₀,4*a^2*c*(a/(4*(M*A*B))),4*b^2*K,hd,by positivity,by positivity,?_⟩
  intro F P w v τ N δ R he hk hn hr hjet c' C' k ε hs d l hd' hl
  exact beta_bounds hρ hen ha (by linarith) he hn.1 ha' hl hc (by positivity)
    (hn.lower hr hjet hs hA hB hM ha' hk) (fun y ↦ hg d l y hd' hl)


/-- Uniform positivity for the actual oriented seed. The small front
thickness is fixed before choosing the compact frequency window or the
strip parameters. Both applications of §2 use the very same real pair. -/
theorem beta_physical (hρ : HeatCutoff.Cutoff ρ C) (hw : TruncatedDrift.Window ρ)
    (hen : ∀ r, ρ (-r) = ρ r) (ha : 0 < α) (h1 : α < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Front, F.ε ≤ ε → ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ d₀ c K : ℝ, 8 ≤ d₀ ∧ 0 < c ∧ 0 < K ∧
        ∀ f τ k G w, ∀ g : WaveCone.Frozen F ha h1 f τ k G w,
          a ≤ f → WeightedBlock.m F (Dispersion.input ha h1 le_rfl f) < 0 →
          ∀ d l, d₀ ≤ d → l ∈ Icc a b →
            beta ρ α d l F (WaveAssembly.seed g 0) ∈ Icc c K := by
  obtain ⟨_,_,A,B,_,ε,_,_,hA,hB,_,hε,_,hjets⟩ := ModeGraph.uniform ha h1
  obtain ⟨_,_,_,_,_,η,_,_,_,_,_,hη,_,hmodes⟩ := ModeSmooth.physical_representatives ha h1
  refine ⟨min (1/10) (min ε η),by positivity,?_⟩
  intro F hF a b ha' hab
  obtain ⟨hthin,hF'⟩ := le_min_iff.mp hF
  obtain ⟨hε',hη'⟩ := le_min_iff.mp hF'
  obtain ⟨M,hM,hgraph⟩ := hjets F hε'
  obtain ⟨d₀,c,K,hd,hc,hK,h⟩ := beta_uniform hρ hw hen ha h1 ha' hab hA hB (hM 0)
  refine ⟨d₀,c,K,hd,hc,hK,?_⟩
  intro f τ k G w g hf hm
  let r := Dispersion.regime ha h1 (le_refl 0) f
  have hκ : a ≤ (Dispersion.input ha h1 le_rfl f).κ := by
    change a ≤ if 0 < f then f else 1
    rwa [ite_eq_left (ha'.trans_le hf)]
  obtain ⟨u,hu,hj⟩ := hgraph r rfl hm
  obtain ⟨q,hq⟩ := hu.mode.exists
  have hτ := (WaveOrientation.same_branch hu hq g.pos g.eigen).1
  subst u
  obtain ⟨hr,hj⟩ := hj w g.eigen
  have hbound := (hj τ (Or.inl rfl)).2 0
  obtain ⟨u,hu,hs⟩ := hmodes F hη' r rfl hm
  obtain ⟨q,hq⟩ := hu.mode.exists
  have hτ := (WaveOrientation.same_branch hu hq g.pos g.eigen).1
  subst u
  exact h hthin hκ (normalized_seed g) hr hbound (hs w g.eigen).1.sizes

open LevelGraph (Admissible bands W)

/-- Direct interface to (S4). Take δ = C(L⁻⁷⁵r + ε*²) from the approximation
by the first wave. The bound and the error hold for the same Jacobian. -/
theorem st_vel_error (hρ : HeatCutoff.Cutoff ρ C) (hen : ∀ r, ρ (-r) = ρ r)
    (ha : 0 < α) (h1 : α < 1) (hd : 0 < d) (hn : ‖v‖ = 1) (hv : WavePhase.Symmetric F v)
    {B : ℝ → ℝ} (h : Envelope (kernel ρ α d) B)
    {I : Set ℝ} {t η r : ℝ} {lam : ℝ → ℝ} {Z : LevelGraph.Point → ℝ}
    (H : Admissible F.ε I (p F) Z) (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (hl : ContDiffOn ℝ 1 lam I)
    (hz : ∀ x, ∀ y ∈ bands F.ε, Z ((t,-x),-y) = -Z ((t,x),y))
    (hη : 0 ≤ η) (hu : η ≤ 1/32) (hb : ∀ x, ∀ y ∈ bands F.ε, |Z ((t,x),y)| ≤ η)
    (hδ : 0 ≤ δ)
    (hr : ∀ x, ∀ y ∈ bands F.ε, |Z ((t,x),y) - r * WavePhase.first F v x y| ≤ δ) :
    let A := matrix ρ α d (slice (W (p F) lam Z) t)
    let L := (∫ x, B x) * ∫ y, ‖p F y‖
    ‖A - matrix ρ α d (background (p F))‖ ≤ L * (η + η^2) ∧
    |entry21 A - r * beta ρ α d (lam t) F v| ≤ L * (δ + η^2) := by
  intro A L
  let D := kernel ρ α d
  let Z' := displacement F.ε t (lam t) Z
  let V := fun z ↦ r * leading F v (lam t) z
  let U := matrix ρ α d (background (p F))
  have htay : ‖A - U - variation D (p F) Z'‖ ≤ L * η^2 :=
    st_vel_taylor hρ h1 hd h H hi ht hl (smooth_p F) hz
      (fun y hy ↦ by rw [positive_p F y hy]; positivity) (mass_p F) hη hu hb
  have hZ (x y : ℝ) (hy : p F y ≠ 0) :
      |Z' (x,y)| ≤ η ∧ |Z' (x,y) - V (x,y)| ≤ δ := by
    have hm := mem_both hy
    rw [both_eq] at hm
    unfold Z'
    rw [displacement,indicator_of_mem (show (x,y) ∈ (univ : Set ℝ) ×ˢ bands F.ε from ⟨trivial,hm⟩)]
    exact ⟨hb _ _ hm,hr _ _ hm⟩
  have hm := displacement_measurable H ht (lam t)
  have hb' := fun x y hy ↦ (hZ x y hy).1
  have hlin : ‖variation D (p F) Z'‖ ≤ L*η :=
    (variation_bound h H.integrable (front_bands H.narrow) hm hb' hη).2
  have hsub : ‖variation D (p F) Z' - variation D (p F) V‖ ≤ L*δ :=
    variation_sub h H.integrable (front_bands H.narrow) hm
      (measurable_const.mul (leading_measurable v (lam t))) hη hδ hb'
      (fun x y hy ↦ (hZ x y hy).2)
  constructor
  · have hs := norm_add_le (A-U-variation D (p F) Z') (variation D (p F) Z')
    rw [sub_add_cancel] at hs
    exact hs.trans ((add_le_add htay hlin).trans_eq (by ring))
  · have hh : ‖A-U-variation D (p F) V‖ ≤ L*(δ+η^2) := by
      have he := norm_add_le (A-U-variation D (p F) Z')
        (variation D (p F) Z'-variation D (p F) V)
      rw [sub_add_sub_cancel] at he
      exact he.trans ((add_le_add htay hsub).trans_eq (by ring))
    have he := (entry21_bound _).trans hh
    have he' : entry21 U = 0 := by
      rw [entry21_apply,show U (1,0) = 0 from background_column _ _ _ _]; rfl
    have hf : entry21 (variation D (p F) V) = r * beta ρ α d (lam t) F v :=
      st_vel_first hρ hen ha hd H.narrow hn hv _ _
    rw [map_sub,map_sub,he',sub_zero,hf] at he
    exact he

end Leading


/-- Operator-norm form of the two matrix estimates implies the common
entry interface for both strips. The scalar smallness conditions below
permit either a residual floor E=L⁻⁴⁰⁰ or E=0 on the periodic first strip. -/
theorem entries {A U : Matrix} {b β c M r η δ L E R : ℝ}
    (hbase : U (1,0) = 0) (hshear : (U (0,1)).1 = b)
    (hclose : ‖A-U‖ ≤ L * (η + η^2))
    (herr : |entry21 A - r * β| ≤ L * (δ + η^2))
    (hp : β ∈ Icc c M) (hr : 0 ≤ r)
    (hb : L*(η+η^2) ≤ b/2) (hR : L*(η+η^2) ≤ R*r + E)
    (he : L*(δ+η^2) ≤ c/2*r + E) :
    FirstScale.entryBounds (min (b/2) (c/2)) (max (2*b) (max R (M+c/2))) r E
      (A (0,1)).1 (A (1,0)).1 (A (1,0)).2 := by
  have h₁ : |(A (1,0)).1| ≤ L*(η+η^2) := by
    have h := ((norm_fst_le ((A-U) (1,0))).trans ((A-U).le_opNorm _))
    have hh : ‖((A (1,0) - U (1,0)).1)‖ ≤ L*(η+η^2) := h.trans
      (by rw [show ‖((1,0):Plane)‖ = 1 by simp [Prod.norm_def],mul_one]; exact hclose)
    rw [hbase,sub_zero,Real.norm_eq_abs] at hh
    exact hh
  have h₂ : |(A (0,1)).1 - b| ≤ b/2 := by
    have h := ((norm_fst_le ((A-U) (0,1))).trans ((A-U).le_opNorm _))
    have hh : ‖((A (0,1) - U (0,1)).1)‖ ≤ b/2 := h.trans
      (by rw [show ‖((0,1):Plane)‖ = 1 by simp [Prod.norm_def],mul_one]; exact hclose.trans hb)
    rw [Prod.fst_sub,hshear,Real.norm_eq_abs] at hh
    exact hh
  have h₃ := abs_le.mp (herr.trans he)
  rw [entry21_apply] at h₃
  refine ⟨(min_le_left _ _).trans (by linarith [(abs_le.mp h₂).1]),
    le_trans (by linarith [(abs_le.mp h₂).2,abs_nonneg ((A (0,1)).1-b)]) (le_max_left _ _),
    h₁.trans (hR.trans (add_le_add
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hr) le_rfl)),
    (sub_le_sub (mul_le_mul_of_nonneg_right (min_le_right _ _) hr) le_rfl).trans ?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hp.1 hr,h₃.1]
  · refine le_trans (b := (M+c/2)*r+E) ?_
      (add_le_add (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
        (le_max_right _ _)) hr) le_rfl)
    nlinarith [mul_le_mul_of_nonneg_right hp.2 hr,h₃.2]



section Time

variable {ρ : ℝ → ℝ} {α C : ℝ}

def slab : Set Plane := univ ×ˢ Icc (-3:ℝ) 3

def majorant (α : ℝ) : Plane → ℝ := slab.indicator (Multilinear.majorant α)

theorem majorant_integrable (ha : 0 < α) (h1 : α < 1) :
    Integrable (majorant α) := by
  refine (integrable_indicator_iff (show MeasurableSet slab from
    MeasurableSet.univ.prod measurableSet_Icc)).mpr ?_
  rw [IntegrableOn,Measure.volume_eq_prod,slab,← Measure.prod_restrict,Measure.restrict_univ]
  exact Multilinear.majorant_integrable ha h1

/-- The factor 1+|X| from transport loses one power of kernel decay.
The remaining power is integrable at horizontal infinity since α > 0. -/
theorem weighted_bound (hρ : HeatCutoff.Cutoff ρ C) (ha : 0 < α) :
    ∃ K > (0:ℝ), ∀ d, 0 < d → ∀ z : Plane, |z.2| ≤ 23/20 →
      (1 + |z.1|) * ‖kernel ρ α d z‖ ≤ K * majorant α z := by
  obtain ⟨K,hK,h⟩ := Kernel.velocity_bounds α (HeatKernel.coefficient α)
    (hρ.smooth.of_le (by simp)) (fun x hx ↦ hρ.support x hx.le)
  refine ⟨3*K,by positivity,?_⟩
  intro d hd z hz
  have hmem : z ∈ slab :=
    ⟨trivial,⟨by linarith [(abs_le.mp hz).1],by linarith [(abs_le.mp hz).2]⟩⟩
  rw [majorant,indicator_of_mem hmem]
  by_cases hlow : 17/20 ≤ |z.2|
  · have hY : 17/20 ≤ ‖z‖ := hlow.trans (norm_snd_le z)
    have hp : 0 < ‖z‖ := by linarith
    have hX : 1+|z.1| ≤ 3*‖z‖ := by
      linarith [show |z.1| ≤ ‖z‖ from norm_fst_le z]
    have hne := norm_pos_iff.mp hp
    have hr : ‖z‖ ≤ Kernel.radius (-z) := by simpa using Kernel.norm_le_radius (-z)
    rw [kernel_eq hρ α hd hlow]
    have hu := (h d⁻¹ (by positivity) (-z) (neg_ne_zero.mpr hne)).2
    have hpow := Real.rpow_le_rpow_of_nonpos hp hr (by linarith : -2-α ≤ 0)
    refine (mul_le_mul hX (hu.trans (mul_le_mul_of_nonneg_left hpow hK.le))
      (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [Multilinear.majorant,show -(1+α) = -2-α+1 by ring,Real.rpow_add_one hp.ne']
    ring
  · rw [kernel,indicator_of_notMem (show z ∉ region d from fun h ↦ hlow h.2),norm_zero,mul_zero]
    exact mul_nonneg (by positivity) (Multilinear.majorant_nonneg _ _)

private theorem path_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ} {F G : ℝ → Plane → E} {H : Plane → ℝ}
    (h : t ∈ Icc a b) (hF : ∀ t ∈ Icc a b, Integrable (F t)) (hi : Integrable H)
    (hD : ∀ z, ∀ t ∈ Icc a b, HasDerivWithinAt (fun u ↦ F u z) (G t z) (Icc a b) t)
    (hG : ∀ z, ∀ t ∈ Icc a b, ‖G t z‖ ≤ H z)
    {A : ℝ → E} (heq : ∀ u ∈ Icc a b, A u - A t = ∫ z, F u z - F t z) :
    HasDerivWithinAt A (∫ z, G t z) (Icc a b) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let S := fun u z ↦ slope (fun v ↦ F v z) t u
  have hu : ∀ᶠ u in 𝓝[Icc a b \ {t}] t, u ∈ Icc a b ∧ u ≠ t := self_mem_nhdsWithin
  have he : Tendsto (fun u ↦ ∫ z, S u z) (𝓝[Icc a b \ {t}] t) (𝓝 (∫ z, G t z)) := by
    refine tendsto_integral_filter_of_dominated_convergence H ?_ ?_ hi ?_
    · filter_upwards [hu] with u u'
      exact (((hF u u'.1).sub (hF t h)).smul ((u-t)⁻¹)).aestronglyMeasurable
    · filter_upwards [hu] with u u'
      refine .of_forall fun z ↦ ?_
      rw [show S u z = slope (fun v ↦ F v z) t u from rfl,slope_def_module,norm_smul,
        norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr u'.2)),mul_comm]
      exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le (hD z) (hG z) h u'.1
    · exact .of_forall fun z ↦ hasDerivWithinAt_iff_tendsto_slope.mp (hD z t h)
  refine he.congr' ?_
  filter_upwards [hu] with u u'
  simp only [S,slope_def_module,integral_smul,heq u u'.1]

/-- Differentiating the actual matrix on a closed time interval.
The pointwise assumptions on the time derivative are only a growth
bound and its vertical support. No spatial derivatives of it are used. -/
theorem matrix_time (hρ : HeatCutoff.Cutoff ρ C) (ha : 0 < α) (h1 : α < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {d a b M : ℝ} {W W' : ℝ → Plane → ℝ},
      0 < d → 0 ≤ M →
      (∀ t ∈ Icc a b, Continuous (W t)) →
      (∀ t ∈ Icc a b, ∀ z, W t z ∈ Icc (0:ℝ) 1) →
      (∀ t ∈ Icc a b, ∀ z, |z.2| ≤ 17/20 → W t z = 1) →
      (∀ t ∈ Icc a b, ∀ z, HasDerivWithinAt (fun u ↦ W u z) (W' t z) (Icc a b) t) →
      (∀ t ∈ Icc a b, ∀ z, 23/20 < |z.2| → W' t z = 0) →
      (∀ t ∈ Icc a b, ∀ z, |W' t z| ≤ M*(1+|z.1|)) →
      let A := fun t ↦ matrix ρ α d (W t)
      let D := fun t ↦ ∫ z, W' t z • kernel ρ α d z
      FirstStretch.Regular A (Icc a b) (K*M) ∧
        ∀ t ∈ Icc a b, HasDerivWithinAt A (D t) (Icc a b) t ∧ ‖D t‖ ≤ K*M := by
  obtain ⟨L,hL,hl⟩ := weighted_bound hρ ha
  have hi := majorant_integrable ha h1
  have hp (z : Plane) : 0 ≤ majorant α z := by
    by_cases hz : z ∈ slab
    · rw [majorant,indicator_of_mem hz]
      exact Multilinear.majorant_nonneg _ _
    · rw [majorant,indicator_of_notMem hz]
  have hp' : 0 ≤ ∫ z, majorant α z := integral_nonneg hp
  refine ⟨L * ∫ z, majorant α z,by positivity,?_⟩
  intro d a b M W W' hd hM hc hf hplat ht hs hb A D
  let F := fun t z ↦ W t z • kernel ρ α d z
  let G := fun t z ↦ W' t z • kernel ρ α d z
  let H := fun z ↦ M * (L * majorant α z)
  have hI : Integrable H := (hi.const_mul L).const_mul M
  have hnorm : (∫ z, H z) = (L * ∫ z, majorant α z) * M := by
    simp only [H,integral_const_mul]
    ring
  have hF (t : ℝ) (h : t ∈ Icc a b) : Integrable (F t) := by
    refine (kernel_integrable hρ α hd).bdd_smul 1 (hc t h).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hf t h z).1]
    exact (hf t h z).2
  have hG (z : Plane) (t : ℝ) (h : t ∈ Icc a b) : ‖G t z‖ ≤ H z := by
    by_cases hy : |z.2| ≤ 23/20
    · unfold G H
      rw [norm_smul,Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right (hb t h z) (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hl d hd z hy) hM
    · have := hp z
      simp only [G,H,hs t h z (not_le.mp hy),zero_smul,norm_zero]
      positivity
  have hD (z : Plane) (t : ℝ) (h : t ∈ Icc a b) :
      HasDerivWithinAt (fun u ↦ F u z) (G t z) (Icc a b) t :=
    (ht t h z).smul_const (kernel ρ α d z)
  have deriv (t : ℝ) (h : t ∈ Icc a b) : HasDerivWithinAt A (D t) (Icc a b) t := by
    refine path_derivative h hF hI hD hG ?_
    intro u hu
    refine (matrix_difference hρ h1 hd (hc u hu) (hc t h)
      (hf u hu) (hf t h) (fun z hz ↦ ⟨hplat u hu z hz,hplat t h z hz⟩)).trans ?_
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    exact sub_smul (W u z) (W t z) (kernel ρ α d z)
  have bound (t : ℝ) (h : t ∈ Icc a b) : ‖D t‖ ≤ (L * ∫ z, majorant α z) * M :=
    (norm_integral_le_of_norm_le hI (.of_forall fun z ↦ hG z t h)).trans_eq hnorm
  refine ⟨FirstStretch.Regular.of_bound (by positivity) ?_,fun t h ↦ ⟨deriv t h,bound t h⟩⟩
  intro x hx y hy
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le deriv bound hy hx

/-- Application to (st:Wlate) in s-time. V is the combined velocity,
including the truncated exterior field. Only the moving strip needs
bounds or a value of that field. -/
theorem transport_regular (hρ : HeatCutoff.Cutoff ρ C) (ha : 0 < α) (h1 : α < 1)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {d a b M : ℝ} {w : LevelGraph.Point → ℝ}
      {χ β : ℝ → ℝ} {V : ℝ → Plane → Plane},
      0 < d → a < b → 0 ≤ M →
      ContDiffOn ℝ 1 w (LevelGraph.cylinder (Icc a b)) →
      (∀ t ∈ Icc a b, ∀ z, slice w t z ∈ Icc (0:ℝ) 1) →
      (∀ t ∈ Icc a b, ∀ z, |z.2| ≤ 17/20 → slice w t z = 1) →
      (∀ t ∈ Icc a b, ∀ z, 23/20 ≤ |z.2| → slice w t z = 0) →
      (∀ t ∈ Icc a b, |χ t| ≤ 1 ∧ |β t| ≤ 1) →
      (∀ t ∈ Icc a b, ∀ x y, |y| ≤ 23/20 →
        transport (Icc a b) w (χ t) (β t) (V t (x,y)) t x y = 0 ∧
        |(V t (x,y)).1| ≤ H ∧ |(V t (x,y)).2| ≤ M ∧
        |deriv (fun u ↦ w ((t,u),y)) x| ≤ M ∧
        |deriv (fun u ↦ w ((t,x),u)) y| ≤ H) →
      FirstStretch.Regular (fun t ↦ matrix ρ α d (slice w t)) (Icc a b) (K*M) := by
  obtain ⟨K,hK,h⟩ := matrix_time hρ ha h1
  refine ⟨K*(2+2*H),by positivity,?_⟩
  intro d a b M w χ β V hd hab hM hw hbd hlow hhigh hcoeff hv
  let G := fun t z ↦ derivWithin (fun u ↦ slice w u z) (Icc a b) t
  have hg (t : ℝ) (ht : t ∈ Icc a b) (z : Plane) :
      HasDerivWithinAt (fun u ↦ slice w u z) (G t z) (Icc a b) t := by
    have he := (hw.differentiableOn one_ne_zero ((t,z.1),z.2)
      ⟨⟨ht,trivial⟩,trivial⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
      (t := LevelGraph.cylinder (Icc a b)) t
      ((((hasDerivAt_id' t).prodMk (hasDerivAt_const t z.1)).prodMk
        (hasDerivAt_const t z.2)).hasDerivWithinAt) (fun _ h ↦ ⟨⟨h,trivial⟩,trivial⟩)
    exact he.differentiableWithinAt.hasDerivWithinAt
  have hs (t : ℝ) (ht : t ∈ Icc a b) (z : Plane) (hz : 23/20 < |z.2|) :
      G t z = 0 := by
    have he : EqOn (fun u ↦ slice w u z) (fun _ ↦ (0:ℝ)) (Icc a b) :=
      fun u hu ↦ hhigh u hu z hz.le
    exact (derivWithin_congr he (he ht)).trans
      ((hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht))
  have hl (t : ℝ) (ht : t ∈ Icc a b) (z : Plane) :
      |G t z| ≤ (2+2*H)*M*(1+|z.1|) := by
    by_cases hy : |z.2| ≤ 23/20
    · rcases z with ⟨x,y⟩
      obtain ⟨he,hx,hv',hdx,hdy⟩ := hv t ht x y hy
      have hsx : |2*χ t*x+β t*y+(V t (x,y)).1| ≤ 2*|x|+2+H := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) hx)
        rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
        exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by norm_num) (hcoeff t ht).1) (abs_nonneg _))
          ((mul_le_of_le_one_left (abs_nonneg y) (hcoeff t ht).2).trans (by linarith))
      have hdt : G t (x,y) =
          -((2*χ t*x + β t*y + (V t (x,y)).1) * deriv (fun u ↦ w ((t,u),y)) x +
             (V t (x,y)).2 * deriv (fun u ↦ w ((t,x),u)) y) := by
        rw [eq_neg_iff_add_eq_zero,← add_assoc]; exact he
      rw [hdt,abs_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      refine (add_le_add (mul_le_mul hsx hdx (abs_nonneg _) (by positivity))
        (mul_le_mul hv' hdy (abs_nonneg _) hM)).trans ?_
      dsimp only
      nlinarith only [show 0 ≤ H*M*|x| by positivity]
    · rw [hs t ht z (not_le.mp hy),abs_zero]
      positivity
  rw [mul_assoc]
  exact (h hd (by positivity) (fun _ ht ↦ (slice_smooth hw ht).continuous)
    hbd hlow hg hs hl).1

end Time

end Gsqg.StripVelocityMatrix
