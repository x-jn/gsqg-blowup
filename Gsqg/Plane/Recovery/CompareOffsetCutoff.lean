module

public import Gsqg.ComparisonDerivative
public import Gsqg.Plane.Recovery.FarDisplaced
public import Gsqg.GevreyBump
public import Gsqg.LevelVelocity

/-!
# Sampling the cutoff derivative at the moving reference point

Only the values of the scalar on the cutoff box enter the estimate. On
the common plateau the difference vanishes, and outside it the derivative
of the kernel has an integrable majorant independent of the cutoff width.
The translated profile is sampled exactly at the displaced point.
-/

@[expose] public section
noncomputable section

open Set Real MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Recovery.Offset

open CenterCell FrameComparison
open VelocityPhysical (cutoff)

variable {α γ d D K ε : ℝ} {q W : Field} {a : Point}

private theorem cutoff_integrable (hα : 0 < α) (h₁ : α < 1) (hd : 0 < d) :
    Integrable (cutoff α GevreyBump.ρ d) :=
  Kernel.velocity_integrable α _ hα h₁ (GevreyBump.cutoff.smooth.of_le (by simp))
    (fun _ h => GevreyBump.cutoff.support _ h.le) (inv_pos.mpr hd)

private theorem convolve_sub {k : Point → Point} (hk : Integrable k)
    (hq : Measurable q) (hu : ∀ y, q y ∈ Icc (0:ℝ) 1)
    (hw : Measurable W) (hv : ∀ y, W y ∈ Icc (0:ℝ) 1) :
    Kernel.convolve k (q-W) = Kernel.convolve k q - Kernel.convolve k W := by
  funext x
  have hi {f : Field} (hm : Measurable f) (hf : ∀ y, f y ∈ Icc (0:ℝ) 1) :
      Integrable (fun z => f (x-z) • k z) :=
    hk.bdd_smul 1 (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (.of_forall fun z => by
        change ‖f (x-z)‖ ≤ 1
        rw [Real.norm_eq_abs,abs_of_nonneg (hf _).1]
        exact (hf _).2)
  rw [Pi.sub_apply,Kernel.convolve,Kernel.convolve,Kernel.convolve,
    ← integral_sub (hi hq hu) (hi hw hv)]
  simp only [Pi.sub_apply,sub_smul]

private theorem derivative_zero_core (hα : 0 < α) (h₁ : α < 1)
    (hγ : 0 < γ) (hd : 0 < d) (hD : d ≤ D/2) (hK : 0 ≤ K)
    (hg : ∀ z : Point, z ≠ 0 →
      ‖fderiv ℝ (cutoff α GevreyBump.ρ d) z‖ ≤ K * Kernel.radius z ^ (-2-α))
    (hq : Measurable q) (hu : ∀ y, ‖q y‖ ≤ 1)
    (hp : ∀ y : Point, ‖y‖ ≤ γ → q y = 0) :
    HasFDerivAt (Kernel.convolve (cutoff α GevreyBump.ρ d) q)
      (∫ y in box 1 D, q y • fderiv ℝ (cutoff α GevreyBump.ρ d) (0-y)) 0 := by
  have hs : ∀ r, 1 < |r| → GevreyBump.ρ r = 0 :=
    fun _ h => GevreyBump.cutoff.support _ h.le
  have hρ : ContDiff ℝ 2 GevreyBump.ρ := GevreyBump.cutoff.smooth.of_le (by simp)
  exact (Gsqg.ComparisonDerivative.kernel_derivative hα (half_pos hγ) le_rfl
    (by linarith : 0 < D) hD hK (Kernel.velocity_measurable α _ hρ _)
    (cutoff_integrable hα h₁ hd)
    (fun z hz => (Kernel.velocity_support α _ hs _ z
      ((one_lt_inv_mul₀ hd).mpr hz)).eq_of_nhds)
    ((Kernel.velocity_contDiffOn α _ hρ _).differentiableOn (by simp))
    hg hq hu (fun y hy => hp y (by linarith))).1

/-- A constant core gives differentiability even for a merely measurable
bounded strip profile. It need not have compact support. -/
theorem cutoff_differentiable (hα : 0 < α) (h₁ : α < 1)
    (hγ : 0 < γ) (hd : 0 < d) (hD : d ≤ D/2) (hK : 0 ≤ K)
    (hg : ∀ z : Point, z ≠ 0 →
      ‖fderiv ℝ (cutoff α GevreyBump.ρ d) z‖ ≤ K * Kernel.radius z ^ (-2-α))
    (hq : Measurable q) (hu : ∀ y, q y ∈ Icc (0:ℝ) 1)
    (hp : ∀ y : Point, ‖y‖ ≤ γ → q y = 1) :
    DifferentiableAt ℝ (Kernel.convolve (cutoff α GevreyBump.ρ d) q) 0 := by
  have hi := cutoff_integrable hα h₁ hd
  have h := derivative_zero_core (q := q-fun _ => 1) hα h₁ hγ hd hD hK hg
    (hq.sub measurable_const) (fun y => by
      obtain ⟨hl,hr⟩ := hu y
      rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
      constructor <;> linarith) (fun y hy => sub_eq_zero.mpr (hp y hy))
  have hconst : Kernel.convolve (cutoff α GevreyBump.ρ d) (fun _ => 1) =
      fun _ => ∫ z, cutoff α GevreyBump.ρ d z := by
    funext x
    simp only [Kernel.convolve,one_smul]
  rw [convolve_sub hi hq hu measurable_const (fun _ => ⟨zero_le_one,le_rfl⟩),hconst] at h
  simpa only [sub_add_cancel] using h.differentiableAt.add
    (differentiableAt_const (𝕜 := ℝ) (x := (0:Point)) (∫ z, cutoff α GevreyBump.ρ d z))

/-- The L¹ norm of the derivative majorant outside the common core. -/
def cutoffCost (α γ K : ℝ) : ℝ := K * (8 / α * γ ^ (-α))

/-- The pointwise scalar bound is used only up to radius D. There is no
factor proportional to the area of the cutoff box. -/
theorem cutoff_zero_bound (hα : 0 < α) (h₁ : α < 1)
    (hγ : 0 < γ) (hd : 0 < d) (hD : d ≤ D/2) (hK : 0 ≤ K)
    (hg : ∀ z : Point, z ≠ 0 →
      ‖fderiv ℝ (cutoff α GevreyBump.ρ d) z‖ ≤ K * Kernel.radius z ^ (-2-α))
    (hq : Measurable q) (hu : ∀ y, ‖q y‖ ≤ 1)
    (hp : ∀ y : Point, ‖y‖ ≤ γ → q y = 0)
    (hε : 0 ≤ ε) (hs : ∀ y : Point, ‖y‖ ≤ D → |q y| ≤ ε) :
    ‖fderiv ℝ (Kernel.convolve (cutoff α GevreyBump.ρ d) q) 0‖ ≤
      cutoffCost α γ K * ε := by
  rw [(derivative_zero_core hα h₁ hγ hd hD hK hg hq hu hp).fderiv]
  have hi := (Kernel.tail_integral hα hγ).1.const_mul (ε*K)
  have hpos (y : Point) := mul_nonneg (mul_nonneg hε hK) (Kernel.tail_nonneg α γ y)
  refine (norm_integral_le_of_norm_le hi.integrableOn ?_).trans
    ((setIntegral_le_integral hi (.of_forall hpos)).trans_eq ?_)
  · filter_upwards [self_mem_ae_restrict (compact_box 1 D).measurableSet] with y hy
    by_cases h : ‖y‖ ≤ γ
    · rw [hp y h,zero_smul,norm_zero]
      exact hpos y
    have hnorm : ‖y‖ ≤ D := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
      exact ⟨by simpa using hy.1,hy.2⟩
    have hbig := lt_of_not_ge h
    have hypos := hγ.trans hbig
    have hne : (0:Point)-y ≠ 0 := by simpa using norm_pos_iff.mp hypos
    have hle : ‖y‖ ≤ Kernel.radius (0-y) := by
      simpa using Kernel.norm_le_radius ((0:Point)-y)
    have hgrad := (hg _ hne).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hypos hle (by linarith)) hK)
    rw [norm_smul,Real.norm_eq_abs,Kernel.tail,
      indicator_of_mem (show ‖y‖ ∈ Ioi γ from hbig),mul_assoc]
    exact mul_le_mul (hs _ hnorm) hgrad (norm_nonneg _) hε
  · rw [integral_const_mul,(Kernel.tail_integral hα hγ).2,cutoffCost]
    ring

/-- The difference of the two sampled derivatives is exactly the derivative
of the translated scalar error. The same identity holds for every cutoff. -/
theorem cutoff_difference (hα : 0 < α) (h₁ : α < 1)
    (hγ : 0 < γ) (hγ' : γ ≤ 1/16) (hd : 0 < d) (hD : d ≤ D/2) (hK : 0 ≤ K)
    (hg : ∀ z : Point, z ≠ 0 →
      ‖fderiv ℝ (cutoff α GevreyBump.ρ d) z‖ ≤ K * Kernel.radius z ^ (-2-α))
    (hq : Measurable q) (hu : ∀ y, q y ∈ Icc (0:ℝ) 1)
    (hp : ∀ y : Point, Kernel.radius y ≤ 2*γ → q y = 1)
    (hw : Measurable W) (hv : ∀ y, W y ∈ Icc (0:ℝ) 1)
    (hw₀ : ∀ y : Point, |y.2| ≤ 3/4 → W y = 1)
    (ha : ‖a‖ ≤ γ/16)
    (hε : 0 ≤ ε) (hs : ∀ y : Point, ‖y‖ ≤ D → |q y-W (y+a)| ≤ ε) :
    fderiv ℝ (Kernel.convolve (cutoff α GevreyBump.ρ d) q) 0 -
        fderiv ℝ (LevelVelocity.Kd GevreyBump.ρ α d W) a =
      fderiv ℝ (Kernel.convolve (cutoff α GevreyBump.ρ d) (q-fun y => W (y+a))) 0 ∧
    ‖fderiv ℝ (Kernel.convolve (cutoff α GevreyBump.ρ d) q) 0 -
        fderiv ℝ (LevelVelocity.Kd GevreyBump.ρ α d W) a‖ ≤ cutoffCost α γ K * ε := by
  let U : Field := fun y => W (y+a)
  have hm : Measurable U := hw.comp (measurable_id.add measurable_const)
  have hb (y : Point) : U y ∈ Icc (0:ℝ) 1 := hv (y+a)
  have hq₀ (y : Point) (hy : ‖y‖ ≤ γ) : q y = 1 :=
    hp y ((Kernel.radius_le y).trans (by linarith))
  have hu₀ (y : Point) (hy : ‖y‖ ≤ γ) : U y = 1 :=
    hw₀ (y+a) ((norm_snd_le _).trans ((norm_add_le y a).trans (by linarith)))
  have hq' := cutoff_differentiable hα h₁ hγ hd hD hK hg hq hu hq₀
  have hu' := cutoff_differentiable hα h₁ hγ hd hD hK hg hm hb hu₀
  have he := (hq'.hasFDerivAt.sub hu'.hasFDerivAt).fderiv
  rw [← convolve_sub (cutoff_integrable hα h₁ hd) hq hu hm hb] at he
  have hshift : Kernel.convolve (cutoff α GevreyBump.ρ d) U =
      fun z => LevelVelocity.Kd GevreyBump.ρ α d W (z+a) :=
    funext (Far.Displaced.translate_convolve _ W a)
  rw [hshift,fderiv_comp_add_right,zero_add] at he
  refine ⟨he.symm,?_⟩
  rw [← he]
  refine cutoff_zero_bound hα h₁ hγ hd hD hK hg (hq.sub hm) ?_ ?_ hε hs
  · intro y
    obtain ⟨hl,hr⟩ := hu y
    obtain ⟨hl',hr'⟩ := hb y
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  · intro y hy
    rw [Pi.sub_apply,hq₀ y hy,hu₀ y hy,sub_self]

end Gsqg.Plane.Recovery.Offset
