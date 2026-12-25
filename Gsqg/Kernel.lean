module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Integrable majorants for the velocity kernel

The plane is a pair of real coordinates, with its product (maximum) norm.
The kernel in Lemma 6.2 uses the Euclidean radius, defined separately below.
-/

noncomputable section

open MeasureTheory Set Metric

namespace Gsqg.Kernel

abbrev Plane := ℝ × ℝ

local instance planeHaar : (volume : Measure Plane).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

/-- Euclidean radius in the convention of §6. -/
def radius (z : Plane) : ℝ := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)

/-- Positive majorant in Lemma 6.2, assigned the value zero at the origin
for the exponents considered here. -/
def singular (α : ℝ) (z : Plane) : ℝ := radius z ^ (-1 - α)

theorem norm_le_radius (z : Plane) : ‖z‖ ≤ radius z := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  apply max_le
  · exact (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  · exact (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

theorem singular_nonneg (α : ℝ) (z : Plane) : 0 ≤ singular α z :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

theorem singular_measurable (α : ℝ) : Measurable (singular α) := by
  unfold singular radius
  fun_prop

variable {α r : ℝ}

theorem singular_le_maxNorm (hα : 0 < α) (z : Plane) :
    singular α z ≤ ‖z‖ ^ (-1 - α) := by
  by_cases hz : z = 0
  · simp [hz, singular, radius]
  · exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz) (norm_le_radius z) (by linarith)

private theorem dim : Module.finrank ℝ Plane = 2 := by
  simp [Plane, Module.finrank_prod]

/-- Local integrability in the subcritical range, including at zero. -/
theorem singular_locallyIntegrable (hα : 0 < α) (h1 : α < 1) :
    LocallyIntegrable (singular α) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1 + α)
    (by rw [dim]; norm_num) (by rw [dim]; norm_num; linarith)
    (.of_forall fun z ↦ ?_) (singular_measurable α).aestronglyMeasurable
  rw [Real.norm_of_nonneg (singular_nonneg _ _), one_mul, show -(1 + α) = -1 - α by ring]
  exact singular_le_maxNorm hα z

private theorem unit_square : volume.real (ball (0 : Plane) 1) = 4 := by
  change volume.real (ball ((0 : ℝ), (0 : ℝ)) 1) = 4
  rw [← ball_prod_same, Measure.volume_eq_prod, measureReal_def, Measure.prod_prod,
    ENNReal.toReal_mul, ← measureReal_def, Real.volume_real_ball (by norm_num)]
  norm_num

/-- The comparison kernel for a square of half-width r, extended by zero. -/
def near (α r : ℝ) : Plane → ℝ :=
  (ball 0 r).indicator (fun z ↦ ‖z‖ ^ (-1 - α))

theorem near_integrable (h1 : α < 1) (r : ℝ) : Integrable (near α r) := by
  rw [near, integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1 + α)
    (by rw [dim]; norm_num) (by rw [dim]; norm_num; linarith)
    (.of_forall fun z ↦ ?_) ((measurable_id.norm.pow_const _).aestronglyMeasurable)
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), one_mul,
    show -(1 + α) = -1 - α by ring, le_refl]

theorem near_integral (h1 : α < 1) (hr : 0 < r) :
    ∫ z, near α r z = 8 / (1 - α) * r ^ (1 - α) := by
  have heq : near α r = (fun z : Plane ↦
      (Iio r).indicator (fun u : ℝ ↦ u ^ (-1 - α)) ‖z‖) := by
    ext z
    simp [near, indicator]
  rw [heq, integral_fun_norm_addHaar volume ((Iio r).indicator (fun u : ℝ ↦ u ^ (-1 - α))),
    dim, unit_square]
  have hir : (∫ u : ℝ in Ioi 0, u ^ (2 - 1 : ℕ) •
      (Iio r).indicator (fun y : ℝ ↦ y ^ (-1 - α)) u) =
      ∫ u : ℝ in Ioi 0, (Iio r).indicator (fun y : ℝ ↦ y ^ (-α)) u := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro u hu
    change 0 < u at hu
    by_cases hur : u < r
    · simp only [indicator_of_mem (mem_Iio.mpr hur), Nat.reduceSub, pow_one, smul_eq_mul]
      calc
        _ = u ^ (1 : ℝ) * u ^ (-1 - α) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hu, show 1 + (-1 - α) = -α by ring]
    · simp [indicator, hur]
  rw [hir, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith),
    show -α + 1 = 1 - α by ring, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- Integrability and mass of the one-dimensional tail majorant. -/
private theorem tail_mass (hα : 0 < α) (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ (max r ‖x‖) ^ (-1 - α)) ∧
    (∫ x : ℝ, (max r ‖x‖) ^ (-1 - α)) = 2 * (1 + 1 / α) * r ^ (-α) := by
  let g : ℝ → ℝ := fun y ↦ (max r y) ^ (-1 - α)
  have hlo : EqOn g (fun _ ↦ r ^ (-1 - α)) (Ioc 0 r) := by
    intro x hx
    simp [g, max_eq_left hx.2]
  have hhi : EqOn g (fun x ↦ x ^ (-1 - α)) (Ioi r) := by
    intro x hx
    simp [g, max_eq_right (mem_Ioi.mp hx).le]
  have h0 : IntegrableOn g (Ioc 0 r) :=
    (integrableOn_const (C := r ^ (-1 - α))).congr_fun hlo.symm measurableSet_Ioc
  have htail : IntegrableOn g (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (a := -1 - α) (by linarith) hr).congr_fun hhi.symm measurableSet_Ioi
  constructor
  · rw [integrable_fun_norm_addHaar volume (f := g)]
    simpa using
      (show IntegrableOn g (Ioi 0) by rw [← Ioc_union_Ioi_eq_Ioi hr.le]; exact h0.union htail)
  · rw [integral_fun_norm_addHaar volume g]
    simp only [Module.finrank_self, Nat.sub_self, pow_zero, one_smul, Real.volume_real_ball
      (show (0 : ℝ) ≤ 1 by norm_num), mul_one, smul_eq_mul, one_mul]
    rw [← Ioc_union_Ioi_eq_Ioi hr.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h0 htail,
      setIntegral_congr_fun measurableSet_Ioc hlo, setIntegral_congr_fun measurableSet_Ioi hhi,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hr.le, sub_zero,
      integral_Ioi_rpow_of_lt (by linarith) hr,
      show -1 - α + 1 = -α by ring]
    have hp : r * r ^ (-1 - α) = r ^ (-α) := by
      calc
        _ = r ^ (1 : ℝ) * r ^ (-1 - α) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hr, show 1 + (-1 - α) = -α by ring]
    rw [hp]
    ring

theorem near_nonneg (α r : ℝ) (z : Plane) : 0 ≤ near α r z :=
  indicator_nonneg (fun z _ ↦ Real.rpow_nonneg (norm_nonneg z) _) z

/-- The velocity singularity integrated over an unbounded strip, Lemma 6.2(e).
The constant is uniform in the vertical displacement. The comparison function
is radial for the maximum norm inside a square and separable outside it. -/
theorem strip_mass (hα : 0 < α) (h1 : α < 1) (hr : 0 < r) (y : ℝ) :
    IntegrableOn (singular α) {z : Plane | |z.2 - y| ≤ r} ∧
    (∫ z : Plane in {z | |z.2 - y| ≤ r}, singular α z) ≤
      (8 / (1 - α) + 4 * (1 + 1 / α)) * r ^ (1 - α) := by
  let I := Icc (y - r) (y + r)
  let S := {z : Plane | |z.2 - y| ≤ r}
  let g := fun x : ℝ ↦ (max r ‖x‖) ^ (-1 - α)
  let far := fun z : Plane ↦ g z.1 * I.indicator 1 z.2
  have hS : MeasurableSet S := by
    unfold S
    exact measurableSet_le (by fun_prop) measurable_const
  have hI : MeasurableSet I := measurableSet_Icc
  have hfar : Integrable far := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (tail_mass hα hr).1.mul_prod ((integrable_indicator_iff hI).mpr
      (integrableOn_const (C := 1) (by unfold I; finiteness)))
  have hfar0 (z : Plane) : 0 ≤ far z :=
    mul_nonneg (Real.rpow_nonneg (le_max_of_le_left hr.le) _)
      (indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) _)
  have hb (z : Plane) : S.indicator (singular α) z ≤ near α r z + far z := by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      by_cases hn : z ∈ ball (0 : Plane) r
      · have h := singular_le_maxNorm hα z
        rw [near, indicator_of_mem hn]
        exact le_add_of_le_of_nonneg h (hfar0 z)
      · have hy : z.2 ∈ I := by
          obtain ⟨hl, hu⟩ := abs_le.mp (show |z.2 - y| ≤ r from hz)
          exact ⟨by linarith, by linarith⟩
        have hm : max r ‖z.1‖ ≤ ‖z‖ :=
          max_le (le_of_not_gt (mt mem_ball_zero_iff.mpr hn)) (norm_fst_le z)
        refine le_add_of_nonneg_of_le (near_nonneg _ _ _) ?_
        rw [show far z = g z.1 by simp [far, hy]]
        exact (singular_le_maxNorm hα z).trans
          (Real.rpow_le_rpow_of_nonpos (lt_max_of_lt_left hr) hm (by linarith))
    · rw [indicator_of_notMem hz]
      exact add_nonneg (near_nonneg _ _ _) (hfar0 z)
  have hi := (near_integrable h1 r).add hfar
  have hint : Integrable (S.indicator (singular α)) := by
    refine hi.mono' ((singular_measurable α).indicator hS).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (indicator_nonneg (fun z _ ↦ singular_nonneg α z) z)]
    exact hb z
  refine ⟨(integrable_indicator_iff hS).mp hint, ?_⟩
  rw [← integral_indicator hS]
  refine (integral_mono hint hi hb).trans ?_
  have heq : (∫ z, far z) = 4 * (1 + 1 / α) * r ^ (1 - α) := by
    rw [Measure.volume_eq_prod ℝ ℝ, integral_prod_mul g (I.indicator 1),
      integral_indicator_one hI, show volume.real I = 2 * r by
        unfold I
        rw [Real.volume_real_Icc, max_eq_left (by linarith)]
        ring]
    have hg : (∫ x, g x) = 2 * (1 + 1 / α) * r ^ (-α) := (tail_mass hα hr).2
    rw [hg, sub_eq_add_neg 1 α, Real.rpow_add hr, Real.rpow_one]
    ring
  rw [integral_add' (near_integrable h1 r) hfar, near_integral h1 hr, heq,
    add_mul]

section Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : Plane → E} {f : Plane → ℝ} {B C : ℝ}

/-- A split at any positive radius as used in Lemma 6.2(c). The kernel estimate
is understood almost everywhere, so the value chosen at the singularity is irrelevant. -/
theorem pairing_split (hα : 0 < α) (h1 : α < 1) (hr : 0 < r)
    (hk : AEStronglyMeasurable k volume)
    (hC : 0 ≤ C) (hker : ∀ᵐ z, ‖k z‖ ≤ C * singular α z)
    (hf : Integrable f) (hB : 0 ≤ B) (hbd : ∀ᵐ z, ‖f z‖ ≤ B) :
    Integrable (fun z ↦ f z • k z) ∧
    ‖∫ z, f z • k z‖ ≤ B * C * (8 / (1 - α) * r ^ (1 - α)) +
      C * r ^ (-1 - α) * ∫ z, ‖f z‖ := by
  have hnear := (near_integrable h1 r).const_mul (B * C)
  have hfar := hf.norm.const_mul (C * r ^ (-1 - α))
  have hsum := hnear.add hfar
  have hle : ∀ᵐ z, ‖f z • k z‖ ≤ B * C * near α r z + C * r ^ (-1 - α) * ‖f z‖ := by
    filter_upwards [hker, hbd] with z hz hb
    rw [norm_smul]
    have h := hz.trans (mul_le_mul_of_nonneg_left (singular_le_maxNorm hα z) hC)
    by_cases hn : z ∈ ball (0 : Plane) r
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [near, indicator_of_mem hn, mul_assoc]
      exact mul_le_mul hb h (norm_nonneg _) hB
    · refine le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg hB hC) (near_nonneg _ _ _)) ?_
      have hz' : r ≤ ‖z‖ := le_of_not_gt (mt mem_ball_zero_iff.mpr hn)
      rw [mul_comm ‖f z‖]
      exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr hz' (by linarith)) hC)) (norm_nonneg _)
  refine ⟨hsum.mono' (hf.aestronglyMeasurable.smul hk) hle,
    (norm_integral_le_of_norm_le hsum hle).trans ?_⟩
  rw [integral_add' hnear hfar, integral_const_mul, integral_const_mul, near_integral h1 hr]

private theorem optimize (hB : 0 < B) {M : ℝ} (hM : 0 < M) :
    let r := (M / B) ^ (1 / 2 : ℝ)
    B * C * (8 / (1 - α) * r ^ (1 - α)) + C * r ^ (-1 - α) * M =
      C * (8 / (1 - α) + 1) * (B ^ ((1 + α) / 2) * M ^ ((1 - α) / 2)) := by
  dsimp
  have hMB := (div_pos hM hB).le
  rw [← Real.rpow_mul hMB, ← Real.rpow_mul hMB,
    show 1 / 2 * (1 - α) = (1 - α) / 2 by ring,
    show 1 / 2 * (-1 - α) = -((1 + α) / 2) by ring,
    Real.div_rpow hM.le hB.le, Real.div_rpow hM.le hB.le,
    Real.rpow_neg hM.le, Real.rpow_neg hB.le]
  have hd : 1 - (1 - α) / 2 = (1 + α) / 2 := by ring
  have he : 1 - (1 + α) / 2 = (1 - α) / 2 := by ring
  have hb : B / B ^ ((1 - α) / 2) = B ^ ((1 + α) / 2) := by
    rw [← hd, Real.rpow_sub hB, Real.rpow_one]
  have hm : M / M ^ ((1 + α) / 2) = M ^ ((1 - α) / 2) := by
    rw [← he, Real.rpow_sub hM, Real.rpow_one]
  calc
    _ = C * (8 / (1 - α)) * (B / B ^ ((1 - α) / 2)) * M ^ ((1 - α) / 2) +
        C * B ^ ((1 + α) / 2) * (M / M ^ ((1 + α) / 2)) := by
          rw [div_inv_eq_mul]
          ring
    _ = _ := by rw [hb, hm]; ring

/-- Lemma 6.2(c), the planar convolution inequality following from the
pointwise estimate in (b). The bound holds at every evaluation point.
Here B is any nonnegative essential bound and the integral is absolutely convergent. -/
theorem convolution_bound (hα : 0 < α) (h1 : α < 1)
    (hk : AEStronglyMeasurable k volume)
    (hC : 0 ≤ C) (hker : ∀ᵐ z, ‖k z‖ ≤ C * singular α z)
    (hf : Integrable f) (hB : 0 ≤ B) (hbd : ∀ᵐ z, ‖f z‖ ≤ B) (x : Plane) :
    Integrable (fun z ↦ f (x - z) • k z) ∧
    ‖∫ z, f (x - z) • k z‖ ≤ C * (8 / (1 - α) + 1) *
      (B ^ ((1 + α) / 2) * (∫ z, ‖f z‖) ^ ((1 - α) / 2)) := by
  have hp := (volume.measurePreserving_sub_left x).quasiMeasurePreserving
  have hs := fun {r : ℝ} (hr : 0 < r) ↦
    pairing_split hα h1 hr hk hC hker (hf.comp_sub_left x) hB (hp.ae hbd)
  refine ⟨(hs zero_lt_one).1, ?_⟩
  have hM : 0 ≤ ∫ z, ‖f z‖ := integral_nonneg fun z ↦ norm_nonneg _
  by_cases hzero : f =ᵐ[volume] 0
  · have hz : (fun z ↦ f (x - z) • k z) =ᵐ[volume] 0 := by
      filter_upwards [hp.ae hzero] with z hz
      simp [show f (x - z) = 0 from hz]
    simp only [integral_congr_ae hz, Pi.zero_apply, integral_zero, norm_zero]
    have : 0 < 1 - α := sub_pos.mpr h1
    positivity
  have hB' : 0 < B := hB.lt_of_ne (by
    intro hz
    apply hzero
    filter_upwards [hbd] with z h
    exact norm_le_zero_iff.mp (h.trans_eq hz.symm))
  have hM' : 0 < ∫ z, ‖f z‖ := hM.lt_of_ne (by
    intro hz
    apply hzero
    have hn := (integral_eq_zero_iff_of_nonneg (fun z ↦ norm_nonneg (f z)) hf.norm).mp hz.symm
    filter_upwards [hn] with z h
    exact norm_eq_zero.mp h)
  have hopt := optimize (C := C) (α := α) hB' hM'
  refine le_trans (hs (Real.rpow_pos_of_pos (div_pos hM' hB') (1 / 2 : ℝ))).2 ?_
  rw [integral_sub_left_eq_self (fun z ↦ ‖f z‖) volume x]
  exact hopt.le

end Convolution

section Scaling

variable {δ : ℝ}

/-- In §6.2 use the reciprocal cutoff length σ = 1/ℓ. Thus σ = 0 gives
the untruncated kernel when the cutoff function is one at the origin. -/
def potential (α c : ℝ) (ρ : ℝ → ℝ) (σ : ℝ) (z : Plane) : ℝ :=
  ρ (σ * z.1) * ρ (σ * z.2) * c * radius z ^ (-α)

/-- The order of the entries fixes the sign convention for the rotated gradient. -/
def velocity (G : Plane → ℝ) (z : Plane) : Plane :=
  (-fderiv ℝ G z (0, 1), fderiv ℝ G z (1, 0))

theorem radius_smul (hδ : 0 < δ) (z : Plane) : radius (δ • z) = δ * radius z := by
  simp only [radius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ.le]

theorem potential_scale (α c : ℝ) (ρ : ℝ → ℝ) (σ : ℝ) (hδ : 0 < δ) :
    (fun z : Plane ↦ potential α c ρ (σ / δ) (δ • z)) =
      (δ ^ (-α)) • potential α c ρ σ := by
  funext z
  simp only [potential, radius_smul hδ, Real.mul_rpow hδ.le (show 0 ≤ radius z from
    Real.sqrt_nonneg _), Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.smul_apply,
    ← mul_assoc, div_mul_cancel₀ σ hδ.ne']
  ring

/-- Scaling for the actual differentiated cutoff, including at the totalized
value of the derivative at the origin. -/
theorem velocity_scale (α c : ℝ) (ρ : ℝ → ℝ) (σ : ℝ) (hδ : 0 < δ) (z : Plane) :
    velocity (potential α c ρ (σ / δ)) (δ • z) =
      (δ ^ (-1 - α)) • velocity (potential α c ρ σ) z := by
  have hd := congrArg (fun G ↦ fderiv ℝ G z) (potential_scale α c ρ σ hδ)
  rw [fderiv_comp_smul, fderiv_const_smul_field, Pi.smul_apply] at hd
  have he : fderiv ℝ (potential α c ρ (σ / δ)) (δ • z) =
      δ ^ (-1 - α) • fderiv ℝ (potential α c ρ σ) z := by
    rw [show -1 - α = -α - 1 by ring, Real.rpow_sub_one hδ.ne', div_eq_inv_mul (δ ^ (-α)) δ,
      mul_smul, ← hd, inv_smul_smul₀ hδ.ne']
  ext <;> simp [velocity, he]

/-- Plane convolution, with the integration variable representing a displacement. -/
def convolve (k : Plane → Plane) (f : Plane → ℝ) (x : Plane) : Plane :=
  ∫ z, f (x - z) • k z

def rotate (O : Plane ≃L[ℝ] Plane) (k : Plane → Plane) (x : Plane) : Plane :=
  O (k (O.symm x))

private theorem rotation_integral (O : Plane ≃L[ℝ] Plane)
    (hO : LinearMap.det O.toContinuousLinearMap.toLinearMap = 1)
    (F : Plane → Plane) :
    (∫ z, F (O z)) = ∫ z, F z := by
  have hm : MeasurePreserving O volume volume := by
    refine ⟨O.continuous.measurable, ?_⟩
    have hdet : LinearMap.det O.toContinuousLinearMap.toLinearMap ≠ 0 := by rw [hO]; norm_num
    have hv := Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
    rw [hO] at hv
    simpa using hv
  exact hm.integral_comp O.toHomeomorph.measurableEmbedding F

/-- Lemma 6.2(f), with O⁻¹ in place of Oᵀ. The identity holds for every
area-preserving linear change of variables, in particular a rotation. -/
theorem convolution_scale (α c : ℝ) (ρ : ℝ → ℝ) (σ : ℝ) (hδ : 0 < δ)
    (O : Plane ≃L[ℝ] Plane) (hO : LinearMap.det O.toContinuousLinearMap.toLinearMap = 1)
    (f : Plane → ℝ) (x : Plane) :
    δ⁻¹ • O.symm (convolve (rotate O (velocity (potential α c ρ (σ / δ)))) f (δ • O x)) =
      δ ^ (-α) • convolve (velocity (potential α c ρ σ)) (fun z ↦ f (δ • O z)) x := by
  let F : Plane → Plane := fun z ↦
    f (δ • O x - z) • rotate O (velocity (potential α c ρ (σ / δ))) z
  let g : Plane → Plane := fun z ↦ f (δ • O (x - z)) • velocity (potential α c ρ σ) z
  have hs : (∫ z, F (δ • O z)) = (δ ^ 2)⁻¹ • ∫ z, F z := by
    rw [rotation_integral O hO (fun y ↦ F (δ • y)),
      Measure.integral_comp_smul_of_nonneg volume F δ (hR := hδ.le), dim]
  have ht : (∫ z, F (δ • O z)) = δ ^ (-1 - α) • O (∫ z, g z) := by
    rw [← O.integral_comp_comm g, ← integral_smul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [F, g, rotate, map_smul, O.symm_apply_apply, velocity_scale α c ρ σ hδ,
      map_sub, smul_sub]
    exact smul_comm _ _ _
  have hu := congrArg (fun y : Plane ↦ (δ ^ 2) • y) (hs.symm.trans ht)
  rw [smul_inv_smul₀ (pow_ne_zero 2 hδ.ne')] at hu
  change δ⁻¹ • O.symm (∫ z, F z) = δ ^ (-α) • ∫ z, g z
  rw [hu, map_smul, map_smul, O.symm_apply_apply, ← mul_smul, ← mul_smul,
    show δ⁻¹ * δ ^ 2 = δ by field_simp, mul_comm, ← Real.rpow_add_one hδ.ne',
    show -1 - α + 1 = -α by ring]

theorem velocity_deriv_scale (α c : ℝ) (ρ : ℝ → ℝ) (σ : ℝ) (hδ : 0 < δ) (z : Plane) :
    fderiv ℝ (velocity (potential α c ρ (σ / δ))) (δ • z) =
      δ ^ (-2 - α) • fderiv ℝ (velocity (potential α c ρ σ)) z := by
  have h : (fun z ↦ velocity (potential α c ρ (σ / δ)) (δ • z)) =
      δ ^ (-1 - α) • velocity (potential α c ρ σ) := funext (velocity_scale α c ρ σ hδ)
  have hd := congrArg (fun G ↦ fderiv ℝ G z) h
  rw [fderiv_comp_smul, fderiv_const_smul_field, Pi.smul_apply] at hd
  rw [show -2 - α = -1 - α - 1 by ring, Real.rpow_sub_one hδ.ne',
    div_eq_inv_mul (δ ^ (-1 - α)) δ, mul_smul, ← hd, inv_smul_smul₀ hδ.ne']

end Scaling

section Uniform

open scoped Topology

theorem radius_pos {z : Plane} (hz : z ≠ 0) : 0 < radius z :=
  (norm_pos_iff.mpr hz).trans_le (norm_le_radius z)

theorem radius_le (z : Plane) : radius z ≤ 2 * ‖z‖ := by
  have hf : |z.1| ≤ ‖z‖ := norm_fst_le z
  have hs : |z.2| ≤ ‖z‖ := norm_snd_le z
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h1 := sq_le_sq.mpr (hf.trans (le_abs_self _))
  have h2 := sq_le_sq.mpr (hs.trans (le_abs_self _))
  nlinarith [sq_nonneg ‖z‖]

/-- Normalize to unit Euclidean radius. The effective reciprocal cutoff is
then at most two unless the kernel already vanishes. -/
private theorem uniform_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ) (F : ℝ → Plane → E)
    (hc : ∀ σ z, z ≠ 0 → ContinuousAt (Function.uncurry F) (σ,z))
    (hs : ∀ σ z, 1 < σ * ‖z‖ → F σ z = 0)
    (hscale : ∀ σ {δ : ℝ}, 0 < δ → ∀ z, F (σ / δ) (δ • z) = δ ^ p • F σ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 0 ≤ σ → ∀ z : Plane, z ≠ 0 → ‖F σ z‖ ≤ C * radius z ^ p := by
  let S := {z | radius z = 1}
  have hS : IsCompact S := by
    refine (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset
      (isClosed_eq (show Continuous radius by unfold radius; fun_prop) continuous_const) ?_
    intro z hz
    exact mem_closedBall_zero_iff.mpr ((norm_le_radius z).trans_eq hz)
  have hcont : ContinuousOn (Function.uncurry F) (Icc 0 2 ×ˢ S) := by
    rintro ⟨σ,z⟩ ⟨_,hz⟩
    apply (hc σ z _).continuousWithinAt
    rintro rfl
    simp [S, radius] at hz
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hcont
  refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, ?_⟩
  intro σ hσ z hz
  have hr := radius_pos hz
  by_cases hcut : 1 < σ * ‖z‖
  · rw [hs σ z hcut, norm_zero]
    positivity
  let u := (radius z)⁻¹ • z
  have hu : radius u = 1 := by
    rw [show u = (radius z)⁻¹ • z from rfl, radius_smul (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  have ht : σ * radius z ≤ 2 := by
    calc
      _ ≤ σ * (2 * ‖z‖) := mul_le_mul_of_nonneg_left (radius_le z) hσ
      _ = 2 * (σ * ‖z‖) := by ring
      _ ≤ 2 := by linarith
  have hw : ‖F (σ * radius z) u‖ ≤ C :=
    hC (σ * radius z, u) ⟨⟨mul_nonneg hσ hr.le, ht⟩, hu⟩
  have he := hscale (σ * radius z) hr u
  rw [mul_div_cancel_right₀ _ hr.ne', show radius z • u = z from smul_inv_smul₀ hr.ne' z] at he
  rw [he, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hw.trans (le_max_right _ _)) (Real.rpow_nonneg hr.le _)

variable (α c : ℝ) {ρ : ℝ → ℝ}

/-- Joint smoothness away from zero in the reciprocal length and the space variable. -/
private theorem potential_smooth (hρ : ContDiff ℝ 2 ρ) (σ : ℝ) (z : Plane) (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (Function.uncurry (potential α c ρ)) (σ,z) := by
  have he : z.1 ^ 2 + z.2 ^ 2 ≠ 0 := by
    intro h
    have := radius_pos hz
    simp [radius, h] at this
  have hr : ContDiffAt ℝ 2 (fun y : ℝ × Plane ↦ radius y.2) (σ,z) :=
    (show ContDiffAt ℝ 2 (fun y : ℝ × Plane ↦ y.2.1 ^ 2 + y.2.2 ^ 2) (σ,z) by
      fun_prop).sqrt he
  have hp := hr.rpow_const_of_ne (p := -α) (radius_pos hz).ne'
  unfold Function.uncurry potential
  exact (show ContDiffAt ℝ 2
    (fun y : ℝ × Plane ↦ ρ (y.1 * y.2.1) * ρ (y.1 * y.2.2) * c) (σ,z) by fun_prop).mul hp

private theorem velocity_smooth (hρ : ContDiff ℝ 2 ρ) (σ : ℝ) (z : Plane) (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry (fun s ↦ velocity (potential α c ρ s))) (σ,z) := by
  have hc : ContDiffAt ℝ 1
      (fun w : ℝ × Plane ↦ fderiv ℝ (potential α c ρ w.1) w.2) (σ,z) := by
    refine ContDiffAt.fderiv_succ (f := fun w : ℝ × Plane ↦ potential α c ρ w.1)
      (g := Prod.snd) ?_ (by fun_prop)
    rw [one_add_one_eq_two]
    exact (potential_smooth α c hρ σ z hz).comp (g := Function.uncurry (potential α c ρ))
      (f := fun w : (ℝ × Plane) × Plane ↦ (w.1.1,w.2)) ((σ,z),z)
      (show ContDiffAt ℝ 2 (fun w : (ℝ × Plane) × Plane ↦ (w.1.1,w.2)) ((σ,z),z) by fun_prop)
  exact (hc.clm_apply (contDiffAt_const (c := ((0,1) : Plane)))).neg.prodMk
    (hc.clm_apply (contDiffAt_const (c := ((1,0) : Plane))))

private theorem gradient_continuous (hρ : ContDiff ℝ 2 ρ) (σ : ℝ) (z : Plane) (hz : z ≠ 0) :
    ContinuousAt (Function.uncurry (fun s ↦ fderiv ℝ (velocity (potential α c ρ s)))) (σ,z) := by
  have hc : ContDiffAt ℝ 0
      (fun w : ℝ × Plane ↦ fderiv ℝ (velocity (potential α c ρ w.1)) w.2) (σ,z) := by
    refine ContDiffAt.fderiv_succ (f := fun w : ℝ × Plane ↦ velocity (potential α c ρ w.1))
      (g := Prod.snd) ?_ (by fun_prop)
    exact (velocity_smooth α c hρ σ z hz).comp ((σ,z),z)
      (show ContDiffAt ℝ 1 (fun w : (ℝ × Plane) × Plane ↦ (w.1.1,w.2)) ((σ,z),z) by fun_prop)
  exact hc.continuousAt

private theorem support_potential (hs : ∀ t, 1 < |t| → ρ t = 0)
    (σ : ℝ) (z : Plane) (hz : 1 < σ * ‖z‖) :
    potential α c ρ σ =ᶠ[𝓝 z] 0 := by
  filter_upwards [(show Continuous (fun w : Plane ↦ σ * ‖w‖) by fun_prop).continuousAt
    |>.eventually (lt_mem_nhds hz)] with w hw
  have h : 1 < σ * ‖w‖ := hw
  have hσ : 0 ≤ σ := by
    by_contra! hσ
    linarith [mul_nonpos_of_nonpos_of_nonneg hσ.le (norm_nonneg w)]
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, mul_max_of_nonneg _ _ hσ] at h
  rcases lt_max_iff.mp h with h | h
  · have he := hs (σ * w.1) (by rw [abs_mul, abs_of_nonneg hσ]; exact h)
    simp [potential, he]
  · have he := hs (σ * w.2) (by rw [abs_mul, abs_of_nonneg hσ]; exact h)
    simp [potential, he]

theorem velocity_support (hs : ∀ t, 1 < |t| → ρ t = 0)
    (σ : ℝ) (z : Plane) (hz : 1 < σ * ‖z‖) :
    velocity (potential α c ρ σ) =ᶠ[𝓝 z] 0 := by
  filter_upwards [(support_potential α c hs σ z hz).fderiv (𝕜 := ℝ)] with w hw
  simp [velocity, hw]

/-- The first two bounds of Lemma 6.2(b), simultaneously for all cutoffs,
including σ = 0. Only two derivatives of the fixed profile are needed. -/
theorem velocity_bounds (hρ : ContDiff ℝ 2 ρ) (hs : ∀ t, 1 < |t| → ρ t = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 0 ≤ σ → ∀ z : Plane, z ≠ 0 →
      ‖velocity (potential α c ρ σ) z‖ ≤ C * singular α z ∧
      ‖fderiv ℝ (velocity (potential α c ρ σ)) z‖ ≤ C * radius z ^ (-2 - α) := by
  obtain ⟨C,hC,hb⟩ := uniform_bound (-1 - α) (fun σ ↦ velocity (potential α c ρ σ))
    (fun σ z hz ↦ (velocity_smooth α c hρ σ z hz).continuousAt)
    (fun σ z hz ↦ (velocity_support α c hs σ z hz).eq_of_nhds)
    (fun σ _ hδ ↦ velocity_scale α c ρ σ hδ)
  obtain ⟨D,hD,hd⟩ := uniform_bound (-2 - α) (fun σ ↦ fderiv ℝ (velocity (potential α c ρ σ)))
    (gradient_continuous α c hρ)
    (fun σ z hz ↦ by rw [(velocity_support α c hs σ z hz).fderiv_eq, fderiv_zero, Pi.zero_apply])
    (fun σ _ hδ ↦ velocity_deriv_scale α c ρ σ hδ)
  refine ⟨max C D, lt_max_of_lt_left hC, fun σ hσ z hz ↦ ⟨?_, ?_⟩⟩
  · exact (hb σ hσ z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (radius_pos hz).le _))
  · exact (hd σ hσ z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (radius_pos hz).le _))

theorem velocity_contDiffOn (hρ : ContDiff ℝ 2 ρ) (σ : ℝ) :
    ContDiffOn ℝ 1 (velocity (potential α c ρ σ)) ({0}ᶜ : Set Plane) := by
  intro z hz
  exact ((velocity_smooth α c hρ σ z hz).comp z
    (show ContDiffAt ℝ 1 (fun t : Plane ↦ (σ,t)) z by fun_prop)).contDiffWithinAt

theorem velocity_measurable (hρ : ContDiff ℝ 2 ρ) (σ : ℝ) :
    Measurable (velocity (potential α c ρ σ)) := by
  exact (velocity_contDiffOn α c hρ σ).continuousOn.measurable_of_countable_compl (by simp)

private theorem ae_ne_origin : ∀ᵐ z : Plane, z ≠ 0 := by
  simp [ae_iff]

/-- The velocity kernel is locally integrable, with no requirement at the origin. -/
theorem velocity_locallyIntegrable (hα : 0 < α) (h1 : α < 1) (hρ : ContDiff ℝ 2 ρ)
    (hs : ∀ t, 1 < |t| → ρ t = 0) {σ : ℝ} (hσ : 0 ≤ σ) :
    LocallyIntegrable (velocity (potential α c ρ σ)) := by
  obtain ⟨C,hC,hb⟩ := velocity_bounds α c hρ hs
  refine locallyIntegrable_of_norm_le_rpow (C := C) (α := 1 + α)
    (by rw [dim]; norm_num) (by rw [dim]; norm_num; linarith)
    ?_ (velocity_measurable α c hρ σ).aestronglyMeasurable
  filter_upwards [ae_ne_origin] with z hz
  rw [show -(1 + α) = -1 - α by ring]
  exact (hb σ hσ z hz).1.trans (mul_le_mul_of_nonneg_left (singular_le_maxNorm hα z) hC.le)

/-- Every finite cutoff has an integrable kernel on the whole plane, as used in
Lemma 5.10 for the early transport problem. -/
theorem velocity_integrable (hα : 0 < α) (h1 : α < 1) (hρ : ContDiff ℝ 2 ρ)
    (hs : ∀ t, 1 < |t| → ρ t = 0) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (velocity (potential α c ρ σ)) := by
  apply (velocity_locallyIntegrable α c hα h1 hρ hs hσ.le
    |>.integrableOn_isCompact (isCompact_closedBall 0 (1 / σ))).integrable_of_forall_notMem_eq_zero
  intro z hz
  have ht := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hz)
  exact (velocity_support α c hs σ z (by rw [mul_comm]; exact (div_lt_iff₀ hσ).mp ht)).eq_of_nhds

/-- Lemma 6.2(c) for the actual cutoff velocities with a common constant for
all finite cutoffs, and for the uncut case when ρ(0) = 1. -/
theorem planar_velocity_bound (hα : 0 < α) (h1 : α < 1) (hρ : ContDiff ℝ 2 ρ)
    (hs : ∀ t, 1 < |t| → ρ t = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ : ℝ, 0 ≤ σ → ∀ (f : Plane → ℝ) (B : ℝ),
      Integrable f → 0 ≤ B → (∀ᵐ z, ‖f z‖ ≤ B) → ∀ x : Plane,
      Integrable (fun z ↦ f (x-z) • velocity (potential α c ρ σ) z) ∧
      ‖convolve (velocity (potential α c ρ σ)) f x‖ ≤ D *
        (B ^ ((1 + α) / 2) * (∫ z, ‖f z‖) ^ ((1 - α) / 2)) := by
  obtain ⟨C,hC,hb⟩ := velocity_bounds α c hρ hs
  have : 0 < 1 - α := sub_pos.mpr h1
  refine ⟨C * (8 / (1 - α) + 1), by positivity, fun σ hσ f B hf hB hbd x ↦ ?_⟩
  refine convolution_bound hα h1 (velocity_measurable α c hρ σ).aestronglyMeasurable
    hC.le ?_ hf hB hbd x
  filter_upwards [ae_ne_origin] with z hz
  exact (hb σ hσ z hz).1

/-- Central symmetry of the potential gives oddness of the velocity kernel. -/
theorem velocity_odd (hρ : ∀ t, ρ (-t) = ρ t) (σ : ℝ) (z : Plane) :
    velocity (potential α c ρ σ) (-z) = -velocity (potential α c ρ σ) z := by
  have he : (fun w : Plane ↦ potential α c ρ σ ((-1 : ℝ) • w)) = potential α c ρ σ := by
    ext w
    simp [potential, radius, hρ]
  have hd := congrArg (fun G ↦ fderiv ℝ G z) he
  rw [fderiv_comp_smul, neg_one_smul, neg_one_smul] at hd
  have hn := congrArg Neg.neg hd
  rw [neg_neg] at hn
  ext <;> simp [velocity, hn]

/-- Equivalence of the convolution conventions in §§5 and 6. -/
theorem convolve_eq (k : Plane → Plane) (f : Plane → ℝ) (x : Plane) :
    convolve k f x = ∫ z, f z • k (x - z) := by
  simpa [convolve] using integral_sub_left_eq_self (fun z ↦ f z • k (x - z)) volume x

end Uniform

section Holder

/-- Radial tail measure in the max norm, used on the far region in 6.2(d). -/
def tail (α t : ℝ) (z : Plane) : ℝ :=
  (Ioi t).indicator (fun u ↦ u ^ (-2 - α)) ‖z‖

theorem tail_nonneg (α t : ℝ) (z : Plane) : 0 ≤ tail α t z := by
  unfold tail
  by_cases h : ‖z‖ ∈ Ioi t
  · rw [indicator_of_mem h]
    exact Real.rpow_nonneg (norm_nonneg _) _
  · rw [indicator_of_notMem h]

theorem tail_integral (hα : 0 < α) (hr : 0 < r) :
    Integrable (tail α r) ∧ ∫ z, tail α r z = 8 / α * r ^ (-α) := by
  let F : ℝ → ℝ := (Ioi r).indicator (fun u ↦ u ^ (-2 - α))
  have hpair : (fun u : ℝ ↦ u ^ (2 - 1 : ℕ) • F u) =
      (Ioi r).indicator (fun u ↦ u ^ (-1 - α)) := by
    funext u
    by_cases h : u ∈ Ioi r
    · simp only [F, indicator_of_mem h, Nat.reduceSub, pow_one, smul_eq_mul]
      have hu : 0 < u := hr.trans h
      calc
        _ = u ^ (1 : ℝ) * u ^ (-2 - α) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hu, show 1 + (-2 - α) = -1 - α by ring]
    · simp [F, indicator_of_notMem h]
  constructor
  · change Integrable (fun z : Plane ↦ F ‖z‖)
    rw [integrable_fun_norm_addHaar volume (f := F), dim, hpair]
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt (by linarith) hr)).integrableOn
  · change (∫ z : Plane, F ‖z‖) = _
    rw [integral_fun_norm_addHaar volume F, dim, unit_square, hpair,
      setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right (Ioi_subset_Ioi hr.le),
      integral_Ioi_rpow_of_lt (by linarith) hr, show -1 - α + 1 = -α by ring,
      nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring

/-- Integral on the square of half-width R, in the convention of §6. -/
def boxConvolve (R : ℝ) (k : Plane → Plane) (f : Plane → ℝ) (x : Plane) : Plane :=
  ∫ z in closedBall (0 : Plane) R, f z • k (x - z)

variable {k : Plane → Plane} {f : Plane → ℝ} {C B R A : ℝ}

/-- The symmetry argument in Lemma 6.2(d). -/
theorem boxConvolve_odd (he : ∀ y, f (-y) = f y) (ho : ∀ y, k (-y) = -k y)
    (R : ℝ) (x : Plane) : boxConvolve R k f (-x) = -boxConvolve R k f x := by
  let D := closedBall (0 : Plane) R
  let g := D.indicator (fun z : Plane ↦ f z • k (-x - z))
  have h : (fun z ↦ g (-z)) = -(D.indicator (fun z : Plane ↦ f z • k (x - z))) := by
    funext z
    have hn : -x - -z = -(x-z) := by abel
    have heq : k (-x - -z) = -k (x - z) := by rw [hn, ho]
    simp only [g, D, indicator, heq, he, Pi.neg_apply, mem_closedBall_zero_iff,
      norm_neg, smul_neg]
    split <;> simp
  unfold boxConvolve
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  change (∫ z, g z) = _
  rw [← integral_neg_eq_self g volume]
  have heq := congrArg (fun p : Plane → Plane ↦ ∫ z, p z) h
  simpa [Pi.neg_apply, integral_neg, D] using heq

/-- The gain of one power of distance on the far field follows from
the derivative bound on a ball disjoint from the singularity. -/
private theorem far_diff (hα : 0 < α) (hC : 0 ≤ C)
    (hk : ∀ z, z ≠ 0 → ‖z‖ ≤ R + A → DifferentiableAt ℝ k z ∧
      ‖fderiv ℝ k z‖ ≤ C * radius z ^ (-2 - α))
    {x z : Plane} (hx : 0 < ‖x‖) (hA : ‖x‖ ≤ A) (hR : ‖z‖ ≤ R) (hz : 2 * ‖x‖ ≤ ‖z‖) :
    ‖k (x - z) - k (-z)‖ ≤ (C * (1 / 2 : ℝ) ^ (-2 - α) * ‖x‖) * tail α ‖x‖ z := by
  let D := closedBall (-z) ‖x‖
  have hr : 0 < ‖z‖ / 2 := by linarith
  have hD (w : Plane) (hw : w ∈ D) : ‖z‖ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ R + A := by
    have hd := mem_closedBall.mp hw
    rw [dist_eq_norm] at hd
    have h := abs_le.mp ((abs_norm_sub_norm_le w (-z)).trans hd)
    rw [norm_neg] at h
    constructor <;> linarith
  have hu (w : Plane) (hw : w ∈ D) := hk w (norm_pos_iff.mp (hr.trans_le (hD w hw).1)) (hD w hw).2
  have hb (w : Plane) (hw : w ∈ D) : ‖fderiv ℝ k w‖ ≤ C * (‖z‖ / 2) ^ (-2 - α) := by
    apply (hu w hw).2.trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr ((hD w hw).1.trans (norm_le_radius w)) (by linarith)) hC
  have hmem : x - z ∈ D := by
    rw [show D = closedBall (-z) ‖x‖ from rfl, mem_closedBall, dist_eq_norm,
      show x - z - -z = x by abel]
  have h := (convex_closedBall (-z) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw ↦ (hu w hw).1) hb (mem_closedBall_self hx.le) hmem
  rw [show x - z - -z = x by abel] at h
  refine h.trans_eq ?_
  rw [tail, indicator_of_mem (show ‖z‖ ∈ Ioi ‖x‖ by exact (by linarith : ‖x‖ < ‖z‖)),
    show ‖z‖ / 2 = 1 / 2 * ‖z‖ by ring, Real.mul_rpow (by norm_num) (norm_nonneg _)]
  ring

private theorem box_integrable (hα : 0 < α) (h1 : α < 1) (hC : 0 ≤ C)
    (hm : Measurable k) (hsize : ∀ z, ‖z‖ ≤ R + A → ‖k z‖ ≤ C * singular α z)
    (hf : AEStronglyMeasurable f (volume.restrict (closedBall 0 R)))
    (hB : ∀ᵐ z ∂volume.restrict (closedBall 0 R), ‖f z‖ ≤ B)
    {x : Plane} (hA : ‖x‖ ≤ A) :
    IntegrableOn (fun z ↦ f z • k (x - z)) (closedBall 0 R) := by
  have hk : IntegrableOn (fun z ↦ k (x - z)) (closedBall 0 R) := by
    refine (((near_integrable h1 (R + A + 1)).comp_sub_left x).const_mul C).integrableOn.mono'
      (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_closedBall] with z hz
    have hr := mem_closedBall_zero_iff.mp hz
    have hw : ‖x-z‖ ≤ R + A := by linarith [norm_sub_le x z]
    simp only [near, indicator_of_mem (mem_ball_zero_iff.mpr
      (show ‖x-z‖ < R + A + 1 by linarith))]
    exact (hsize _ hw).trans (mul_le_mul_of_nonneg_left (singular_le_maxNorm hα _) hC)
  exact hk.bdd_smul B hf hB

/-- The near and far estimates in Lemma 6.2(d), locally on the period cell.
The support radius R and observation radius A enter only in the domain of the
kernel bounds. For the torus take R = π and A = π/2. -/
theorem boxConvolve_difference (hα : 0 < α) (h1 : α < 1) (hC : 0 ≤ C)
    (hm : Measurable k) (hsize : ∀ z, ‖z‖ ≤ R + A → ‖k z‖ ≤ C * singular α z)
    (hk : ∀ z, z ≠ 0 → ‖z‖ ≤ R + A → DifferentiableAt ℝ k z ∧
      ‖fderiv ℝ k z‖ ≤ C * radius z ^ (-2 - α))
    (hf : AEStronglyMeasurable f (volume.restrict (closedBall 0 R)))
    (hB : 0 ≤ B) (hbd : ∀ᵐ z ∂volume.restrict (closedBall 0 R), ‖f z‖ ≤ B)
    {x : Plane} (hA : ‖x‖ ≤ A) :
    ‖boxConvolve R k f x - boxConvolve R k f 0‖ ≤
      B * C * (2 * (8 / (1-α)) * 3 ^ (1-α) + (1/2 : ℝ) ^ (-2-α) * (8/α)) * ‖x‖ ^ (1-α) := by
  by_cases hx : x = 0
  · rw [hx, sub_self, norm_zero]
    have : 0 < 1-α := by linarith
    positivity
  have ht := norm_pos_iff.mpr hx
  let D := closedBall (0 : Plane) R
  let b := (1/2 : ℝ) ^ (-2-α)
  have hb : 0 ≤ b := by unfold b; positivity
  let H := fun z : Plane ↦ near α (3 * ‖x‖) (x-z) + near α (3 * ‖x‖) (-z)
  let J := fun z : Plane ↦ b * ‖x‖ * tail α ‖x‖ z
  have hN := near_integrable h1 (3 * ‖x‖)
  have hT := tail_integral hα ht
  have hH : Integrable H := (hN.comp_sub_left x).add (hN.comp_neg)
  have hJ : Integrable J := hT.1.const_mul _
  have hH0 (z : Plane) : 0 ≤ H z := add_nonneg (near_nonneg _ _ _) (near_nonneg _ _ _)
  have hJ0 (z : Plane) : 0 ≤ J z := mul_nonneg (mul_nonneg hb ht.le) (tail_nonneg _ _ _)
  have hdiff (z : Plane) (hz : z ∈ D) : ‖k (x-z) - k (-z)‖ ≤ C * (H z + J z) := by
    have hR := mem_closedBall_zero_iff.mp hz
    rcases lt_or_ge ‖z‖ (2 * ‖x‖) with h | h
    · have hxz := norm_sub_le x z
      have hs (w : Plane) (hw : ‖w‖ < 3 * ‖x‖) (hd : ‖w‖ ≤ R + A) :
          ‖k w‖ ≤ C * near α (3 * ‖x‖) w := by
        rw [near, indicator_of_mem (mem_ball_zero_iff.mpr hw)]
        exact (hsize w hd).trans (mul_le_mul_of_nonneg_left (singular_le_maxNorm hα w) hC)
      have hneg := norm_neg z
      rw [mul_add C]
      apply le_add_of_le_of_nonneg _ (mul_nonneg hC (hJ0 z))
      unfold H
      rw [mul_add C]
      exact (norm_sub_le _ _).trans (add_le_add (hs (x-z) (by linarith) (by linarith))
        (hs (-z) (by linarith) (by linarith)))
    · rw [mul_add C]
      refine le_add_of_nonneg_of_le (mul_nonneg hC (hH0 z))
        ((far_diff hα hC hk ht hA hR h).trans_eq ?_)
      unfold J b
      ring
  have hg := (hH.add hJ).const_mul (B*C)
  have hbound : ∀ᵐ z ∂volume.restrict D, ‖f z • k (x-z) - f z • k (0-z)‖ ≤
      B*C * (H + J) z := by
    filter_upwards [self_mem_ae_restrict measurableSet_closedBall, hbd] with z hz h
    rw [← smul_sub, norm_smul, zero_sub, mul_assoc, Pi.add_apply]
    exact mul_le_mul h (hdiff z hz) (norm_nonneg _) hB
  unfold boxConvolve
  rw [← integral_sub (box_integrable hα h1 hC hm hsize hf hbd hA)
    (box_integrable hα h1 hC hm hsize hf hbd (x := 0) (by rw [norm_zero]; exact ht.le.trans hA))]
  refine (norm_integral_le_of_norm_le hg.integrableOn hbound).trans
    ((setIntegral_le_integral hg (.of_forall (fun z ↦
      mul_nonneg (mul_nonneg hB hC) (add_nonneg (hH0 z) (hJ0 z))))).trans_eq ?_)
  have hHi : (∫ z, H z) = 2 * (8/(1-α)) * (3 * ‖x‖) ^ (1-α) := by
    unfold H
    rw [integral_add (hN.comp_sub_left x) (hN.comp_neg), integral_sub_left_eq_self,
      integral_neg_eq_self, near_integral h1 (by positivity)]
    ring
  have hJi : (∫ z, J z) = b * (8/α) * ‖x‖ ^ (1-α) := by
    unfold J
    rw [integral_const_mul, hT.2, sub_eq_add_neg 1 α, Real.rpow_add ht, Real.rpow_one]
    ring
  rw [integral_const_mul, integral_add' hH hJ, hHi, hJi, Real.mul_rpow (by norm_num) ht.le]
  unfold b
  ring

end Holder

end Gsqg.Kernel
