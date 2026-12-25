module

public import Gsqg.FrozenDerivative
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-!
# Frequency smoothness in the supremum norm, (fr:kernels)(iv)

A bounded continuous Gaussian is integrated in the Banach space C_b itself.
Differentiation in the squared frequency raises the exponent of the time
weight by one. This also gives pointwise lower bounds on the derivative.
-/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Real Topology ContDiff BoundedContinuousFunction

namespace Gsqg.FrozenKernel

variable {α κ t u p r : ℝ}

private theorem gaussian_inc (ht : 0 < t) (htu : t ≤ u) (v : ℝ) :
    0 ≤ D v u - D v t ∧ D v u - D v t ≤ (u-t)/t := by
  have hu := ht.trans_le htu
  have hr : 0 ≤ v^2/4/u := by positivity
  have hz : 0 ≤ (u-t)/t := div_nonneg (sub_nonneg.mpr htu) ht.le
  constructor
  · exact sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg
      (div_le_div_of_nonneg_left (by positivity) ht htu)))
  have hm : D v u * (v^2/4/u) ≤ 1 := by
    unfold D
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
    linarith [add_one_le_exp (v^2/4/u)]
  have he : D v t = D v u * exp (-(v^2/4/u * ((u-t)/t))) := by
    rw [D, D, ← exp_add]
    congr 1
    field_simp
    ring
  rw [he]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-(v^2/4/u * ((u-t)/t)))) (D_pos v u).le
  linarith [mul_le_mul_of_nonneg_right hm hz]

def gaussian (t : ℝ) : ℝ →ᵇ ℝ :=
  if h : 0 < t then BoundedContinuousFunction.ofNormedAddCommGroup (fun v => D v t)
    (by unfold D; fun_prop) 1 (fun v => by
      rw [Real.norm_of_nonneg (D_pos v t).le]; exact D_le_one h v)
  else 0

theorem gaussian_apply (ht : 0 < t) (v : ℝ) : gaussian t v = D v t := by
  rw [gaussian, dite_eq_left ht]
  rfl

theorem gaussian_norm (ht : 0 < t) : ‖gaussian t‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro v
  rw [gaussian_apply ht, Real.norm_of_nonneg (D_pos v t).le]
  exact D_le_one ht v

theorem gaussian_continuous : ContinuousOn gaussian (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  apply ContinuousAt.continuousWithinAt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh : Tendsto (fun u : ℝ => |u-t|/(t/2)) (𝓝 t) (𝓝 0) := by
    have hf : Continuous (fun u : ℝ => |u-t|/(t/2)) := by fun_prop
    simpa using hf.tendsto t
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [Ioi_mem_nhds (show t/2 < t by linarith)] with u hu
  have hu' : t/2 < u := hu
  have hp := (half_pos ht').trans hu'
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro v
  rw [sub_apply, gaussian_apply hp, gaussian_apply ht', Real.norm_eq_abs]
  rcases le_total t u with h|h
  · obtain ⟨h0,h1⟩ := gaussian_inc ht' h v
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr h) (half_pos ht') (by linarith))
  · obtain ⟨h0,h1⟩ := gaussian_inc hp h v
    rw [abs_sub_comm, abs_sub_comm u t, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr h) (half_pos ht') hu'.le)

def laplaceVector (p r t : ℝ) := (t ^ (p-1) * exp (-(r*t))) • gaussian t

def laplaceMap (p r : ℝ) : ℝ →ᵇ ℝ := ∫ t in Ioi 0, laplaceVector p r t

private theorem vector_meas (p r : ℝ) :
    AEStronglyMeasurable (laplaceVector p r) (volume.restrict (Ioi 0)) := by
  exact ((show Measurable (fun t : ℝ => t ^ (p-1) * exp (-(r*t))) from by
    fun_prop).aestronglyMeasurable.smul (gaussian_continuous.aestronglyMeasurable measurableSet_Ioi))

theorem vector_norm (ht : 0 < t) (p r : ℝ) :
    ‖laplaceVector p r t‖ ≤ t ^ (p-1) * exp (-(r*t)) := by
  have hn : 0 ≤ t ^ (p-1) * exp (-(r*t)) := by positivity
  rw [laplaceVector, norm_smul, Real.norm_of_nonneg hn]
  exact mul_le_of_le_one_right hn (gaussian_norm ht)

theorem vector_int (hp : 0 < p) (hr : 0 < r) :
    IntegrableOn (laplaceVector p r) (Ioi 0) := by
  refine (HeatKernel.laplace hp hr).1.mono' (vector_meas p r) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht using vector_norm ht p r

theorem laplaceMap_apply (hp : 0 < p) (hr : 0 < r) (v : ℝ) :
    laplaceMap p r v = ∫ t : ℝ in Ioi 0, t ^ (p-1) * exp (-(r*t)) * D v t := by
  let L : (ℝ →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ v
  change L (∫ t in Ioi 0, laplaceVector p r t) = _
  rw [← L.integral_comp_comm (vector_int hp hr).integrable]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [laplaceVector, map_smul, smul_eq_mul]
  exact congrArg _ (gaussian_apply ht v)

private theorem vector_deriv (ht : 0 < t) (p r : ℝ) :
    HasDerivAt (fun x => laplaceVector p x t) (-laplaceVector (p+1) r t) r := by
  have hd := ((((hasDerivAt_id' r).mul_const t).neg.exp).const_mul
    (t ^ (p-1))).smul_const (gaussian t)
  unfold laplaceVector
  convert hd using 1
  simp only [add_sub_cancel_right, Pi.neg_apply, mul_neg, neg_smul, Real.rpow_sub_one ht.ne']
  congr 2
  field_simp

theorem laplaceMap_deriv (hp : 0 < p) (hr : 0 < r) :
    HasDerivAt (laplaceMap p) (-laplaceMap (p+1) r) r := by
  have hi := (HeatKernel.laplace (show 0 < p+1 by linarith) (half_pos hr)).1
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := laplaceVector p) (F' := fun x t => -laplaceVector (p+1) x t)
    (bound := fun t : ℝ => t ^ (p+1-1) * exp (-(r/2*t)))
    (Ioi_mem_nhds (show r/2 < r by linarith)) (Eventually.of_forall (vector_meas p))
    (vector_int hp hr).integrable (vector_meas (p+1) r).neg
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ x ∈ Ioi (r/2),
      ‖-laplaceVector (p+1) x t‖ ≤ t ^ (p+1-1) * exp (-(r/2*t)) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht x hx
    rw [norm_neg]
    exact (vector_norm ht _ _).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_of_lt hx) (le_of_lt ht))))
      (rpow_nonneg (le_of_lt ht) _))
  have he := (h hb hi.integrable (by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht x _
    exact vector_deriv ht _ _)).2
  rw [integral_neg] at he
  exact he

theorem laplaceMap_smooth (hp : 0 < p) : ContDiffOn ℝ ∞ (laplaceMap p) (Ioi 0) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing p with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun _ hr => (laplaceMap_deriv hp hr).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun _ hr => (laplaceMap_deriv hp hr).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih (show 0 < p+1 by linarith)).neg.congr fun _ hr => (laplaceMap_deriv hp hr).deriv

theorem laplaceMap_int (hp : 0 < p) (hr : 0 < r) (v : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (p-1) * exp (-(r*t)) * D v t) (Ioi 0) := by
  refine (HeatKernel.laplace hp hr).1.mono' (by unfold D; fun_prop) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  have hn := mul_nonneg (rpow_nonneg (le_of_lt ht) (p-1)) (exp_pos (-(r*t))).le
  rw [Real.norm_of_nonneg (mul_nonneg hn (D_pos _ _).le)]
  exact mul_le_of_le_one_right hn (D_le_one ht _)

theorem laplaceMap_pos (hp : 0 < p) (hr : 0 < r) (v : ℝ) :
    0 < laplaceMap p r v := by
  rw [laplaceMap_apply hp hr]
  exact positive (laplaceMap_int hp hr v) fun t ht =>
    mul_pos (mul_pos (rpow_pos_of_pos ht _) (exp_pos _)) (D_pos _ _)

theorem laplaceMap_antitone (hp : 0 < p) (hr : 0 < r) :
    AntitoneOn (laplaceMap p r) (Ici 0) := by
  intro i hi j hj hij
  rw [laplaceMap_apply hp hr, laplaceMap_apply hp hr]
  refine setIntegral_mono_on (laplaceMap_int hp hr j) (laplaceMap_int hp hr i) measurableSet_Ioi ?_
  intro t ht
  exact mul_le_mul_of_nonneg_left ((D_strictAntiOn ht).antitoneOn hi hj hij)
    (mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le)

/-- On (0,∞) this is exactly κ ↦ Gκ as a C_b(ℝ)-valued function. -/
def Gmap (α κ : ℝ) : ℝ →ᵇ ℝ := A α • laplaceMap (s α) (κ^2)

theorem Gmap_apply (h1 : α < 1) (hk : 0 < κ) (v : ℝ) : Gmap α κ v = G α κ v := by
  rw [Gmap, smul_apply, smul_eq_mul, laplaceMap_apply (s_pos h1) (sq_pos_of_pos hk), G_eq hk]
  rfl

theorem Gmap_smooth (h1 : α < 1) : ContDiffOn ℝ ∞ (Gmap α) (Ioi 0) := by
  have h := (laplaceMap_smooth (s_pos h1)).comp
    (show ContDiffOn ℝ ∞ (fun k : ℝ => k^2) (Ioi 0) from by fun_prop)
    (fun _ hk => mem_Ioi.mpr (sq_pos_of_pos (mem_Ioi.mp hk)))
  exact (show ContDiffOn ℝ ∞ (fun _ : ℝ => A α) (Ioi 0) from contDiffOn_const).smul h

theorem G_frequency_deriv (h1 : α < 1) (hk : 0 < κ) (v : ℝ) :
    HasDerivAt (fun k => G α k v)
      (-(2*κ*A α * laplaceMap (s α + 1) (κ^2) v)) κ := by
  let L : (ℝ →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ v
  have h := ((L.hasFDerivAt.comp_hasDerivAt κ
      ((laplaceMap_deriv (s_pos h1) (sq_pos_of_pos hk)).scomp (h := fun k : ℝ => k^2) κ ((hasDerivAt_id' κ).pow 2))).const_mul (A α))
  have he : (fun k => G α k v) =ᶠ[𝓝 κ]
      fun k => A α * (L ∘ (laplaceMap (s α) ∘ fun y : ℝ => y^2)) k := by
    filter_upwards [Ioi_mem_nhds hk] with k hk'
    rw [← Gmap_apply h1 hk', Gmap, smul_apply, smul_eq_mul]
    rfl
  rw [he.hasDerivAt_iff]
  convert h using 1
  rw [map_smul, map_neg, smul_eq_mul]
  change _ = A α * (_ * -(laplaceMap (s α + 1) (κ^2) v))
  norm_num
  ring

def frequencyConstant (α v : ℝ) := 2*A α * laplaceMap (s α + 1) 1 v

theorem frequencyConstant_pos (h1 : α < 1) (v : ℝ) : 0 < frequencyConstant α v :=
  mul_pos (mul_pos zero_lt_two (A_pos h1))
    (laplaceMap_pos (by linarith [s_pos h1]) zero_lt_one v)

theorem frequencyConstant_antitone (h1 : α < 1) :
    AntitoneOn (frequencyConstant α) (Ici 0) := by
  intro i hi j hj hij
  exact mul_le_mul_of_nonneg_left (laplaceMap_antitone (by linarith [s_pos h1] : 0 < s α + 1)
    zero_lt_one hi hj hij) (mul_pos zero_lt_two (A_pos h1)).le

theorem G_frequency_scaled (h1 : α < 1) (hk : 0 < κ) (v : ℝ) :
    -deriv (fun k => G α k v) κ = frequencyConstant α (κ*|v|) * κ ^ (α-2) := by
  have hp : 0 < s α + 1 := by linarith [s_pos h1]
  have he := rescale hk (s α + 1) |v| (fun u => exp (-u))
  rw [show (fun k => G α k v) = fun k => G α k |v| by
        funext k; rw [G_abs], (G_frequency_deriv h1 hk |v|).deriv, neg_neg, frequencyConstant,
    laplaceMap_apply hp (sq_pos_of_pos hk), laplaceMap_apply hp zero_lt_one, he]
  simp only [one_mul]
  have hs : κ ^ (α-2) = κ ^ (-2 * (s α + 1)) * κ := by
    rw [← Real.rpow_add_one hk.ne', show -2 * (s α + 1) + 1 = α-2 by unfold s; ring]
  rw [hs]
  ring

theorem G_frequency_upper (h1 : α < 1) (hk : 0 < κ) (v : ℝ) :
    0 < -deriv (fun k => G α k v) κ ∧
      -deriv (fun k => G α k v) κ ≤ frequencyConstant α 0 * κ ^ (α-2) := by
  rw [G_frequency_scaled h1 hk]
  have hp := rpow_pos_of_pos hk (α-2)
  exact ⟨mul_pos (frequencyConstant_pos h1 _) hp,
    mul_le_mul_of_nonneg_right (frequencyConstant_antitone h1 (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr (mul_nonneg hk.le (abs_nonneg _))) (mul_nonneg hk.le (abs_nonneg _))) hp.le⟩

theorem G_frequency_lower (h1 : α < 1) (hk : 0 < κ) {v ρ : ℝ} (hv : κ*|v| ≤ ρ) :
    frequencyConstant α ρ * κ ^ (α-2) ≤ -deriv (fun k => G α k v) κ := by
  rw [G_frequency_scaled h1 hk]
  have hx := mul_nonneg hk.le (abs_nonneg v)
  exact mul_le_mul_of_nonneg_right (frequencyConstant_antitone h1
    (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hv)) hv) (rpow_nonneg hk.le _)

end Gsqg.FrozenKernel
