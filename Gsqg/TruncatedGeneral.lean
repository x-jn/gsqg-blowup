module

public import Gsqg.KernelTailGeneral
public import Gsqg.TruncatedDrift
public import Gsqg.KernelInfinity
public import Gsqg.FrozenVertical
public import Gsqg.GraphFront
public import Gsqg.Schur

@[expose] public section

/-!
# Finite and infinite horizontal kernels, Lemma (nl:Gk)

The estimates for the vertical increments need only a measurable window,
including its plateau and range. Kernel symmetry additionally uses evenness.
The rapid decay of the constant term uses a smooth even cutoff. Subtracting the
constant at v = 0 precedes taking the absolutely convergent tail integral.
-/

noncomputable section
open Set Real Filter MeasureTheory
open scoped Real Topology ContDiff

namespace Gsqg.TruncatedGeneral
open CauchyKernel HeatKernel FrozenKernel
open TruncatedDrift (Window)

variable {ρ : ℝ → ℝ}

variable {α d κ r v : ℝ}

/-- The actual finite-cutoff kernel, including frequency zero. -/
def finite (ρ : ℝ → ℝ) (α d κ v : ℝ) :=
  ∫ r : ℝ, cos (κ*r) * cutoff ρ d α (coefficient α) r v

def gamma (ρ : ℝ → ℝ) (α d κ : ℝ) := finite ρ α d κ 0

def tail (ρ : ℝ → ℝ) (α d κ v : ℝ) := ∫ r : ℝ, cos (κ*r) * (1-ρ (r/d)) *
    (potential α (coefficient α) r v - potential α (coefficient α) r 0)

theorem potential_zero (α r : ℝ) :
    potential α (coefficient α) r 0 = coefficient α * |r| ^ (-α) := by
  rw [potential, rpow_radius, radius, zero_pow (by norm_num : 2 ≠ 0), add_zero,
    Real.sqrt_sq_eq_abs]

theorem cutoff_zero (hρ : Window ρ) (α d r : ℝ) :
    cutoff ρ d α (coefficient α) r 0 = ρ (r/d) * (coefficient α * |r| ^ (-α)) := by
  rw [cutoff, zero_div, hρ.plateau 0 (by norm_num), mul_one, potential_zero]

theorem gamma_scale (hρ : Window ρ) (hd : 0 < d) (α κ : ℝ) :
    gamma ρ α d κ = d^(1-α) * gamma ρ α 1 (κ*d) := by
  let f := fun r => cos (κ*r) * cutoff ρ d α (coefficient α) r 0
  have h := Measure.integral_comp_mul_left f d
  rw [abs_of_pos (inv_pos.mpr hd), smul_eq_mul] at h
  change (∫ r, f r) = _
  rw [← mul_inv_cancel_left₀ hd.ne' (∫ r, f r), ← h, ← integral_const_mul,
    gamma, finite, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  dsimp only [f]
  rw [cutoff_zero hρ, cutoff_zero hρ, mul_div_cancel_left₀ _ hd.ne', div_one,
    abs_mul, abs_of_pos hd, Real.mul_rpow hd.le (abs_nonneg r), ← mul_assoc κ,
    sub_eq_add_neg 1 α, Real.rpow_add hd, Real.rpow_one]
  ring

theorem G_scale (h1 : α < 1) (hk : κ ≠ 0) (hd : 0 < d) :
    G α |κ| 0 = d^(1-α) * G α |κ*d| 0 := by
  rw [G_zero h1 (abs_pos.mpr hk), G_zero h1 (abs_pos.mpr (mul_ne_zero hk hd.ne')),
    abs_mul, abs_of_pos hd, Real.mul_rpow (abs_nonneg κ) hd.le]
  have he : d ^ (1-α) * d ^ (α-1) = 1 := by
    rw [← Real.rpow_add hd, show 1-α+(α-1) = 0 by ring, Real.rpow_zero]
  calc
    _ = g α * |κ| ^ (α-1) * (d ^ (1-α) * d ^ (α-1)) := by rw [he, mul_one]
    _ = _ := by ring

def subord (α κ v t : ℝ) :=
  t ^ ((α-3)/2) * exp (-(κ^2/(4*t))-t*v^2)

theorem subord_constant (hα : 0 < α) :
    A α * (1/4:ℝ) ^ (s α) = coefficient α / Gamma (α/2) * √π := by
  have hg := Gamma_pos_of_pos (show 0 < α/2 by positivity)
  have hp := Real.sqrt_pos.mpr pi_pos
  have he : (1/4:ℝ) ^ (s α) = 2 * 4 ^ (α/2-1) := by
    rw [one_div, ← Real.rpow_neg_eq_inv_rpow, show -(s α) = 1/2+(α/2-1) by unfold s; ring,
      Real.rpow_add (by norm_num : (0:ℝ) < 4), ← Real.sqrt_eq_rpow,
      Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num) |>.mpr (by norm_num : (4:ℝ) = 2^2)]
  rw [A, he, HeatKernel.coefficient]
  rw [show π = (√π)^2 from (Real.sq_sqrt pi_pos.le).symm]
  simp only [Real.sqrt_sq hp.le]
  field_simp

theorem subordination (hα : 0 < α) (h1 : α < 1) (hk : κ ≠ 0) (v : ℝ) :
    IntegrableOn (subord α κ v) (Ioi 0) ∧
    G α |κ| v = coefficient α / Gamma (α/2) * √π * ∫ t in Ioi 0, subord α κ v t := by
  have hs := integral_comp_mul_left_Ioi' (density α |κ| v) 0
    (show (0:ℝ) < 1/4 by norm_num)
  rw [mul_zero, smul_eq_mul, ← integral_comp_rpow_Ioi _ (show (-1:ℝ) ≠ 0 by norm_num)] at hs
  have he : G α |κ| v = coefficient α / Gamma (α/2) * √π * ∫ t in Ioi 0, subord α κ v t := by
    rw [G_eq (abs_pos.mpr hk), ← hs, ← subord_constant hα, mul_assoc (A α)]
    apply congrArg (fun x => A α * x)
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : 0 < t := ht
    have hp : (0:ℝ) < 1/4 := by norm_num
    rw [abs_neg, abs_one, one_mul, smul_eq_mul, density, F, D, sq_abs,
      Real.mul_rpow hp.le (Real.rpow_nonneg ht'.le _), ← Real.rpow_mul ht'.le,
      Real.rpow_neg_one, subord]
    have hx : -(κ^2*(1/4*t⁻¹)) + -(v^2/4/(1/4*t⁻¹)) = -(κ^2/(4*t))-t*v^2 := by
      field_simp
      ring
    have hu : t ^ ((α-3)/2) = t ^ (-1-1 : ℝ) * t ^ (-1*(s α-1)) := by
      rw [← Real.rpow_add ht', show -1-1+ -1*(s α-1) = (α-3)/2 by unfold s; ring]
    have hz : (1/4:ℝ) ^ (s α) = (1/4:ℝ) ^ (s α - 1) * (1/4) := by
      rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
    rw [← hx, Real.exp_add, hu, hz]
    ring
  refine ⟨?_,he⟩
  by_contra h
  rw [integral_undef h, mul_zero] at he
  exact (G_pos h1 (abs_pos.mpr hk) v).ne' he

theorem cos_abs (κ r : ℝ) : cos (|κ| * r) = cos (κ*r) := by
  rcases le_total 0 κ with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_mul, cos_neg]

theorem finite_int (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1) (hd : 0 < d) (v : ℝ) :
    Integrable (fun r => cutoff ρ d α (coefficient α) r v) := by
  have hi := KernelInfinity.truncated_integrable hα h1 hd.le v 0
  simp only [zero_mul, cos_zero, mul_one, KernelInfinity.plane, KernelInfinity.coeff] at hi
  have hm : Measurable (fun r => ρ (r/d) * ρ (v/d)) :=
    (hρ.measurable.comp (by fun_prop)).mul measurable_const
  have he : (fun r => cutoff ρ d α (coefficient α) r v) =
      (Icc (-d) d).indicator (fun r => cutoff ρ d α (coefficient α) r v) := by
    symm
    apply indicator_eq_self.mpr
    intro r hr
    by_contra h
    have hr' : 1 ≤ |r/d| := by
      rw [abs_div, abs_of_pos hd, one_le_div hd]
      exact le_of_not_ge (fun hu => h (abs_le.mp hu))
    exact hr (show cutoff ρ d α (coefficient α) r v = 0 from by
      rw [cutoff, hρ.support _ hr', zero_mul, zero_mul])
  rw [he]
  apply IntegrableOn.integrable_indicator _ measurableSet_Icc
  exact hi.integrable.bdd_mul (c := 1) hm.aestronglyMeasurable (.of_forall fun r => by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hρ.bound _)).trans
      (hρ.bound _))

theorem finite_cos_int (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1) (hd : 0 < d) (κ v : ℝ) :
    Integrable (fun r => cos (κ*r) * cutoff ρ d α (coefficient α) r v) :=
  (finite_int hρ hα h1 hd v).bdd_mul (c := 1) (by fun_prop)
    (.of_forall fun r => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

/-- Complex normalization on the finite strip, including κ = 0. -/
theorem finite_transform (hρ : Window ρ) (hen : ∀ r, ρ (-r) = ρ r) (hα : 0 < α) (h1 : α < 1) (hd : 0 < d) (κ v : ℝ) :
    KernelExpansion.transform (cutoff ρ d α (coefficient α)) κ v = finite ρ α d κ v := by
  have he (r : ℝ) : cutoff ρ d α (coefficient α) (-r) v =
      cutoff ρ d α (coefficient α) r v := by
    simp only [cutoff, neg_div, hen, potential, neg_sq]
  rw [KernelInfinity.transform_cos (finite_int hρ hα h1 hd v) he, finite]
  simp_rw [cos_abs, mul_comm (cos _)]

theorem infinite_transform (hα : 0 < α) (h1 : α < 1) (hk : κ ≠ 0) (v : ℝ) :
    Tendsto (fun R => ∫ r in Icc (-R) R, Multilinear.phase (-(κ*r)) *
      (potential α (coefficient α) r v : ℂ)) atTop (𝓝 (↑(G α |κ| v) : ℂ)) := by
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (KernelInfinity.horizontal_limit hα h1 hk v)
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  let B := fun r v => (Icc (-R) R).indicator
    (fun r => potential α (coefficient α) r v) r
  have hi := KernelInfinity.truncated_integrable hα h1 hR v 0
  simp only [zero_mul, cos_zero, mul_one] at hi
  have hi' : Integrable (fun r => B r v) := hi.integrable_indicator measurableSet_Icc
  have he (r : ℝ) : B (-r) v = B r v := by
    have hmem : -r ∈ Icc (-R) R ↔ r ∈ Icc (-R) R := by
      rw [mem_Icc, mem_Icc, ← abs_le, ← abs_le, abs_neg]
    by_cases h : r ∈ Icc (-R) R
    · simp only [B, indicator_of_mem h, indicator_of_mem (hmem.mpr h), potential, neg_sq]
    · simp only [B, indicator_of_notMem h, indicator_of_notMem (mt hmem.mp h)]
  have heq := KernelInfinity.transform_cos (B := B) hi' he κ
  unfold KernelExpansion.transform at heq
  dsimp only [Function.comp_def, KernelInfinity.plane, KernelInfinity.coeff]
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  refine Eq.trans ?_ (heq.symm.trans ?_)
  · apply congrArg Complex.ofReal
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : r ∈ Icc (-R) R <;> simp [B, hr]
  · apply integral_congr_ae
    filter_upwards with r
    by_cases hr : r ∈ Icc (-R) R <;> simp [B, hr]

theorem infinite_mass (h1 : α < 1) (hk : κ ≠ 0) :
    Integrable (G α |κ|) ∧ (∫ v, G α |κ| v) = |κ|^(α-2) :=
  FrozenVertical.mass_G h1 (abs_pos.mpr hk)

theorem finite_even (hen : ∀ r, ρ (-r) = ρ r) (α d κ v : ℝ) : finite ρ α d κ (-v) = finite ρ α d κ v := by
  simp only [finite, cutoff, neg_div, hen, potential, neg_sq]

theorem finite_frequency_even (α d κ v : ℝ) : finite ρ α d (-κ) v = finite ρ α d κ v := by
  simp only [finite, neg_mul, cos_neg]

private theorem cos_difference (hα : 0 < α) (h1 : α < 1) (κ v : ℝ) :
    (∫ r, cos (κ*r) * KernelInfinity.subtracted α r v) =
      G α |κ| v - G α |κ| 0 := by
  by_cases hk : κ = 0
  · subst κ
    simp only [zero_mul, cos_zero, one_mul, abs_zero, G_origin, sub_zero,
      KernelInfinity.subtracted_eq, KernelInfinity.plane, KernelInfinity.coeff]
    have h := (KernelExpansion.horizontal_zero hα h1 v).2
    rw [G_zero_mode hα h1, neg_mul, ← h, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun _ => (neg_sub _ _).symm)
  have he (r : ℝ) : KernelInfinity.subtracted α (-r) v = KernelInfinity.subtracted α r v := by
    simp only [KernelInfinity.subtracted_eq, KernelInfinity.plane, potential, neg_sq]
  have h := KernelInfinity.transform_subtracted hα h1 hk v
  rw [KernelInfinity.transform_cos (KernelInfinity.subtracted_integrable hα h1 v) he,
    Complex.ofReal_inj] at h
  simp_rw [mul_comm (cos _)]
  simpa only [cos_abs] using h

/-- Exact difference formula valid even at κ = 0, using the renormalized
zero mode on the right. -/
theorem finite_difference (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (hv : |v| ≤ 4) :
    finite ρ α d κ v - gamma ρ α d κ =
      ∫ r, cos (κ*r) * ρ (r/d) * KernelInfinity.subtracted α r v := by
  have hd' : 0 < d := by linarith
  rw [gamma, finite, finite, ← integral_sub (finite_cos_int hρ hα h1 hd' κ v)
    (finite_cos_int hρ hα h1 hd' κ 0)]
  refine integral_congr_ae (.of_forall fun r => ?_)
  dsimp only
  rw [cutoff_eq _ _ _ hρ.plateau hd hv,
    cutoff_eq _ _ _ hρ.plateau hd (by norm_num : |(0:ℝ)| ≤ 4),
    KernelInfinity.subtracted_eq, KernelInfinity.plane, KernelInfinity.plane, KernelInfinity.coeff]
  ring

theorem tail_eq (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ) (hv : |v| ≤ 4) :
    finite ρ α d κ v - G α |κ| v - gamma ρ α d κ + G α |κ| 0 = -tail ρ α d κ v := by
  have hi := KernelInfinity.subtracted_integrable hα h1 v
  have hi₁ : Integrable (fun r => cos (κ*r) * KernelInfinity.subtracted α r v) :=
    hi.bdd_mul (c := 1) (by fun_prop)
      (.of_forall fun r => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have hi₂ : Integrable (fun r => cos (κ*r) * ρ (r/d) * KernelInfinity.subtracted α r v) := by
    refine hi.bdd_mul (c := 1) ((show Measurable (fun r => cos (κ*r)) by fun_prop).mul
      (hρ.measurable.comp (by fun_prop))).aestronglyMeasurable ?_
    filter_upwards with r
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hρ.bound _)).trans (abs_cos_le_one _)
  rw [show finite ρ α d κ v - G α |κ| v - gamma ρ α d κ + G α |κ| 0 =
      -(G α |κ| v - G α |κ| 0 - (finite ρ α d κ v - gamma ρ α d κ)) by ring,
    ← cos_difference hα h1, finite_difference hρ hα h1 hd κ hv, ← integral_sub hi₁ hi₂, tail]
  congr 1
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only [KernelInfinity.subtracted_eq, KernelInfinity.plane, KernelInfinity.coeff]
  ring

/-- The zeroth order estimate has the exact full-line constant. -/
theorem finite_holder (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (hv : |v| ≤ 4) : |finite ρ α d κ v - gamma ρ α d κ| ≤ C α * |v| ^ (1-α) := by
  have hi := KernelInfinity.subtracted_integrable hα h1 v
  have he : (∫ r, ‖KernelInfinity.subtracted α r v‖) = C α * |v| ^ (1-α) := by
    simpa only [KernelInfinity.subtracted_eq, KernelInfinity.plane, KernelInfinity.coeff,
      potential, rpow_radius, radius, Kernel.radius] using FrozenTransform.horizontal_zero_abs hα h1 v
  rw [finite_difference hρ hα h1 hd κ hv, ← he, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hi.norm
  filter_upwards with r
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_right (abs_nonneg _) (hρ.bound _)).trans (abs_cos_le_one _))

/-- The one-dimensional horizontal majorant used also in Schur's estimate. -/
def major (α d r : ℝ) := Schur.tail α d (r,0)

def cost (α : ℝ) := 2 * 2 ^ (α+1) / (α+1)

theorem major_mass (hα : 0 < α) (hd : 8 ≤ d) :
    Integrable (major α d) ∧ (∫ r, major α d r) = cost α * d ^ (-1-α) := by
  have h : Integrable (Schur.oneSide α d) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -α-2 < -1)
      (by linarith : 0 < d/2)).integrable_indicator measurableSet_Ioi
  refine ⟨h.add h.comp_neg, ?_⟩
  unfold major Schur.tail
  rw [integral_add h h.comp_neg, integral_neg_eq_self]
  unfold Schur.oneSide cost
  rw [integral_indicator measurableSet_Ioi,
    integral_Ioi_rpow_of_lt (by linarith : -α-2 < -1) (by linarith : 0 < d/2),
    show -α - 2 + 1 = -1 - α by ring,
    Real.div_rpow (by linarith : 0 ≤ d) (by norm_num : (0:ℝ) ≤ 2),
    show -1 - α = -(α+1) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) (α+1)]
  field_simp
  ring

def mask (ρ : ℝ → ℝ) (d κ r : ℝ) := cos (κ*r) * (1-ρ (r/d))

theorem mask_le (hρ : Window ρ) (d κ r : ℝ) : |mask ρ d κ r| ≤ 1 := by
  rw [mask, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hρ.range _).2)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (hρ.range _).1)).trans
    (abs_cos_le_one _)

theorem mask_zero (hρ : Window ρ) (hd : 8 ≤ d) (hr : |r| ≤ d/2) (κ : ℝ) : mask ρ d κ r = 0 := by
  have hp : 0 < d := by linarith
  have h : |r/d| ≤ 1/2 := by rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]; linarith
  rw [mask, hρ.plateau _ h, sub_self, mul_zero]

/-- At degree zero retain the point subtraction. It disappears only after
the first derivative. -/
def row (α : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, v, r => KernelInfinity.subtracted α r v
  | n+1, v, r => iteratedDeriv (n+1) (potential α (coefficient α) r) v

def jet (ρ : ℝ → ℝ) (α d κ : ℝ) (n : ℕ) (v r : ℝ) := mask ρ d κ r * row α n v r

def jetCost (α : ℝ) (n : ℕ) := 9 * coefficient α + 2 * coefficient α * n.factorial * 4^n

theorem jetCost_pos (hα : 0 < α) (h1 : α < 1) (n : ℕ) : 0 < jetCost α n := by
  have hc := coefficient_pos hα h1
  unfold jetCost
  positivity

theorem jet_meas (hρ : Window ρ) (α d κ : ℝ) (n : ℕ) (v : ℝ) : Measurable (jet ρ α d κ n v) := by
  have hm : Measurable (mask ρ d κ) := by
    unfold mask
    have h : Measurable ρ := hρ.measurable
    fun_prop
  refine hm.mul (show Measurable (fun r => row α n v r) from ?_)
  cases n with
  | zero =>
    simp only [row, KernelInfinity.subtracted_eq, KernelInfinity.plane, potential]
    fun_prop
  | succ n =>
    simp only [row]
    have ht := CauchyKernel.derivative_measurable α (HeatKernel.coefficient α) (n+1)
    have hu := ht.comp (f := fun r : ℝ => (r,v)) (by fun_prop)
    exact hu

theorem jet_deriv (α d κ : ℝ) (n : ℕ) (v : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun u => jet ρ α d κ n u r) (jet ρ α d κ (n+1) v r) v := by
  have hne : (r,v) ≠ (0,0) := fun h => hr (congrArg Prod.fst h)
  have hd := (potential_iterated_differentiable α (coefficient α) n hne).hasDerivAt
  unfold jet
  apply HasDerivAt.const_mul
  cases n with
  | zero =>
    simp only [row, KernelInfinity.subtracted_eq, KernelInfinity.plane, KernelInfinity.coeff,
      Nat.zero_add, iteratedDeriv_one]
    exact (potential_hasDerivAt α (coefficient α) hne).differentiableAt.hasDerivAt.sub_const _
  | succ n =>
    simp only [row]
    rw [iteratedDeriv_succ (n := n+1)]
    exact hd

private theorem jet_le (hρ : Window ρ) {Y : ℝ} {n : ℕ} (hd : 8 ≤ d) (hY : 0 ≤ Y) (κ : ℝ)
    (hr : 4 ≤ |r| → |row α n v r| ≤ Y * |r|^(-α-2)) :
    ‖jet ρ α d κ n v r‖ ≤ Y * major α d r := by
  rw [jet, Real.norm_eq_abs]
  rcases le_or_gt |r| (d/2) with h|h
  · rw [mask_zero hρ hd h κ, zero_mul, abs_zero]
    exact mul_nonneg hY (Schur.tail_nonneg α hd (r,0))
  · rw [major, Schur.tail_on (z := (r,0)) hd h, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mask_le hρ d κ r)).trans (hr (by linarith))

/-- The n=1 bound on the enlarged open slab comes from the exact derivative.
All orders n≥2 follow from the Cauchy bound. -/
theorem jet_bound_succ (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (n : ℕ) (hv : |v| ≤ 4) (r : ℝ) :
    ‖jet ρ α d κ (n+1) v r‖ ≤ jetCost α (n+1) * major α d r := by
  have hc := coefficient_pos hα h1
  refine jet_le hρ hd (jetCost_pos hα h1 _).le κ (fun hr => ?_)
  have hp : 0 < |r| := by linarith
  have hne : (r,v) ≠ (0,0) := fun h => (abs_pos.mp hp) (congrArg Prod.fst h)
  rw [row, jetCost]
  rcases n with _|n
  · rw [iteratedDeriv_one, (potential_hasDerivAt α _ hne).deriv, abs_mul, abs_mul, abs_mul,
      abs_neg, abs_of_pos hα, abs_of_pos hc,
      abs_of_nonneg (Real.rpow_nonneg (by unfold radius; positivity) _)]
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_nonpos hp (abs_first_le_radius r v)
      (by linarith)) (Real.rpow_nonneg (by unfold radius; positivity) _) (by positivity)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1.le hc.le)
      (abs_nonneg v)).trans ?_
    norm_num
    nlinarith
  · refine (vertical_bound (n+1+1) hα h1 hc.le hne).trans ?_
    apply mul_le_mul (le_add_of_nonneg_left (by positivity)) _ (by unfold radius; positivity)
      (by positivity)
    refine (Real.rpow_le_rpow_of_nonpos hp (abs_first_le_radius r v)
      (by push_cast; linarith : -α - ((n+1+1:ℕ):ℝ) ≤ 0)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)

theorem jet_bound (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (n : ℕ) (hv : |v| ≤ 3) (r : ℝ) :
    ‖jet ρ α d κ n v r‖ ≤ jetCost α n * major α d r := by
  cases n with
  | succ n => exact jet_bound_succ hρ hα h1 hd κ n (by linarith) r
  | zero =>
    have hc := (coefficient_pos hα h1).le
    refine jet_le hρ hd (jetCost_pos hα h1 _).le κ (fun hr => ?_)
    rw [row, KernelInfinity.subtracted_eq, KernelInfinity.plane, KernelInfinity.plane,
      KernelInfinity.coeff]
    exact (difference_far hα h1 hc hr hv).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity))

theorem jet_int (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (n : ℕ) (hv : |v| ≤ 4) : Integrable (jet ρ α d κ n v) := by
  cases n with
  | zero =>
    have hi := KernelInfinity.subtracted_integrable hα h1 v
    refine hi.norm.mono' (jet_meas hρ α d κ 0 v).aestronglyMeasurable (.of_forall fun r => ?_)
    rw [jet, row, norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (mask_le hρ d κ r)
  | succ n =>
    exact ((major_mass hα hd).1.const_mul (jetCost α (n+1))).mono'
      (jet_meas hρ α d κ (n+1) v).aestronglyMeasurable
      (.of_forall (jet_bound_succ hρ hα h1 hd κ n hv))


theorem integrate_jet_deriv (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (n : ℕ) (hv : |v| < 4) :
    HasDerivAt (fun u => ∫ r, jet ρ α d κ n u r) (∫ r, jet ρ α d κ (n+1) v r) v := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := jet ρ α d κ n) (F' := jet ρ α d κ (n+1))
    (bound := fun r => jetCost α (n+1) * major α d r)
    (continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hv))
    (.of_forall fun u => (jet_meas hρ α d κ n u).aestronglyMeasurable)
    (jet_int hρ hα h1 hd κ n hv.le)
    (jet_meas hρ α d κ (n+1) v).aestronglyMeasurable
    (.of_forall fun r u hu => jet_bound_succ hρ hα h1 hd κ n (le_of_lt hu) r)
    ((major_mass hα hd).1.const_mul _) ?_).2
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with r hr u _
  exact jet_deriv α d κ n u hr

theorem tail_jet (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (n : ℕ) (hv : |v| < 4) :
    iteratedDeriv n (tail ρ α d κ) v = ∫ r, jet ρ α d κ n v r := by
  induction n generalizing v with
  | zero =>
    simp only [iteratedDeriv_zero, tail, jet, row, mask, KernelInfinity.subtracted_eq,
      KernelInfinity.plane, KernelInfinity.coeff]
  | succ n ih =>
    have he : iteratedDeriv n (tail ρ α d κ) =ᶠ[𝓝 v] fun u => ∫ r, jet ρ α d κ n u r := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hv)] with u hu
      exact ih hu
    rw [iteratedDeriv_succ, he.deriv_eq, (integrate_jet_deriv hρ hα h1 hd κ n hv).deriv]

theorem tail_bound (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d κ v : ℝ, 8 ≤ d → |v| ≤ 3 →
      |iteratedDeriv n (tail ρ α d κ) v| ≤ C * d ^ (-1-α) := by
  have hc : 0 < cost α := by unfold cost; positivity
  refine ⟨_, mul_pos (jetCost_pos hα h1 n) hc, fun d κ v hd hv => ?_⟩
  rw [tail_jet hρ hα h1 hd κ n (by linarith : |v| < 4), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((major_mass hα hd).1.const_mul (jetCost α n))
    (.of_forall (jet_bound hρ hα h1 hd κ n hv))).trans_eq ?_
  rw [integral_const_mul, (major_mass hα hd).2, mul_assoc]

/-- (nl:Gdiff hρ) with constants independent of both frequency and scale. -/
theorem Gdiff (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d κ v : ℝ, 8 ≤ d → |v| ≤ 3 →
      |iteratedDeriv n (fun w => finite ρ α d κ w - G α |κ| w - gamma ρ α d κ + G α |κ| 0) v|
        ≤ C * d ^ (-1-α) := by
  obtain ⟨Y,hY,h⟩ := tail_bound hρ hα h1 n
  refine ⟨Y,hY,fun d κ v hd hv => ?_⟩
  have he : (fun w => finite ρ α d κ w - G α |κ| w - gamma ρ α d κ + G α |κ| 0)
      =ᶠ[𝓝 v] -tail ρ α d κ := by
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (show |v| < 4 by linarith))] with w hw
    exact tail_eq hρ hα h1 hd κ (le_of_lt hw)
  rw [he.iteratedDeriv_eq, iteratedDeriv_neg, abs_neg]
  exact h d κ v hd hv


theorem finite_deriv (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (hv : |v| < 4) (hv' : v ≠ 0) :
    HasDerivAt (finite ρ α d κ) (deriv (G α |κ|) v - deriv (tail ρ α d κ) v) v := by
  have ht := integrate_jet_deriv hρ hα h1 hd κ 0 hv
  simp only [jet, row, mask, KernelInfinity.subtracted_eq, KernelInfinity.plane,
    KernelInfinity.coeff] at ht
  have htt : HasDerivAt (tail ρ α d κ) (deriv (tail ρ α d κ) v) v :=
    ht.differentiableAt.hasDerivAt
  have hg := (GraphFront.slope_both hα h1 (abs_nonneg κ) hv').1
  refine ((hg.sub htt).add_const (gamma ρ α d κ - G α |κ| 0)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hv)] with w hw
  rw [Pi.sub_apply]
  linarith [tail_eq hρ hα h1 hd κ (le_of_lt hw)]

/-- (nl:Gk)(b). The same constant works for both cutoffs, and the finite
estimate itself admits κ = 0. -/
theorem vertical_estimate (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ κ v : ℝ, |v| ≤ 3 →
      |G α |κ| v - G α |κ| 0| ≤ L * |v|^(1-α) ∧
      (v ≠ 0 → |deriv (G α |κ|) v| ≤ L * |v|^(-α)) ∧
      ∀ d : ℝ, 8 ≤ d → |finite ρ α d κ v - gamma ρ α d κ| ≤ L * |v|^(1-α) ∧
      (v ≠ 0 → |deriv (finite ρ α d κ) v| ≤ L * |v|^(-α)) := by
  obtain ⟨Y,hY,hy⟩ := tail_bound hρ hα h1 1
  have hc := C_pos hα h1
  let L := C α + Y * 3^α
  have hl : C α ≤ L := le_add_of_nonneg_right (by positivity)
  have hle : (1-α)*C α ≤ C α := by nlinarith
  refine ⟨L,hc.trans_le hl,fun κ v hv => ⟨?_,?_,fun d hd => ⟨?_,?_⟩⟩⟩
  · have he := G_holder hα h1 (abs_nonneg κ) v 0
    rw [sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_right hl (by positivity))
  · intro hv'
    exact (GraphFront.slope_both hα h1 (abs_nonneg κ) hv').2.trans
      (mul_le_mul_of_nonneg_right (hle.trans hl) (by positivity))
  · exact (finite_holder hρ hα h1 hd κ (by linarith : |v| ≤ 4)).trans
      (mul_le_mul_of_nonneg_right hl (by positivity))
  · intro hv'
    rw [(finite_deriv hρ hα h1 hd κ (by linarith) hv').deriv, show L = C α + Y * 3^α from rfl, add_mul]
    refine (abs_sub _ _).trans (add_le_add
      ((GraphFront.slope_both hα h1 (abs_nonneg κ) hv').2.trans
        (mul_le_mul_of_nonneg_right hle (by positivity))) ?_)
    have h := hy d κ v hd hv
    rw [iteratedDeriv_one] at h
    refine h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ d) (by linarith)) hY.le |>.trans ?_)
    rw [mul_assoc, Real.rpow_neg (abs_nonneg _), ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((one_le_div (rpow_pos_of_pos (abs_pos.mpr hv') _)).mpr
      (Real.rpow_le_rpow (abs_nonneg _) hv hα.le)) hY.le

def unitMass (ρ : ℝ → ℝ) (α : ℝ) :=
  ∫ r, ‖cutoff ρ 1 α (coefficient α) r 0‖

theorem unitMass_nonneg (α : ℝ) : 0 ≤ unitMass ρ α := integral_nonneg (fun _ => norm_nonneg _)

theorem gamma_unit (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1) (κ : ℝ) :
    |gamma ρ α 1 κ| ≤ unitMass ρ α := by
  rw [gamma, finite, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (finite_int hρ hα h1 zero_lt_one 0).norm
  filter_upwards with r
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)

theorem gamma_small_unit (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1) (hk : κ ≠ 0) (hs : |κ| ≤ 1) :
    |κ|^(1-α) * |gamma ρ α 1 κ - G α |κ| 0| ≤ unitMass ρ α + g α := by
  have hp := abs_pos.mpr hk
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (rpow_nonneg hp.le (1-α))).trans ?_
  rw [mul_add, abs_of_pos (G_pos h1 hp _), G_zero h1 hp, mul_left_comm _ (g α),
    ← Real.rpow_add hp, show 1-α+(α-1) = 0 by ring, Real.rpow_zero, mul_one]
  exact add_le_add_left ((mul_le_of_le_one_left (abs_nonneg _)
    (Real.rpow_le_one hp.le hs (by linarith))).trans (gamma_unit hρ hα h1 κ)) _

/-- All qualitative assertions and both exact normalizations of (nl:Gk)(a).
The absolute value of the frequency implements the negative-frequency
extension, and the vertical mass constant is exactly one. -/
theorem infinite_properties (hα : 0 < α) (h1 : α < 1) (hk : κ ≠ 0) :
    Continuous (G α |κ|) ∧
    (∀ v, G α |-κ| v = G α |κ| v) ∧ (∀ v, G α |κ| (-v) = G α |κ| v) ∧
    (∀ v, 0 < G α |κ| v) ∧
    (∀ v w, |v| ≤ |w| → G α |κ| w ≤ G α |κ| v) ∧
    G α |κ| 0 = g α * |κ| ^ (α-1) ∧ (∫ v, G α |κ| v) = |κ| ^ (α-2) := by
  have hp := abs_pos.mpr hk
  refine ⟨G_continuous hα h1 hp.le, fun v => by rw [abs_neg], G_even _ _,
    G_pos h1 hp, ?_, G_zero h1 hp, (infinite_mass h1 hk).2⟩
  intro v w hvw
  rw [← G_abs α |κ| w, ← G_abs α |κ| v]
  exact G_antitoneOn hα h1 hp.le (mem_Ici.mpr (abs_nonneg v)) (mem_Ici.mpr (abs_nonneg w)) hvw

/-- Continuity at the singular height does not use differentiability of
the untruncated kernel there. -/
theorem finite_continuousAt (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (hv : |v| < 4) : ContinuousAt (finite ρ α d κ) v := by
  have ht := (integrate_jet_deriv hρ hα h1 hd κ 0 hv).continuousAt
  simp only [jet, row, mask, KernelInfinity.subtracted_eq, KernelInfinity.plane,
    KernelInfinity.coeff] at ht
  have ht' : ContinuousAt (tail ρ α d κ) v := ht
  have hg := (G_continuous hα h1 (abs_nonneg κ)).continuousAt (x := v)
  refine ((hg.sub ht').add (continuousAt_const (y := gamma ρ α d κ - G α |κ| 0))).congr ?_
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hv)] with w hw
  simp only [Pi.add_apply, Pi.sub_apply]
  linarith [tail_eq hρ hα h1 hd κ (le_of_lt hw)]

/-- The tail and the difference after restoring the constant are smooth
across the singular height. The cutoff may be merely measurable. -/
theorem tail_smooth (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1)
    (hd : 8 ≤ d) (κ : ℝ) :
    ContDiffOn ℝ ∞ (tail ρ α d κ) {v | |v| < 4} := by
  let H := fun n v => ∫ r, jet ρ α d κ n v r
  have he : ∀ m n : ℕ, ContDiffOn ℝ m (H n) {v | |v| < 4} := by
    intro m
    induction m with
    | zero =>
      intro n
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun _ hv =>
        (integrate_jet_deriv hρ hα h1 hd κ n hv).continuousAt.continuousWithinAt
    | succ m ih =>
      intro n
      rw [Nat.cast_succ,
        contDiffOn_succ_iff_deriv_of_isOpen (isOpen_lt continuous_abs continuous_const)]
      refine ⟨fun _ hv =>
        (integrate_jet_deriv hρ hα h1 hd κ n hv).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      exact (ih (n+1)).congr fun _ hv => (integrate_jet_deriv hρ hα h1 hd κ n hv).deriv
  rw [contDiffOn_infty]
  intro m
  exact (he m 0).congr (fun v hv => by
    simpa only [iteratedDeriv_zero] using tail_jet hρ hα h1 hd κ 0 (show |v| < 4 from hv))

theorem Gdiff_smooth (hρ : Window ρ) (hα : 0 < α) (h1 : α < 1)
    (hd : 8 ≤ d) (κ : ℝ) :
    ContDiffOn ℝ ∞
      (fun w => finite ρ α d κ w - G α |κ| w - gamma ρ α d κ + G α |κ| 0) {v | |v| < 4} :=
  (tail_smooth hρ hα h1 hd κ).neg.congr fun _ hv => tail_eq hρ hα h1 hd κ (le_of_lt hv)

theorem gamma_weighted_unit (hρ : Window ρ) (hsmooth : ContDiff ℝ ∞ ρ)
    (hen : ∀ x, ρ (-x) = ρ x) (hα : 0 < α) (h1 : α < 1) (N : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ κ : ℝ, κ ≠ 0 →
      (1+|κ|)^N * (|κ|^(1-α) * |gamma ρ α 1 κ - G α |κ| 0|) ≤ L := by
  obtain ⟨Y,hY,hy⟩ := KernelTailGeneral.high_unit hsmooth hen hρ.plateau hρ.support hα h1 N
  have hm := unitMass_nonneg (ρ := ρ) α
  have hg := g_pos h1
  refine ⟨2^N * (unitMass ρ α + g α + Y), by positivity, fun k hk => ?_⟩
  rcases le_total |k| 1 with hs|hs
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      ((gamma_small_unit hρ hα h1 hk hs).trans (le_add_of_nonneg_right hY.le))
      (by positivity) (by positivity)
  · have hpow : |k|^(1-α) ≤ |k| :=
      (Real.rpow_le_rpow_of_exponent_le hs (by linarith : 1-α ≤ 1)).trans_eq (Real.rpow_one _)
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (show 1+|k| ≤ 2*|k| by linarith) N)
      (mul_le_mul_of_nonneg_right hpow (abs_nonneg _)) (by positivity) (by positivity)).trans ?_
    rw [mul_pow, mul_assoc, ← mul_assoc (|k|^N), ← pow_succ]
    exact mul_le_mul_of_nonneg_left ((hy k hk).trans (le_add_of_nonneg_left (by positivity)))
      (by positivity)

/-- The unit-scale oscillatory estimate is transferred to every d > 0. -/
theorem gamma_weighted (hρ : Window ρ) (hsmooth : ContDiff ℝ ∞ ρ)
    (hen : ∀ x, ρ (-x) = ρ x) (hα : 0 < α) (h1 : α < 1) (N : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ d κ : ℝ, 0 < d → κ ≠ 0 →
      (1+|κ| * d)^N * (|κ|^(1-α) * |gamma ρ α d κ - G α |κ| 0|) ≤ L := by
  obtain ⟨L,hL,h⟩ := gamma_weighted_unit hρ hsmooth hen hα h1 N
  refine ⟨L,hL,fun d κ hd hk => ?_⟩
  have hh := h (κ*d) (mul_ne_zero hk hd.ne')
  rw [gamma_scale hρ hd, G_scale h1 hk hd, ← mul_sub, abs_mul, abs_of_pos (rpow_pos_of_pos hd _),
    ← mul_assoc (|κ|^(1-α)), ← Real.mul_rpow (abs_nonneg κ) hd.le]
  simpa only [abs_mul, abs_of_pos hd] using hh

/-- (nl:gdiff), in the integer convention (1 + |κ|d)⁻ᴺ. -/
theorem gdiff (hρ : Window ρ) (hsmooth : ContDiff ℝ ∞ ρ)
    (hen : ∀ x, ρ (-x) = ρ x) (hα : 0 < α) (h1 : α < 1) (N : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ d κ : ℝ, 0 < d → κ ≠ 0 →
      |gamma ρ α d κ - G α |κ| 0| ≤ L * |κ|^(α-1) * ((1+|κ| * d)^N)⁻¹ := by
  obtain ⟨L,hL,h⟩ := gamma_weighted hρ hsmooth hen hα h1 N
  refine ⟨L,hL,fun d κ hd hk => ?_⟩
  have hp := abs_pos.mpr hk
  rw [show α-1 = -(1-α) by ring, Real.rpow_neg hp.le,
    ← div_eq_mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity),
    mul_comm _ ((1+|κ| * d)^N), mul_assoc, mul_comm _ (|κ|^(1-α))]
  exact h d κ hd hk

end Gsqg.TruncatedGeneral
