module

public import Gsqg.FrontGainBounds
public import Gsqg.KernelExpansion
public import Gsqg.KernelProfile
public import Gsqg.Schur
public import Gsqg.GevreyBump
public import Gsqg.WeightedBlock

@[expose] public section

/-!
# The background drift and its finite cutoffs (nl:U)

The subtraction in the infinite strip takes place before integrating in the
horizontal coordinate. The cutoff error is a convolution on a neighbourhood
of both faces, so all vertical derivatives can be moved to the signed profile.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace Gsqg.TruncatedDrift

open KernelProfile (Signed)
open ModeLeibniz (plus minus profile)
open CauchyKernel (potential)
open HeatKernel (coefficient)
open FrozenKernel (C G)
open GevreyBump (ρ)

variable {α ε d y v : ℝ} {p χ : ℝ → ℝ}

def diff (α r v : ℝ) :=
  potential α (coefficient α) r v - potential α (coefficient α) r 0

def U (α ε : ℝ) (p : ℝ → ℝ) (y : ℝ) :=
  ∫ r : ℝ, ∫ u in profile ε, p u * diff α r (y-u)

def Ud (χ : ℝ → ℝ) (α ε d : ℝ) (p : ℝ → ℝ) (y : ℝ) :=
  ∫ r : ℝ, ∫ u in profile ε, p u * CauchyKernel.cutoff χ d α (coefficient α) r (y-u)

def g₀ (α : ℝ) := coefficient α * ∫ r : ℝ, |r| ^ (-α) - (1+r^2) ^ (-α/2)

def cU (α : ℝ) := g₀ α * ((9/5:ℝ) ^ (1-α) - (1/5:ℝ) ^ (1-α))

theorem g₀_eq (ha : 0 < α) (h1 : α < 1) : g₀ α = C α :=
  FrozenTransform.g0_eq_C ha h1

theorem g₀_pos (ha : 0 < α) (h1 : α < 1) : 0 < g₀ α := by
  rw [g₀_eq ha h1]
  exact FrozenKernel.C_pos ha h1

theorem cU_pos (ha : 0 < α) (h1 : α < 1) : 0 < cU α :=
  mul_pos (g₀_pos ha h1) (sub_pos.mpr
    (Real.rpow_lt_rpow (by norm_num) (by norm_num) (by linarith)))

theorem diff_integrable (ha : 0 < α) (h1 : α < 1) (v : ℝ) :
    Integrable (fun r => diff α r v) := by
  refine (KernelExpansion.horizontal_zero ha h1 v).1.neg.congr (ae_of_all _ fun r => ?_)
  simp only [diff, Pi.neg_apply, neg_sub]

theorem diff_integral (ha : 0 < α) (h1 : α < 1) (v : ℝ) :
    (∫ r, diff α r v) = G α 0 v := by
  unfold diff
  simp_rw [← neg_sub (potential α (coefficient α) _ 0)]
  rw [integral_neg, (KernelExpansion.horizontal_zero ha h1 v).2,
    FrozenKernel.G_zero_mode ha h1, neg_mul]

theorem diff_norm (ha : 0 < α) (h1 : α < 1) (v : ℝ) :
    (∫ r, ‖diff α r v‖) = C α * |v| ^ (1-α) := by
  simpa only [diff, potential, CauchyKernel.rpow_radius, CauchyKernel.radius, Kernel.radius]
    using FrozenTransform.horizontal_zero_abs ha h1 v

theorem profile_support (hp : Signed ε p) : tsupport p ⊆ profile ε :=
  closure_minimal (fun y hy => by_contra fun h => hy (hp.supported y h))
    (ModeLeibniz.compact ε).isClosed

theorem profile_compact (hp : Signed ε p) : HasCompactSupport p :=
  (ModeLeibniz.compact ε).of_isClosed_subset isClosed_closure (profile_support hp)

theorem pow_continuous (h1 : α < 1) (y : ℝ) :
    Continuous (fun u => |y-u| ^ (1-α)) :=
  (continuous_const.sub continuous_id).abs.rpow_const (fun _ => Or.inr (by linarith))

/-- Absolute convergence on the product, before invoking Fubini. -/
theorem U_integrable (ha : 0 < α) (h1 : α < 1) (hp : Signed ε p) (y : ℝ) :
    Integrable (fun z : ℝ × ℝ => p z.2 * diff α z.1 (y-z.2))
      (volume.prod (volume.restrict (profile ε))) := by
  have hm := hp.regular.continuous.measurable
  apply (integrable_prod_iff' (by unfold diff potential; fun_prop)).2
  refine ⟨ae_of_all _ fun u => (diff_integrable ha h1 (y-u)).const_mul (p u), ?_⟩
  simp_rw [norm_mul, integral_const_mul, diff_norm ha h1]
  exact (hp.regular.continuous.norm.mul (continuous_const.mul (pow_continuous h1 y))
    ).continuousOn.integrableOn_compact (ModeLeibniz.compact ε)

/-- The horizontal transform yields the same kernel as the frozen problem. -/
theorem U_frozen (ha : 0 < α) (h1 : α < 1) (hp : Signed ε p) (y : ℝ) :
    U α ε p y = ∫ u in profile ε, p u * G α 0 (y-u) := by
  unfold U
  rw [integral_integral_swap (U_integrable ha h1 hp y)]
  simp_rw [integral_const_mul, diff_integral ha h1]

theorem Uform (ha : 0 < α) (h1 : α < 1) (hp : Signed ε p) (y : ℝ) :
    U α ε p y = -g₀ α * ∫ u in profile ε, p u * |y-u| ^ (1-α) := by
  rw [U_frozen ha h1 hp, g₀_eq ha h1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [FrozenKernel.G_zero_mode ha h1]
  ring

theorem U_smooth (ha : 0 < α) (h1 : α < 1) (hp : Signed ε p) :
    ContDiff ℝ ∞ (U α ε p) := by
  have he : U α ε p = fun y => ∫ u, p u * G α 0 (y-u) := by
    funext y
    rw [U_frozen ha h1 hp]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun u hu => by rw [hp.supported u hu, zero_mul])
  rw [he]
  exact (profile_compact hp).contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    hp.regular (FrozenKernel.G_continuous ha h1 le_rfl).locallyIntegrable

theorem U_fold (ha : 0 < α) (h1 : α < 1) (hp : Signed ε p) (y : ℝ) :
    U α ε p y = g₀ α * ∫ u in plus ε, p u * (|y+u| ^ (1-α) - |y-u| ^ (1-α)) := by
  have hc : Continuous (fun u => p u * |y-u| ^ (1-α)) :=
    hp.regular.continuous.mul (pow_continuous h1 y)
  have hr : Continuous (fun u => p (-u) * |y- -u| ^ (1-α)) := hc.comp continuous_neg
  rw [Uform ha h1 hp, hp.split hc, plus, ← integral_add hc.integrableOn_Icc
    hr.integrableOn_Icc, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [hp.odd, sub_neg_eq_add]
  ring

theorem U_odd (ha : 0 < α) (h1 : α < 1) (hp : Signed ε p) (y : ℝ) :
    U α ε p (-y) = -U α ε p y := by
  rw [U_fold ha h1 hp, U_fold ha h1 hp, ← mul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [show -y+u = -(y-u) by ring, show -y-u = -(y+u) by ring, abs_neg, abs_neg]
  ring

theorem U_lower_plus (ha : 0 < α) (h1 : α < 1) (hp : Signed ε p) (hy : y ∈ plus ε) :
    cU α ≤ U α ε p y := by
  rw [cU, U_fold ha h1 hp]
  apply mul_le_mul_of_nonneg_left _ (g₀_pos ha h1).le
  let a := (9/5:ℝ) ^ (1-α) - (1/5:ℝ) ^ (1-α)
  have hc : Continuous (fun u => |y+u| ^ (1-α)) :=
    (continuous_const.add continuous_id).abs.rpow_const (fun _ => Or.inr (by linarith))
  have hc' := hp.regular.continuous.mul (hc.sub (pow_continuous h1 y))
  calc
    _ = ∫ u in plus ε, p u * a := by rw [integral_mul_const, hp.mass, one_mul]
    _ ≤ _ := by
      apply setIntegral_mono_on (hp.regular.continuous.integrableOn_Icc.mul_const a)
        hc'.integrableOn_Icc measurableSet_Icc
      intro u hu
      apply mul_le_mul_of_nonneg_left _ (hp.nonnegative u hu)
      have hsub : |y-u| ≤ 1/5 := abs_le.mpr (by
        constructor <;> linarith [hp.small.2, hy.1, hy.2, hu.1, hu.2])
      have hadd : 9/5 ≤ |y+u| :=
        le_trans (by linarith [hp.small.2, hy.1, hu.1]) (le_abs_self _)
      exact sub_le_sub (Real.rpow_le_rpow (by norm_num) hadd (by linarith))
        (Real.rpow_le_rpow (abs_nonneg _) hsub (by linarith))

theorem U_lower (ha : 0 < α) (h1 : α < 1) (hp : Signed ε p) (hy : y ∈ profile ε) :
    cU α ≤ Real.sign y * U α ε p y := by
  rcases hy with hy | hy
  · rw [Real.sign_of_pos (by linarith [hy.1, hp.small.2] : 0 < y), one_mul]
    exact U_lower_plus ha h1 hp hy
  · rw [Real.sign_of_neg (by linarith [hy.2, hp.small.2] : y < 0), neg_one_mul,
      ← U_odd ha h1 hp]
    exact U_lower_plus ha h1 hp ((Signed.reflect y).mp hy)

/-- Only these four properties of the cutoff enter the estimate. -/
structure Window (χ : ℝ → ℝ) : Prop where
  measurable : Measurable χ
  range : ∀ t, χ t ∈ Icc (0:ℝ) 1
  plateau : ∀ t, |t| ≤ 1/2 → χ t = 1
  support : ∀ t, 1 ≤ |t| → χ t = 0

theorem gevrey_window : Window ρ :=
  ⟨GevreyBump.measurable, GevreyBump.range, GevreyBump.cutoff.plateau,
    GevreyBump.cutoff.support⟩

theorem Window.bound (hχ : Window χ) (t : ℝ) : |χ t| ≤ 1 := by
  rw [abs_of_nonneg (hχ.range t).1]
  exact (hχ.range t).2

theorem Window.error (hχ : Window χ) (t : ℝ) : ‖χ t - 1‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hχ.range t).1], by linarith [(hχ.range t).2]⟩

/-- The difference of the finite and renormalized infinite kernels,
after the term constant in the vertical coordinate has disappeared. -/
def tail (χ : ℝ → ℝ) (α d v : ℝ) :=
  ∫ r, (χ (r/d)-1) * diff α r v

theorem tail_local (ha : 0 < α) (h1 : α < 1) (hχ : Window χ) (d : ℝ) :
    LocallyIntegrable (tail χ α d) volume := by
  have hc : Continuous (fun v : ℝ => C α * |v| ^ (1-α)) :=
    continuous_const.mul (continuous_id.abs.rpow_const (fun _ => Or.inr (by linarith)))
  have hm : Measurable (fun z : ℝ × ℝ => (χ (z.1/d)-1) * diff α z.1 z.2) := by
    have := hχ.measurable
    unfold diff potential
    fun_prop
  refine hc.locallyIntegrable.mono hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  change ‖tail χ α d v‖ ≤ ‖C α * |v| ^ (1-α)‖
  rw [← diff_norm ha h1, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  apply norm_integral_le_of_norm_le (diff_integrable ha h1 v).norm
  filter_upwards with r
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ.error _)

theorem tail_mass (ha : 0 < α) (hd : 8 ≤ d) :
    Integrable (fun r => Schur.tail α d (r,0)) ∧
      (∫ r, Schur.tail α d (r,0)) = 2 * 2 ^ (α+1) / (α+1) * d ^ (-1-α) := by
  have h : Integrable (Schur.oneSide α d) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -α-2 < -1)
      (by linarith : 0 < d/2)).integrable_indicator measurableSet_Ioi
  refine ⟨h.add h.comp_neg, ?_⟩
  unfold Schur.tail
  rw [integral_add h h.comp_neg, integral_neg_eq_self]
  unfold Schur.oneSide
  rw [integral_indicator measurableSet_Ioi,
    integral_Ioi_rpow_of_lt (by linarith : -α-2 < -1) (by linarith : 0 < d/2),
    show -α - 2 + 1 = -1 - α by ring,
    Real.div_rpow (by linarith : 0 ≤ d) (by norm_num : (0:ℝ) ≤ 2),
    show -1 - α = -(α+1) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) (α+1)]
  field_simp
  ring

def tailConst (α : ℝ) := 9 * coefficient α * (2 * 2 ^ (α+1) / (α+1))

theorem tailConst_pos (ha : 0 < α) (h1 : α < 1) : 0 < tailConst α := by
  have := HeatKernel.coefficient_pos ha h1
  unfold tailConst
  positivity

theorem tail_bound (ha : 0 < α) (h1 : α < 1) (hχ : Window χ)
    (hd : 8 ≤ d) (hv : |v| ≤ 3) :
    ‖tail χ α d v‖ ≤ tailConst α * d ^ (-1-α) := by
  rw [tailConst, mul_assoc (9 * coefficient α), ← (tail_mass ha hd).2, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((tail_mass ha hd).1.const_mul _)
  filter_upwards with r
  have hc := (HeatKernel.coefficient_pos ha h1).le
  rcases le_or_gt |r| (d/2) with hr|hr
  · have hr' : |r/d| ≤ 1/2 := by
      have hd' : 0 < d := by linarith
      rw [abs_div, abs_of_pos hd', div_le_iff₀ hd']
      linarith
    rw [hχ.plateau _ hr', sub_self, zero_mul, norm_zero]
    exact mul_nonneg (by positivity) (Schur.tail_nonneg _ hd _)
  · rw [norm_mul, Schur.tail_on (z := (r,0)) hd hr]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.error _)).trans
      (by rw [Real.norm_eq_abs]; exact CauchyKernel.difference_far ha h1 hc (by linarith) hv)

theorem offset_integrable (ha : 0 < α) (h1 : α < 1) (hχ : Window χ) (hd : 8 ≤ d) :
    Integrable (fun r => χ (r/d) * potential α (coefficient α) r 0) := by
  obtain ⟨H, hH, hb⟩ := (KernelExpansion.finite_controlled ha h1
    (HeatKernel.coefficient_pos ha h1).le hχ.measurable hχ.bound hχ.support hd).envelope
  have := hχ.measurable
  apply hH.mono' (by unfold potential; fun_prop)
  filter_upwards [hb] with r hr
  simpa only [KernelExpansion.G, sub_zero, Real.norm_eq_abs] using hr 0 (by norm_num)

theorem profile_abs (he : ε ≤ 1/10) (hy : y ∈ profile ε) : |y| ≤ 11/10 := by
  rcases hy with h|h <;> exact abs_le.mpr (by constructor <;> linarith [h.1,h.2])

/-- Fubini for the actual finite kernel and exact cancellation of the
subtracted term. The neighbourhood is larger than the closed faces. -/
theorem cutoff_formula (ha : 0 < α) (h1 : α < 1) (hp : Signed ε p)
    (hχ : Window χ) (hd : 8 ≤ d) (hy : |y| < 3/2) :
    Integrable (fun z : ℝ × ℝ =>
      p z.2 * CauchyKernel.cutoff χ d α (coefficient α) z.1 (y-z.2))
      (volume.prod (volume.restrict (profile ε))) ∧
    Ud χ α ε d p y - U α ε p y = ∫ u, tail χ α d (y-u) * p u := by
  let μ := (volume : Measure ℝ).prod (volume.restrict (profile ε))
  let A (z : ℝ × ℝ) := p z.2 * diff α z.1 (y-z.2)
  let B (z : ℝ × ℝ) := (χ (z.1/d)-1) * A z
  let b (r : ℝ) := χ (r/d) * potential α (coefficient α) r 0
  let Q (z : ℝ × ℝ) := b z.1 * p z.2
  let D (z : ℝ × ℝ) := p z.2 * CauchyKernel.cutoff χ d α (coefficient α) z.1 (y-z.2)
  have he : D = A + B + Q := by
    funext z
    simp only [D, Pi.add_apply, Q, B, A, b, diff]
    by_cases hz : z.2 ∈ profile ε
    · have hv : |y-z.2| ≤ 4 := (abs_sub _ _).trans
        (by linarith [profile_abs hp.small.2 hz])
      rw [CauchyKernel.cutoff_eq _ _ _ hχ.plateau hd hv]
      ring
    · simp [hp.supported _ hz]
  have hA : Integrable A μ := U_integrable ha h1 hp y
  have hB : Integrable B μ := by
    have := hχ.measurable
    exact hA.bdd_mul (f := fun z => χ (z.1/d)-1)
      (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun _ => hχ.error _)
  have hQ : Integrable Q μ := (offset_integrable ha h1 hχ hd).mul_prod
    (hp.regular.continuous.continuousOn.integrableOn_compact (ModeLeibniz.compact ε))
  have hD : Integrable D μ := he.symm ▸ (hA.add hB).add hQ
  have hz : (∫ z, Q z ∂μ) = 0 := by
    unfold Q μ
    rw [integral_prod_mul b p, hp.zero_mean, mul_zero]
  refine ⟨hD, ?_⟩
  rw [show Ud χ α ε d p y = ∫ z, D z ∂μ from (integral_prod D hD).symm,
    show U α ε p y = ∫ z, A z ∂μ from (integral_prod A hA).symm,
    he, integral_add' (hA.add hB) hQ, integral_add' hA hB, hz, add_zero,
    add_sub_cancel_left, integral_prod_symm B hB]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := profile ε) (f := fun u => tail χ α d (y-u) * p u)
    (fun u hu => by rw [hp.supported u hu, mul_zero]))
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only [tail, B, A]
  rw [← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun r => by dsimp only; ring)

theorem error_near (ha : 0 < α) (h1 : α < 1) (hp : Signed ε p)
    (hχ : Window χ) (hd : 8 ≤ d) (hy : y ∈ profile ε) :
    Ud χ α ε d p - U α ε p =ᶠ[𝓝 y] fun z => ∫ v, tail χ α d v * p (z-v) := by
  filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds
    (Iio_mem_nhds (by linarith [profile_abs hp.small.2 hy] : |y| < 3/2))] with z hz
  rw [Pi.sub_apply, (cutoff_formula ha h1 hp hχ hd hz).2]
  exact (convolution_mul_swap (f := tail χ α d) (g := p) (μ := volume) (x := z)).symm

theorem error_smooth (ha : 0 < α) (h1 : α < 1) (hp : Signed ε p)
    (hχ : Window χ) (hd : 8 ≤ d) (hy : y ∈ profile ε) :
    ContDiffAt ℝ ∞ (Ud χ α ε d p - U α ε p) y := by
  have hc : ContDiff ℝ ∞ (fun z => ∫ v, tail χ α d v * p (z-v)) :=
    (profile_compact hp).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      (tail_local ha h1 hχ d) hp.regular
  exact hc.contDiffAt.congr_of_eventuallyEq (error_near ha h1 hp hχ hd hy)

/-- Transfer of the arbitrary vertical derivative to p. -/
theorem error_jet (ha : 0 < α) (h1 : α < 1) (hp : Signed ε p)
    (hχ : Window χ) (hd : 8 ≤ d) (hy : y ∈ profile ε) (n : ℕ) :
    iteratedDeriv n (Ud χ α ε d p - U α ε p) y =
      ∫ u, tail χ α d (y-u) * iteratedDeriv n p u := by
  have he := error_near ha h1 hp hχ hd hy
  have hp' : ContDiff ℝ n p := hp.regular.of_le (by simp)
  rw [he.iteratedDeriv_eq n, FrontGainBounds.source_jet (tail_local ha h1 hχ d) hp'
    (profile_compact hp)]
  exact convolution_mul_swap (f := tail χ α d) (g := iteratedDeriv n p) (μ := volume) (x := y)

def errorConst (α : ℝ) (p : ℝ → ℝ) (n : ℕ) :=
  tailConst α * ∫ u, ‖iteratedDeriv n p u‖

theorem error_bound (ha : 0 < α) (h1 : α < 1) (hp : Signed ε p)
    (hχ : Window χ) (hd : 8 ≤ d) (hy : y ∈ profile ε) (n : ℕ) :
    ‖iteratedDerivWithin n (Ud χ α ε d p - U α ε p) (profile ε) y‖ ≤
      errorConst α p n * d ^ (-1-α) := by
  have hs := (FrontGainBounds.support_jet n p).trans (profile_support hp)
  have hc : HasCompactSupport (iteratedDeriv n p) :=
    (ModeLeibniz.compact ε).of_isClosed_subset isClosed_closure hs
  have hi : Integrable (iteratedDeriv n p) :=
    (hp.regular.continuous_iteratedDeriv (m := n) (by simp)).integrable_of_hasCompactSupport hc
  have hu : ContDiffAt ℝ n (Ud χ α ε d p - U α ε p) y :=
    (error_smooth ha h1 hp hχ hd hy).of_le (by simp)
  rw [iteratedDerivWithin_eq_iteratedDeriv (ModeLeibniz.unique hp.small.1) hu hy,
    error_jet ha h1 hp hχ hd hy, errorConst, mul_right_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.norm.const_mul _) ?_
  filter_upwards with u
  by_cases h : u ∈ profile ε
  · have hv : |y-u| ≤ 3 := (abs_sub _ _).trans
      (by linarith [profile_abs hp.small.2 h, profile_abs hp.small.2 hy])
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (tail_bound ha h1 hχ hd hv) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport (fun hu => h (hs hu)), mul_zero, norm_zero, mul_zero]

/-- The sum norm on E including the zeroth derivative, with the derivatives
taken within E even at the four endpoints. -/
def cm (ε : ℝ) (m : ℕ) (f : ℝ → ℝ) :=
  ∑ n ∈ Finset.range (m+1), sSup ((fun y =>
    ‖iteratedDerivWithin n f (profile ε) y‖) '' profile ε)

/-- Lemma 3.5(b). The bound is uniform in the cutoff function. -/
theorem Ud_bound (ha : 0 < α) (h1 : α < 1) (hp : Signed ε p) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ χ : ℝ → ℝ, Window χ → ∀ d : ℝ, 8 ≤ d →
      cm ε m (Ud χ α ε d p - U α ε p) ≤ K * d ^ (-1-α) := by
  let k := ∑ n ∈ Finset.range (m+1), errorConst α p n
  refine ⟨max 1 k, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro χ hχ d hd
  refine le_trans (b := k * d ^ (-1-α)) ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _))
  unfold cm k
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n _
  have hmem : (1:ℝ) ∈ profile ε :=
    Or.inl (show (1:ℝ) ∈ plus ε from ⟨by linarith [hp.small.1], by linarith [hp.small.1]⟩)
  refine csSup_le ((show (profile ε).Nonempty from ⟨1,hmem⟩).image _) ?_
  rintro _ ⟨y,hy,rfl⟩
  exact error_bound ha h1 hp hχ hd hy n

/-- The Section 2 front and the cutoff used by the strip construction. -/
theorem front_bound (ha : 0 < α) (h1 : α < 1) (F : Weighted.Front)
    (he : F.ε ≤ 1/10) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℝ, 8 ≤ d →
      cm F.ε m (Ud ρ α F.ε d (Weighted.p F) - U α F.ε (Weighted.p F)) ≤ K * d ^ (-1-α) := by
  obtain ⟨K,hK,h⟩ := Ud_bound ha h1 (Signed.front F he) m
  exact ⟨K,hK,h ρ gevrey_window⟩

theorem Ud_smooth (ha : 0 < α) (h1 : α < 1) (hp : Signed ε p)
    (hχ : Window χ) (hd : 8 ≤ d) :
    ContDiffOn ℝ ∞ (Ud χ α ε d p) (profile ε) := by
  intro y hy
  have h := (error_smooth ha h1 hp hχ hd hy).add (U_smooth ha h1 hp).contDiffAt
  simp only [Pi.sub_apply, sub_add_cancel] at h
  exact h.contDiffWithinAt

/-- The physical frozen operator in Section 2 adds exactly B y to this
drift. The identity holds on the full line. -/
theorem physical_drift (F : Weighted.Front) (he : F.ε ≤ 1/10)
    (r : WeightedBlock.Regime) (y : ℝ) :
    (WeightedBlock.U F (WeightedBlock.physical r)).value y =
      r.B * y + U r.α F.ε (Weighted.p F) y := by
  change r.B * y + (∫ u in plus F.ε,
    (G r.α 0 (y-u) + -1 * G r.α 0 (y+u)) * F.φ u ^ 2) = _
  rw [U_fold r.hα r.h1 (Signed.front F he), ← integral_const_mul, g₀_eq r.hα r.h1]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc ?_
  intro u hu
  have hu' : 0 < u := (Weighted.left_pos F).trans_le hu.1
  dsimp only
  rw [Weighted.p, Real.sign_of_pos hu', FrozenKernel.G_zero_mode r.hα r.h1,
    FrozenKernel.G_zero_mode r.hα r.h1]
  ring

end Gsqg.TruncatedDrift
