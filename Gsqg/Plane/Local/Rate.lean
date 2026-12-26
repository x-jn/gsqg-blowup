module

public import Gsqg.Plane.Local.Continuation
public import Gsqg.Plane.Local.IntegralBarrier

/-!
# Scale-invariant lifespan and blowup estimates

The lower bound on the lifespan uses only the amplitude and first
Euclidean derivative of the initial scalar. At finite maximal time
the same estimate holds with any interior time as origin.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Gsqg.Plane.Local

variable {α s t S T : ℝ} {f : Data} {θ : ScalarPath} {u : VectorPath}

/-- Bound the unweighted gradient using the interpolated derivative
of the physical velocity. -/
theorem physical_growth (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u) :
    grad (θ S) ≤ 4 * grad f * Real.exp
      (8 * (stretch α f * ∫ t in (0:ℝ)..S, grad (θ t) ^ α)) := by
  have hD := stretch_nonneg ha hb f
  have hg := (continuousOn_grad_rpow h.decay ha.le).const_mul (stretch α f)
  have he := gradient_growth h (physical ha hb h) hg
    (fun t _ => mul_nonneg hD (Real.rpow_nonneg (grad_nonneg (θ t)) α))
    (fun _ ht => physical_derivative ha hb h ht)
  rwa [intervalIntegral.integral_const_mul (stretch α f)] at he

/-- The coefficient is independent of the restart time. -/
theorem physical_growth_from (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (hs : 0 ≤ s) (hst : s < S) :
    grad (θ S) ^ α ≤ (4 * grad (θ s)) ^ α * Real.exp
      ((8 * α * stretch α f) * ∫ t in s..S, grad (θ t) ^ α) := by
  have he := physical_growth ha hb (restart h hs hst)
  rw [sub_add_cancel,stretch_conserved ha hb h ⟨hs,hst.le⟩,
    intervalIntegral.integral_comp_add_right (fun t => grad (θ t) ^ α) s,
    zero_add,sub_add_cancel] at he
  refine (Real.rpow_le_rpow (grad_nonneg _) he ha.le).trans_eq ?_
  rw [Real.mul_rpow (mul_nonneg (by norm_num) (grad_nonneg _)) (Real.exp_pos _).le,
    ← Real.exp_mul]
  congr 2
  ring

/-- A dimensionless constant, independent of the datum and times. -/
def rateConstant (α : ℝ) : ℝ :=
  8 * α * 2 * gradientConstant α * (4:ℝ) ^ α

theorem rateConstant_nonneg (ha : 0 < α) (hb : α < 1) : 0 ≤ rateConstant α :=
  mul_nonneg (mul_nonneg (by positivity) (gradientConstant_nonneg ha hb)) (by positivity)

/-- Pointwise lower rate at *every* earlier time, with the amplitude
evaluated on the original datum. -/
theorem gradient_lower_rate (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) (he : lifetime α f = ENNReal.ofReal T)
    (hs : 0 ≤ s) (hst : s < T) :
    1 ≤ rateConstant α * (SchwartzMap.seminorm ℝ 0 0 f) ^ (1 - α) *
      grad (θ s) ^ α * (T - s) := by
  have hr := regular_before h hT he
  have hB : ∀ t ∈ Ioo s T, grad (θ t) ^ α ≤ (4 * grad (θ s)) ^ α * Real.exp
      ((8 * α * stretch α f) * ∫ x in s..t, grad (θ x) ^ α) :=
    fun t ht => physical_growth_from ha hb (hr t (hs.trans_lt ht.1) ht.2) hs ht.1
  have hi := integrated_growth_rate (g := fun t => grad (θ t) ^ α) hs hst
    (fun S hS hST => continuousOn_grad_rpow (hr S hS hST).decay ha.le)
    (fun t => Real.rpow_nonneg (grad_nonneg _) _)
    (mul_nonneg (mul_nonneg (by norm_num) ha.le) (stretch_nonneg ha hb f))
    (Real.rpow_nonneg (mul_nonneg (by norm_num) (grad_nonneg (θ s))) _)
    hB (unbounded_gradient_integral ha hb hT h he)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (grad_nonneg _)] at hi
  refine hi.trans_eq ?_
  unfold stretch rateConstant
  ring

/-- A lower bound on lifespan involving no weighted norms. -/
theorem exists_through_of_rate (ha : 0 < α) (hb : α < 1) (hS : 0 < S)
    (hsmall : rateConstant α * (SchwartzMap.seminorm ℝ 0 0 f) ^ (1 - α) *
      grad f ^ α * S < 1) :
    ExistsThrough α f S := by
  obtain ⟨θ,u,h⟩ := exists_maximal ha hb f
  by_contra hn
  have hle := lifetime_le_of_not_closed hS hn
  have hfin := (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have ht := ENNReal.toReal_pos h.positive.ne' hfin
  have hts : (lifetime α f).toReal ≤ S := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hS.le)
  have he := (ENNReal.ofReal_toReal hfin).symm
  obtain ⟨r,hr,hrt⟩ := exists_between ht
  have hi := gradient_lower_rate ha hb ht h he le_rfl ht
  rw [sub_zero,(regular_before h ht he r hr hrt).initial] at hi
  exact hsmall.not_ge (hi.trans (mul_le_mul_of_nonneg_left hts
    (mul_nonneg (mul_nonneg (rateConstant_nonneg ha hb)
      (Real.rpow_nonneg (apply_nonneg _ _) _)) (Real.rpow_nonneg (grad_nonneg f) _))))

/-- The Euclidean gradient tends to infinity, with no subsequence
extraction in time. -/
theorem tendsto_gradient (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) (he : lifetime α f = ENNReal.ofReal T) :
    Tendsto (fun s => grad (θ s)) (𝓝[<] T) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  let C := rateConstant α * (SchwartzMap.seminorm ℝ 0 0 f) ^ (1 - α)
  have hC : 0 ≤ C := mul_nonneg (rateConstant_nonneg ha hb) (Real.rpow_nonneg (apply_nonneg _ _) _)
  have ht : ∀ᶠ s in 𝓝 T, C * M ^ α * (T - s) < 1 :=
    (continuous_const.mul (continuous_const.sub continuous_id) :
      Continuous (fun s => C * M ^ α * (T - s))).continuousAt.eventually
        (Iio_mem_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin, ht.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)] with s hst hsmall hs
  have hl := gradient_lower_rate ha hb hT h he (le_of_lt hs) hst
  by_contra! hlt
  have hpow := Real.rpow_le_rpow (grad_nonneg _) hlt.le ha.le
  exact hsmall.not_ge (hl.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow hC) (sub_nonneg.mpr (le_of_lt hst))))

end Gsqg.Plane.Local
