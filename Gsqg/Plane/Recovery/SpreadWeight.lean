module

public import Gsqg.VelocityPhysical
public import Gsqg.GevreyBump

@[expose] public section

/-!
# Vertical weight for the displaced strip

On a band of width proportional to r the singularity has mass at most
a constant times r^(1-α). The reciprocal vertical weight contributes r⁻¹.
We sum finitely many bands and retain a remainder bounded by 2^(-N)
times the L¹ norm of the individual kernel. The remainder tends to zero
before the constant is chosen uniformly over all cutoff lengths.
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace Gsqg.Plane.Recovery.Offset

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {α K : ℝ} {k : Point → Point}

theorem cutoff_smooth (α d : ℝ) :
    ContDiffOn ℝ 1 (VelocityPhysical.cutoff α GevreyBump.ρ d) ({0}ᶜ : Set Point) :=
  Kernel.velocity_contDiffOn _ _ (GevreyBump.cutoff.smooth.of_le (by simp)) _

/-- Uniform size and first-derivative estimates for the actual kernels.
Only their individual integrability uses the finiteness of the cutoff. -/
theorem cutoff_bounds (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : ℝ}, 0 < d →
      let k := VelocityPhysical.cutoff α GevreyBump.ρ d
      Integrable k ∧ (∀ z, z ≠ 0 → ‖k z‖ ≤ C * Kernel.singular α z) ∧
      (∀ z, k z ≠ 0 → ‖z‖ ≤ d) ∧
      (∀ z, z ≠ 0 → ‖fderiv ℝ k z‖ ≤ C * Kernel.radius z ^ (-2-α)) := by
  have hc : ContDiff ℝ 2 GevreyBump.ρ := GevreyBump.cutoff.smooth.of_le (by simp)
  have hs (y : ℝ) (hy : 1 < |y|) := GevreyBump.cutoff.support y hy.le
  obtain ⟨C,_,hb⟩ := Kernel.velocity_bounds α (HeatKernel.coefficient α) hc hs
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro d hd
  have hi := inv_pos.mpr hd
  refine ⟨Kernel.velocity_integrable α _ ha hu hc hs hi,?_,?_,?_⟩
  · intro z hz
    exact (hb _ hi.le z hz).1.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Kernel.singular_nonneg _ _))
  · intro z hz
    by_contra! h
    have he : 1 < d⁻¹ * ‖z‖ := by
      rw [← div_eq_inv_mul,lt_div_iff₀ hd,one_mul]
      exact h
    exact hz (Kernel.velocity_support α _ hs d⁻¹ z he).eq_of_nhds
  · intro z hz
    exact (hb _ hi.le z hz).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (Kernel.radius_pos hz).le _))

private def band (x : Point) (n : ℕ) : Set Point :=
  {z | |z.2 - x.2| ≤ 2 * (2:ℝ)^n}

private def piece (k : Point → Point) (x : Point) (n : ℕ) :=
  (band x n).indicator (fun z => ‖k z‖ / (2:ℝ)^n)

private def cost (α K : ℝ) := K * (8 / (1-α) + 4 * (1 + 1/α)) * (2:ℝ)^(1-α)

private theorem piece_bound (ha : 0 < α) (hu : α < 1) (hK : 0 < K) (hk : Integrable k)
    (hs : ∀ z, z ≠ 0 → ‖k z‖ ≤ K * Kernel.singular α z) (x : Point) (n : ℕ) :
    Integrable (piece k x n) ∧
    (∫ z, piece k x n z) ≤ cost α K * ((2:ℝ)^(-α))^n := by
  have hm : MeasurableSet (band x n) :=
    measurableSet_le (continuous_snd.sub continuous_const).abs.measurable measurable_const
  refine ⟨(hk.norm.div_const _).indicator hm,?_⟩
  let r := (2:ℝ)^n
  have hr : 0 < r := pow_pos two_pos n
  obtain ⟨hi,hb⟩ := Kernel.strip_mass ha hu (mul_pos two_pos hr) x.2
  have hle : (∫ z in band x n, ‖k z‖) ≤ ∫ z in band x n, K * Kernel.singular α z :=
    integral_mono_ae hk.norm.integrableOn (hi.integrable.const_mul K)
      ((ae_restrict_of_ae (Measure.ae_ne volume (0:Point))).mono hs)
  rw [integral_const_mul] at hle
  rw [piece,integral_indicator hm,integral_div]
  refine (div_le_div_of_nonneg_right
    (hle.trans (mul_le_mul_of_nonneg_left hb hK.le)) hr.le).trans_eq ?_
  have hd : r ^ (-α) = ((2:ℝ)^(-α))^n := by
    unfold r
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm (n:ℝ) (-α)]
  rw [cost,Real.mul_rpow two_pos.le hr.le,← hd,div_eq_iff hr.ne',
    show 1-α = -α+1 by ring, Real.rpow_add_one hr.ne']
  ring

/-- The band is selected by 1 plus the absolute vertical coordinate.
The remainder also covers an arbitrarily distant point. -/
private theorem finite_majorant (k : Point → Point) (x z : Point) (N : ℕ) :
    ‖k z‖ / (1 + |(x-z).2|) ≤ ‖k z‖ / (2:ℝ)^N +
      ∑ n ∈ Finset.range N, piece k x n z := by
  have hn (n : ℕ) (_ : n ∈ Finset.range N) : 0 ≤ piece k x n z :=
    indicator_nonneg (fun _ _ => by positivity) _
  rcases le_or_gt ((2:ℝ)^N) (1 + |(x-z).2|) with h | h
  · exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) h).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg hn))
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near
    (show 1 ≤ 1 + |(x-z).2| from le_add_of_nonneg_right (abs_nonneg _)) one_lt_two
  have hn' : n ∈ Finset.range N :=
    Finset.mem_range.mpr ((pow_lt_pow_iff_right₀ one_lt_two).mp (hl.trans_lt h))
  have hz : z ∈ band x n := by
    rw [pow_succ'] at hu
    change 1 + |x.2 - z.2| < 2 * (2:ℝ)^n at hu
    change |z.2 - x.2| ≤ _
    rw [abs_sub_comm]
    linarith
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine le_trans ?_ (Finset.single_le_sum hn hn')
  rw [piece,indicator_of_mem hz]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hl

/-- Absolute form of the vertical weight estimate. The constant is
independent of the observation point and of the L¹ norm of the kernel. -/
theorem weighted_mass (ha : 0 < α) (hu : α < 1) (hK : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {k : Point → Point}, Integrable k →
      (∀ z, z ≠ 0 → ‖k z‖ ≤ K * Kernel.singular α z) → ∀ x : Point,
        Integrable (fun z => ‖k z‖ / (1 + |(x-z).2|)) ∧
        (∫ z, ‖k z‖ / (1 + |(x-z).2|)) ≤ C := by
  let q := (2:ℝ)^(-α)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr ha)
  have hq0 : 0 ≤ q := Real.rpow_nonneg two_pos.le _
  let D := cost α K * (1 - q)⁻¹
  have hcost : 0 ≤ cost α K := by
    have h := sub_pos.mpr hu
    unfold cost
    positivity
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro k hk hs x
  have hw : Continuous (fun z : Point => 1 + |(x-z).2|) :=
    continuous_const.add (continuous_const.sub continuous_id).snd.abs
  have hi : Integrable (fun z => ‖k z‖ / (1 + |(x-z).2|)) := by
    refine hk.norm.mono' (hk.norm.aemeasurable.div hw.aemeasurable).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖k z‖ / (1 + |(x-z).2|))]
    exact div_le_self (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))
  refine ⟨hi,le_trans ?_ (le_max_right 1 D)⟩
  have hN : Tendsto (fun N : ℕ => ((2:ℝ)^N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have ht : Tendsto (fun N : ℕ => (∫ z, ‖k z‖) / (2:ℝ)^N + D) atTop (𝓝 D) := by
    simpa only [div_eq_mul_inv,mul_zero,zero_add] using
      (hN.const_mul (∫ z, ‖k z‖)).add_const D
  refine ge_of_tendsto ht (.of_forall fun N => ?_)
  have hp := piece_bound ha hu hK hk hs x
  have hpi : ∀ i ∈ Finset.range N, Integrable (piece k x i) := fun i _ => (hp i).1
  have hsum := integrable_finsetSum (Finset.range N) hpi
  have htail := hk.norm.div_const ((2:ℝ)^N)
  refine (integral_mono hi (htail.add hsum) (fun z => finite_majorant k x z N)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add htail hsum,integral_div,integral_finsetSum _ hpi]
  refine add_le_add_right ((Finset.sum_le_sum (fun i _ => (hp i).2)).trans ?_) _
  rw [← Finset.mul_sum]
  unfold D
  apply mul_le_mul_of_nonneg_left _ hcost
  rw [← tsum_geometric_of_lt_one hq0 hq]
  exact (summable_geometric_of_lt_one hq0 hq).sum_le_tsum _ (fun i _ => pow_nonneg hq0 i)

/-- Only the tracer values seen by the kernel enter the bound.
Measurability of the tracer is unnecessary for this norm inequality. -/
theorem weighted_constant (ha : 0 < α) (hu : α < 1) (hK : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {k : Point → Point}, Integrable k →
      (∀ z, z ≠ 0 → ‖k z‖ ≤ K * Kernel.singular α z) → ∀ (x : Point) {f : Field} {B : ℝ},
      0 ≤ B → (∀ y, k (x-y) ≠ 0 → (1 + |y.2|) * |f y| ≤ B) →
      ‖Kernel.convolve k f x‖ ≤ C * B := by
  obtain ⟨C,hC,h⟩ := weighted_mass ha hu hK
  refine ⟨C,hC,?_⟩
  intro k hk hs x f B hB hf
  obtain ⟨hi,hm⟩ := h hk hs x
  unfold Kernel.convolve
  refine (norm_integral_le_of_norm_le (hi.const_mul B) (.of_forall fun z => ?_)).trans ?_
  · by_cases hz : k z = 0
    · simp [hz]
    have hf' := hf (x-z) (by rwa [sub_sub_cancel])
    rw [norm_smul,Real.norm_eq_abs,← mul_div_assoc,le_div_iff₀ (by positivity)]
    rw [mul_comm _ (1 + |(x-z).2|),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hf' (norm_nonneg _)
  · rw [integral_const_mul,mul_comm C B]
    exact mul_le_mul_of_nonneg_left hm hB

end Gsqg.Plane.Recovery.Offset
