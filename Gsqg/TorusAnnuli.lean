module

public import Gsqg.TorusRateTest
public import Gsqg.OldStrips

@[expose] public section

/-!
# Summing the weighted moments in Lemma 6.22

Instead of assigning each position to a unique annulus, sum the contribution
of each strip over its whole exterior. The velocity of that strip and all
its predecessors has a linear bound on the entire cell. For the tail we
need this bound only outside the strip's plateau. The resulting geometric
sum is again the sum of the squares of the stretching rates.
-/

noncomputable section
open Set Real MeasureTheory Filter
open scoped ContDiff NNReal
namespace Gsqg.TorusAnnuli
open TorusRate StripSource StripSpace StripSpace.Parameters HeatVelocity

variable {α r L A b T : ℝ} {j : ℕ} {a : Parameters} {v : Family a T}
  {p : a.space × Icc 0 T} {R : ℕ → ℝ}

private theorem weighted_term {U F : ℝ} {z : Point} (hα : 0 < α)
    (hr : 0 < r) (hu : 0 ≤ U) (hf : 0 ≤ F)
    (hz : Kernel.radius z ≤ 3/2 * ‖z‖) (x y : ℝ)
    (hy : 0 ≤ y) (hb : y ≤ F)
    (hp : Kernel.radius z < 2*r → y = 0)
    (hv : 2*r ≤ Kernel.radius z → x ≤ U * Kernel.radius z) :
    Kernel.radius z ^ (-3-α) * x * y ≤ U * F * Kernel.tail α r z := by
  by_cases ht : Kernel.radius z < 2*r
  · rw [hp ht,mul_zero]
    exact mul_nonneg (mul_nonneg hu hf) (Kernel.tail_nonneg _ _ _)
  have hzr := le_of_not_gt ht
  have hn : r < ‖z‖ := by linarith
  have hpos : 0 < Kernel.radius z := by linarith
  have ht' : ‖z‖ ∈ Ioi r := hn
  rw [Kernel.tail,indicator_of_mem ht']
  calc
    _ ≤ Kernel.radius z ^ (-3-α) * (U * Kernel.radius z) * F :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hv hzr) (by positivity)) hb hy (by positivity)
    _ = U * F * Kernel.radius z ^ (-2-α) := by
      rw [show -2-α = -3-α+1 by ring,Real.rpow_add hpos,Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hr.trans hn)
      (Kernel.norm_le_radius z) (by linarith)) (mul_nonneg hu hf)

/-- Each strip costs at most a constant times the square of its own
rate. The region used in the final integral need only avoid the origin. -/
theorem moment_sum (hα : 0 < α) (hb : 8 ≤ log b) (hb' : 0 < b)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hr : 0 < r)
    {f : ℕ → Field} {u : Point → Point} {m : ℕ → ℝ}
    (hf : ∀ i, Continuous (f i)) (hu : Continuous u)
    (hR : ∀ i ≤ j, 0 < R i) (hm : ∀ i ≤ j, 0 ≤ m i)
    (hamp : ∀ i ≤ j, m i * (R i)^(-α) ≤ A * Scales.H b i)
    (hbound : ∀ i ≤ j, ∀ z, ‖f i z‖ ≤ m i)
    (hp : ∀ i ≤ j, ∀ z, Kernel.radius z < 2*R i → f i z = 0)
    (hv : ∀ i ≤ j, ∀ z, 2*R i ≤ Kernel.radius z →
      ‖u z‖ ≤ L * Scales.H b i * Kernel.radius z) :
    moment α r (fun z ↦ ∑ i ∈ Finset.range (j+1), f i z) u ≤
      (2*L*(8/α)*A) * (Scales.H b j)^2 := by
  let g (i : ℕ) (z : Point) := L * Scales.H b i * m i * Kernel.tail α (R i) z
  let I := Finset.range (j+1)
  have index {i} (hi : i ∈ I) : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hg (i : ℕ) (hi : i ∈ I) : Integrable (g i) :=
    (Kernel.tail_integral hα (hR i (index hi))).1.const_mul _
  have hG : Integrable (fun z ↦ ∑ i ∈ I, g i z) := integrable_finsetSum I hg
  have hn (z : Point) : 0 ≤ ∑ i ∈ I, g i z :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg
      (mul_nonneg (mul_nonneg hL (Scales.H_pos b i).le) (hm i (index hi)))
      (Kernel.tail_nonneg _ _ _)
  have hcont : Continuous fun z ↦ ∑ i ∈ I, f i z := continuous_finsetSum _ fun i _ ↦ hf i
  refine (integral_mono_ae (moment_integrable α hr hcont hu) hG.integrableOn ?_).trans
    ((setIntegral_le_integral hG (Eventually.of_forall hn)).trans ?_)
  · filter_upwards [ae_restrict_mem (compact_exterior r).measurableSet] with z hz
    have hz' : 0 < Kernel.radius z := hr.trans_le hz.2
    refine (mul_le_mul_of_nonneg_left (norm_sum_le I (fun i ↦ f i z)) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have ij := index hi
    exact weighted_term hα (hR i ij) (mul_nonneg hL (Scales.H_pos b i).le) (hm i ij)
      (OldStrips.radius_le z) _ _ (norm_nonneg _) (hbound i ij z)
      (fun h ↦ by rw [hp i ij z h,norm_zero]) (hv i ij z)
  · rw [integral_finsetSum I hg]
    calc
      _ ≤ ∑ i ∈ I, L * (8/α) * A * (Scales.H b i)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [g,integral_const_mul,(Kernel.tail_integral hα (hR i (index hi))).2]
        have h := Scales.H_pos b i
        convert mul_le_mul_of_nonneg_left (hamp i (index hi))
          (show 0 ≤ L * (8/α) * Scales.H b i by positivity) using 1 <;> ring
      _ ≤ L * (8/α) * A * (2 * (Scales.H b j)^2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Scales.sum_H_pow hb hb' (k := 2) (by norm_num) j)
          (by positivity)
      _ = _ := by ring

/-- The positive tail after the current strip is at most twice its
amplitude. This also applies to the first strip. -/
theorem physical_tail_bound (h : StripData.Conclusions a) (i : ℕ) (z : Point) :
    ‖v.tail i p z‖ ≤ 2 * a.amplitude p.1 i := by
  have ht : v.tail i p z ∈ Icc (0:ℝ) (∑' n, a.amplitude p.1 (i+1+n)) :=
    tail_bound h p.1 i (v.back p z)
  rw [Real.norm_eq_abs,abs_of_nonneg ht.1]
  apply ht.2.trans
  have hs := h.tails p.1 i
  have hsum : Summable (fun n ↦ a.amplitude p.1 (i+n)) := by
    rw [← summable_nat_add_iff 1]
    exact hs.1.congr fun n ↦ by simp [add_assoc,add_comm n]
  have he := hsum.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, Nat.add_zero] at he
  have he' : (∑' n, a.amplitude p.1 (i+1+n)) = ∑' n, a.amplitude p.1 (i+(n+1)) :=
    tsum_congr fun n ↦ by rw [add_assoc,add_comm 1]
  rw [he']
  exact (le_add_of_nonneg_left (h.amplitudes p.1 i).le).trans (he.le.trans hs.2.2.2)

private theorem tail_continuous (h : StripData.Conclusions a) (i : ℕ) :
    Continuous (v.tail i p) := by
  obtain ⟨q,hq,_,_,he⟩ := v.tail_passive h p.1 i
  rw [← he p.2]
  exact hq.smooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    (fun z ↦ ⟨p.2.property,mem_univ z⟩)

/-- The actual advecting velocity splits into the old centered sum and
the transported tail. The offset is removed using the zero Fourier mode. -/
theorem physical_split (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a)
    (i : ℕ) (z : Point) :
    v.u p.1 p.2 z = TorusKernel.velocity (kernel a.α) (v.centeredSum i p) z +
      TorusKernel.velocity (kernel a.α) (v.tail i p) z := by
  let d := ∑ k ∈ Finset.range (i+1), a.amplitude p.1 k
  let F := fun w ↦ v.θ p.1 p.2 w - d
  have he (w : Point) : F w = v.centeredSum i p w + v.tail i p w := by
    rw [show F w = v.θ p.1 p.2 w - d from rfl,v.centered_split h i p w,add_sub_cancel_right]
  have hsol := v.solves p.1
  have hs := Lifetime.slice hsol p.2.property
  have hf : SmoothPeriodic F :=
    ⟨hs.1.sub contDiff_const,fun w k ↦ by simp only [F,hs.2 w k]⟩
  have h₂ : a.α ≤ 2 := by linarith
  have hv : v.u p.1 p.2 = Synthesis.velocity a.α F :=
    FourierUnique.velocity_unique (EnergyUnique.velocity_slice hsol p.2.property).continuous
      (Synthesis.velocity_smooth h₂ hf).continuous (hsol.velocityPeriodic _ p.2.property)
      (Synthesis.velocity_periodic _ _) (Shift.velocity_sub_const hs.1.continuous
        (hsol.law _ p.2.property) d) (Synthesis.velocity_law h₂ hf)
  rw [hv,← velocity_eq_synthesis hα h1 hf]
  obtain ⟨B,hB⟩ := Gradient.cell_compact.exists_bound_of_continuousOn
    (StripMatrix.centered_smooth v i p).1.continuous.continuousOn
  have hI := convolution_exists hα h1
    (StripMatrix.centered_smooth v i p).1.continuous.aestronglyMeasurable
    ((ae_restrict_mem Gradient.cell_compact.measurableSet).mono hB) z
  have hJ := convolution_exists hα h1
    (tail_continuous (v := v) (p := p) h i).aestronglyMeasurable
    (Eventually.of_forall (physical_tail_bound h i)) z
  unfold TorusKernel.velocity
  simp_rw [he,add_smul]
  exact integral_add hI hJ

private theorem holder_to_linear {C B : ℝ} (hα : 0 < α)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hr : 0 < r) {z : Point} (hz : r ≤ Kernel.radius z) :
    C * B * Kernel.radius z ^ (1-α) ≤ C * (B * r^(-α)) * Kernel.radius z := by
  have hpow := Real.rpow_le_rpow_of_nonpos hr hz (neg_nonpos.mpr hα.le)
  rw [sub_eq_add_neg,add_comm (1:ℝ),Real.rpow_add (hr.trans_le hz),Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hpow (hr.le.trans hz)) (mul_nonneg hC hB)).trans_eq ?_
  ring

/-- One constant works at all distances. On the outside use the Hölder
estimate from Lemma 6.2(d), and on the inside the first derivative
estimate from Lemma 6.16. -/
theorem single_linear (hα : 0 < α) (h1 : α < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ {r B : ℝ} {f : Field}, 0 < r → r < π/2 →
      SmoothPeriodic f → (∀ z, ‖f z‖ ≤ B) → (∀ z, f (-z) = f z) →
      (∀ z, Kernel.radius z < 2*r → f z = 0) →
      ∀ z, ‖TorusKernel.velocity (kernel α) f z‖ ≤ D * (B * r^(-α)) * Kernel.radius z := by
  obtain ⟨C,hC,hk⟩ := OldStrips.single_bound hα h1
  obtain ⟨D,hD,hv⟩ := HeatGradient.velocity_holder hα h1
  let E := OldStrips.analytic C 0 * (8/α)
  have hE : 0 < E := by unfold E OldStrips.analytic; positivity
  refine ⟨max E D,lt_max_of_lt_right hD,?_⟩
  intro r B f hr hrπ hf hb he hp z
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  have hh := hv f B hf.1.continuous.aestronglyMeasurable hB (Eventually.of_forall hb) he
  have hrz := (norm_nonneg _).trans (Kernel.norm_le_radius z)
  by_cases hz : ‖z‖ ≤ r
  · have hs : ContDiff ℝ ∞ (TorusKernel.velocity (kernel α) f) := by
      rw [velocity_eq_synthesis hα h1 hf]
      exact Synthesis.velocity_smooth (h1.le.trans (by norm_num)) hf
    have hzero : TorusKernel.velocity (kernel α) f 0 = 0 := by
      have hv' := (hh 0).2
      simpa [Kernel.radius,Real.zero_rpow (by linarith : 1-α ≠ 0)] using hv'
    have hg (y : Point) (hy : ‖y‖ ≤ r) :
        ‖iteratedFDeriv ℝ 1 (TorusKernel.velocity (kernel α) f) y‖ ≤ E * (B*r^(-α)) := by
      simpa only [E,pow_zero,inv_one,mul_one] using hk hr hrπ hf.1.continuous hb hp hy 0
    refine (OldStrips.linear hs hzero hg hz).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left E D) (by positivity))
      (Kernel.norm_le_radius z) (norm_nonneg _) (by positivity)
  · have hz' := (le_of_not_ge hz).trans (Kernel.norm_le_radius z)
    refine (hh z).2.trans ((holder_to_linear hα hD.le hB hr hz').trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right E D) (by positivity)) hrz

/-- For the contribution of the ith strip we only integrate over
`|z| ≥ 2 Rᵢ`. All older strips have a global linear bound. The tail
has the required linear bound on this exterior by the first power gain
in Lemma 6.2(d). -/
theorem exterior_velocity (hα : 0 < α) (h1 : α < 1) (hA : 0 ≤ A) :
    ∃ L : ℝ, 0 < L ∧ ∀ {a : Parameters} {T : ℝ}, a.α = α → StripData.Conclusions a →
      8 ≤ log (a.L 0) → 0 < a.L 0 → ∀ {v : Family a T} {p : a.space × Icc 0 T} {j : ℕ}
      {R : ℕ → ℝ}, OldStrips.Prefix v p j R A → ∀ i ≤ j, ∀ z, 2*R i ≤ Kernel.radius z →
      ‖v.u p.1 p.2 z‖ ≤ L * Scales.H (a.L 0) i * Kernel.radius z := by
  obtain ⟨D,hD,hg⟩ := single_linear hα h1
  obtain ⟨C,hC,hv⟩ := HeatGradient.velocity_holder hα h1
  refine ⟨2*D*A+2*C*A+1,by positivity,?_⟩
  intro a T heq h hb hb' v p j R hp i hi z hz
  subst α
  have hpos := hp.positive i hi
  have hrad : 0 < Kernel.radius z := by linarith
  have hA' := h.amplitudes p.1 i
  have hterm (k : ℕ) (hk : k ∈ Finset.range (i+1)) :
      ‖TorusKernel.velocity (kernel a.α) (OldStrips.term v p k) z‖ ≤
        D * (A * Scales.H (a.L 0) k) * Kernel.radius z := by
    have hkj := (Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hi
    have he (y : Point) : OldStrips.term v p k (-y) = OldStrips.term v p k y := by
      simp only [OldStrips.term,v.strip_even h1.le]
    have hzero (y : Point) (hy : Kernel.radius y < 2*R k) : OldStrips.term v p k y = 0 := by
      rw [OldStrips.term,hp.plateau k hkj y hy,sub_self,mul_zero]
    exact (hg (hp.positive k hkj) (hp.small k hkj) (OldStrips.term_smooth v p k)
      (OldStrips.term_bound v p h k) he hzero z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hp.rate k hkj) hD.le) hrad.le)
  have hold : ‖TorusKernel.velocity (kernel a.α) (v.centeredSum i p) z‖ ≤
      (2*D*A) * Scales.H (a.L 0) i * Kernel.radius z := by
    rw [OldStrips.prefix_velocity v p hα h1 h]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    have hsum : ∑ k ∈ Finset.range (i+1), Scales.H (a.L 0) k ≤ 2 * Scales.H (a.L 0) i := by
      simpa only [pow_one] using Scales.sum_H_pow hb hb' (k := 1) le_rfl i
    rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hA) hD.le) hrad.le).trans_eq ?_
    ring
  have htail : ‖TorusKernel.velocity (kernel a.α) (v.tail i p) z‖ ≤
      (2*C*A) * Scales.H (a.L 0) i * Kernel.radius z := by
    have hm := hv (v.tail i p) (2*a.amplitude p.1 i)
      (tail_continuous h i).aestronglyMeasurable (by positivity)
      (Eventually.of_forall (physical_tail_bound h i)) (v.tail_even h1.le i p) z
    refine hm.2.trans ((holder_to_linear hα hC.le (by positivity) hpos
      (by linarith : R i ≤ Kernel.radius z)).trans ?_)
    convert mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hp.rate i hi) (show 0 ≤ 2*C by positivity)) hrad.le
      using 1 <;> ring
  rw [physical_split hα h1 h i z]
  refine (norm_add_le _ _).trans ((add_le_add hold htail).trans ?_)
  have hH := Scales.H_pos (a.L 0) i
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hH.le) hrad.le

/-- The full integral on the right of `ou:Mdot` at a fixed time, with
a constant chosen before the initial scale and all strip parameters. -/
theorem moment_bound (hα : 0 < α) (h1 : α < 1) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Parameters} {T : ℝ}, a.α = α → StripData.Conclusions a →
      8 ≤ log (a.L 0) → 0 < a.L 0 → ∀ {v : Family a T} {p : a.space × Icc 0 T} {j : ℕ}
      {R : ℕ → ℝ}, OldStrips.Prefix v p j R A → ∀ {r : ℝ}, 0 < r →
      moment a.α r (v.centeredSum j p) (v.u p.1 p.2) ≤ C * (Scales.H (a.L 0) j)^2 := by
  obtain ⟨L,hL,hv⟩ := exterior_velocity hα h1 hA
  refine ⟨2*L*(8/α)*A+1,by positivity,?_⟩
  intro a T he h hb hb' v p j R hp r hr
  subst α
  have hz (i : ℕ) (hi : i ≤ j) (z) (hz : Kernel.radius z < 2*R i) :
      OldStrips.term v p i z = 0 := by
    rw [OldStrips.term,hp.plateau i hi z hz,sub_self,mul_zero]
  exact (moment_sum hα hb hb' hL.le hA hr (f := OldStrips.term v p)
    (fun i ↦ (OldStrips.term_smooth v p i).1.continuous)
    (EnergyUnique.velocity_slice (v.solves p.1) p.2.property).continuous
    hp.positive (fun i _ ↦ (h.amplitudes p.1 i).le) hp.rate
    (fun i _ ↦ OldStrips.term_bound v p h i) hz (hv rfl h hb hb' hp)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

open StripMatrix TorusRateTest

/-- Use the common radius as a continuous parameter only for the
highest strip. Nesting gives its inclusion in all the older plateaux. -/
theorem common_plateau {x : a.space} {r : Radius a T} {R : Icc 0 T → ℕ → ℝ}
    (hR : ∀ t, R t j = r.val (x,t))
    (hp : ∀ t : Icc 0 T, OldStrips.Prefix v (x,t) j (R t) A) :
    plateau v j x (fun t ↦ 2 * r.val (x,t)) := by
  intro t z _ hz i hi
  refine (hp t).plateau i hi z (hz.trans_le ?_)
  change 2*r.val (x,t) ≤ 2*R t i
  rw [← hR t]
  exact mul_le_mul_of_nonneg_left ((hp t).nested i hi) (by norm_num)

/-- At each index the derivative of the full physical matrix is bounded
on the entire closed time interval. This is prior to entrywise clipping. -/
theorem true_rate (hα : 0 < α) (h1 : α < 1) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Parameters} {T : ℝ}, a.α = α → StripData.Conclusions a →
      8 ≤ log (a.L 0) → 0 < a.L 0 → ∀ {v : Family a T} {x : a.space} {j : ℕ}
      {r : Radius a T} {R : Icc 0 T → ℕ → ℝ}, (∀ t, R t j = r.val (x,t)) →
      (∀ t : Icc 0 T, OldStrips.Prefix v (x,t) j (R t) A) →
      ∀ s t : Icc 0 T, ‖StripMatrix.matrix v j r (x,t) - StripMatrix.matrix v j r (x,s)‖ ≤
        C * (Scales.H (a.L 0) j)^2 * ‖t.val-s.val‖ := by
  obtain ⟨D,hD,hb⟩ := moment_bound hα h1 hA
  obtain ⟨E,hE,hrate⟩ := matrix_rate hα h1
  refine ⟨E*D,mul_pos hE hD,?_⟩
  intro a T heq h hL hb' v x j r R hR hp
  subst α
  obtain ⟨P,hs,he⟩ := centered_passive v x j
  let w (t : Icc 0 T) := 2*r.val (x,t)
  have hw : Continuous w := continuous_const.mul
    (r.continuous.comp (continuous_const.prodMk continuous_id))
  have hw' (t : Icc 0 T) : r.val (x,t) ≤ w t := by unfold w; linarith [r.pos (x,t)]
  have hw₀ (t : Icc 0 T) := (r.pos (x,t)).trans_le (hw' t)
  have hpl : plateau v j x w := common_plateau hR hp
  have ht (t : Icc 0 T) : ∀ z ∈ cell, Kernel.radius z < w t → P t z = 0 := by
    rw [he t]
    exact TorusRateTest.centered_zero v j x hpl t
  have hm (t : Icc 0 T) :
      moment a.α (w t) (P t) (v.u x t) ≤ D * (Scales.H (a.L 0) j)^2 := by
    rw [he t]
    exact hb rfl h hL hb' (hp t) (hw₀ t)
  have hcentral (t : Icc 0 T) : StripMatrix.matrix v j r (x,t) = central a.α P t := by
    rw [StripMatrix.matrix,truncated_eq v j r (x,t) (mask_plateau v j r x hw' hpl t),central,he]
  intro s t
  rw [hcentral t,hcentral s,mul_assoc E D]
  exact (hrate (v.solves x) hs hw hw₀ ht).2 _ hm s s.property t t.property

/-- The bound on the actual entries, simultaneously in all data and
scales. It may be restricted to `Ici p.start` for the rate test. -/
theorem entry_rate (hα : 0 < α) (h1 : α < 1) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Parameters} {T : ℝ} (h : a.α = α)
      (hd : StripData.Conclusions a), 8 ≤ log (a.L 0) → 0 < a.L 0 →
      ∀ {v : Family a T} {x : a.space} {j : ℕ} {r : Radius a T} {R : Icc 0 T → ℕ → ℝ},
      (∀ t, R t j = r.val (x,t)) → (∀ t : Icc 0 T, OldStrips.Prefix v (x,t) j (R t) A) →
      ∀ K : ℝ≥0, C * (Scales.H (a.L 0) j)^2 ≤ K → ∀ i k,
      LipschitzWith K (raw v j r (h ▸ hα) (h ▸ h1) hd x i k) := by
  obtain ⟨C,hC,hb⟩ := true_rate hα h1 hA
  refine ⟨C,hC,?_⟩
  intro a T heq hd hL hb' v x j r R hR hp K hK i k
  refine LipschitzWith.of_dist_le_mul (fun t s ↦ ?_)
  rw [dist_eq_norm]
  refine (entry_le (StripMatrix.matrix v j r (x,t)) (StripMatrix.matrix v j r (x,s)) i k).trans
    ((hb heq hd hL hb' hR hp s t).trans ?_)
  change C * _ * ‖t.val-s.val‖ ≤ (K:ℝ) * dist t.val s.val
  rw [dist_eq_norm]
  exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)

/-- The Lipschitz budget from Step 4 and the tolerance from Step 3 work
simultaneously once the previous logarithmic scale is large. The true
rate is a conclusion. Only the rate of the prediction and the size of
the comparison error remain as inputs from the other steps. -/
theorem eventually_tests {γ Ch : ℝ} (hα : 0 < α) (h1 : α < 1)
    (hγ : 0 < γ) (hCh : 0 ≤ Ch) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ {a : Parameters} {T : ℝ} (heq : a.α = α)
      (hd : StripData.Conclusions a), 8 ≤ log (a.L 0) → 0 < a.L 0 →
      ∀ {v : Family a T} {x : a.space} {j : ℕ} (q : Outer.Prediction a T)
        (δ : Icc 0 T → ℕ → ℝ),
      (∀ t, γ * δ t j = q.radius.val (x,t)) →
      (∀ t i, i ≤ j → 0 < δ t i) → (∀ t, γ * δ t 0 < π/2) →
      (∀ t i, i < j → δ t (i+1) ≤ δ t i) →
      (∀ t i, i ≤ j → a.amplitude x i * (δ t i)^(-a.α) ≤ 2 * Scales.H (a.L 0) i) →
      (∀ t i, i ≤ j → ∀ z, Kernel.radius z < 2*(γ*δ t i) → v.strip i (x,t) z = 1) →
      (Scales.H (a.L 0) j)^2 * ℓ ^ (5/4 : ℝ) ≤ q.lip →
      (1/2:ℝ) * exp (-((ℓ ^ (5/4 : ℝ)) ^ (1/10 : ℝ))) ≤ q.tolerance →
      (∀ i k, LipschitzOnWith (Ch * (Scales.H (a.L 0) j)^2).toNNReal
        (q.predicted x i k) (Ici q.start)) →
      (∀ i k t, |raw v j q.radius (heq ▸ hα) (heq ▸ h1) hd x i k t - q.predicted x i k t| ≤
        2 * exp (-(α^2 / 200) * ℓ ^ (1/2 : ℝ))) →
      q.Tests v j (heq ▸ hα) (heq ▸ h1) hd x := by
  obtain ⟨C,hC,hb⟩ := entry_rate hα h1 (show 0 ≤ 2 * γ^(-α) by positivity)
  filter_upwards [Projection.eventually_caps hα C Ch] with ℓ hℓ
  intro a T heq hd hL hb' v x j q δ hR hpos hπ hmono hν hplat hlip htol hM he
  subst α
  let H := Scales.H (a.L 0) j
  let R := fun t i ↦ γ*δ t i
  have hp (t : Icc 0 T) : OldStrips.Prefix v (x,t) j (R t) (2 * γ^(-a.α)) :=
    OldStrips.prefix_of_widths hγ (hpos t) (hπ t) (hmono t) (hν t) (hplat t)
  have hK := hb rfl hd hL hb' hR hp (C * H^2).toNNReal (Real.le_coe_toNNReal _)
  have hmask : ∀ t, q.radius.val (x,t) ≤ 2 * q.radius.val (x,t) :=
    fun t ↦ by linarith [q.radius.pos (x,t)]
  refine ⟨fun i k t ↦ ((he i k t).trans hℓ.1).trans htol,
    ⟨(C * H^2).toNNReal,(Ch * H^2).toNNReal,?_,fun i k ↦ (hK i k).lipschitzOnWith,hM⟩,
    mask_plateau v j q.radius x hmask (common_plateau hR hp)⟩
  rw [← NNReal.coe_le_coe,NNReal.coe_add,Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity),← add_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left hℓ.2 (sq_nonneg H)).trans hlip

end Gsqg.TorusAnnuli
