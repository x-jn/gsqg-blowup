module

public import Gsqg.StripRemainder
public import Gsqg.Shift
public import Gsqg.FourierUnique
public import Gsqg.HeatGradient

@[expose] public section

/-!
# Splitting the physical velocity (Lemma 6.17)

The rotated local kernel vanishes at every source point outside the central
cell. The inside tail instead uses the uncut plane kernel on the whole
moving rectangle. Both identities retain the physical cell in the torus
convolution until the support argument has been made.
-/

noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Topology ContDiff

namespace Gsqg.VelocitySplit
open StripRegions MovingFrame StripRemainder

variable {X : Type*} [TopologicalSpace X] {α C d : ℝ} {ρ : ℝ → ℝ}
variable (N : Rect X) (p : X)

/-- A physical point outside the cell cannot meet this rotated cutoff. -/
theorem support_cell (hd : 0 < d) (hc : HeatCutoff.Cutoff ρ C)
    {ζ y : Point} (hs : 2 * N.δ p * (‖ζ‖ + d) ≤ π) (hy : y ∉ cell) :
    Kernel.rotate (HeatCutoff.frame (N.unit p))
      (Kernel.velocity (Kernel.potential α (HeatKernel.coefficient α) ρ (N.δ p*d)⁻¹))
      (N.forward p ζ - y) = 0 := by
  have hh : d < ‖ζ - N.inverse p y‖ := by
    by_contra! h
    apply hy
    rw [TorusKernel.cell_eq,mem_closedBall_zero_iff,← N.forward_inverse p y]
    apply (N.forward_norm p _).2.trans
    apply le_trans _ hs
    apply mul_le_mul_of_nonneg_left _ (mul_pos (by norm_num) (N.pos p)).le
    rw [norm_sub_rev] at h
    linarith [norm_sub_norm_le (N.inverse p y) ζ]
  have ht : (HeatCutoff.frame (N.unit p)).symm (N.forward p ζ - y) =
      N.δ p • (ζ - N.inverse p y) := by
    conv_lhs => rw [← N.forward_inverse p y, ← map_sub]
    change transpose (N.e p) (N.δ p • rotation (N.e p) _) = _
    rw [map_smul,transpose_rotation (N.unit p)]
  have hb : 1 < (N.δ p*d)⁻¹ * ‖N.δ p • (ζ - N.inverse p y)‖ := by
    rw [inv_mul_eq_div,lt_div_iff₀ (mul_pos (N.pos p) hd),one_mul,norm_smul,
      Real.norm_eq_abs,abs_of_pos (N.pos p)]
    exact mul_lt_mul_of_pos_left hh (N.pos p)
  rw [Kernel.rotate,ht,(Kernel.velocity_support α (HeatKernel.coefficient α)
    (ρ := ρ) (fun t h => hc.support t h.le) _ _ hb).eq_of_nhds,Pi.zero_apply,map_zero]

/-- Recover the full local plane convolution, with the inverse frame acting
on vectors and the δ⁻ᵅ factor acting on the amplitude. -/
theorem local_scale (hd : 0 < d) (hc : HeatCutoff.Cutoff ρ C) (f : Field)
    {ζ : Point} (hs : 2 * N.δ p * (‖ζ‖ + d) ≤ π) :
    N.inverse p (TorusKernel.velocity (Kernel.rotate (HeatCutoff.frame (N.unit p))
      (Kernel.velocity (Kernel.potential α (HeatKernel.coefficient α) ρ (N.δ p*d)⁻¹)))
      f (N.forward p ζ)) =
    N.δ p ^ (-α) • Kernel.convolve
      (Kernel.velocity (Kernel.potential α (HeatKernel.coefficient α) ρ d⁻¹))
      (fun y => f (N.forward p y)) ζ := by
  have ht := Kernel.convolution_scale α (HeatKernel.coefficient α) ρ d⁻¹ (N.pos p)
    (HeatCutoff.frame (N.unit p)) (HeatCutoff.frame_det (N.unit p)) f ζ
  rw [div_eq_mul_inv,← mul_inv_rev] at ht
  refine Eq.trans ?_ ht
  change N.inverse p _ = N.inverse p (Kernel.convolve _ f (N.forward p ζ))
  congr 1
  rw [TorusKernel.velocity, Kernel.convolve_eq]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    rw [support_cell N p hd hc hs hy,smul_zero]

theorem self_split (a : ℝ) (hd : 0 < d) (hα : 0 < α) (h1 : α < 1)
    (hc : HeatCutoff.Cutoff ρ C) {f : Field} {B : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict cell))
    (hB : ∀ᵐ y ∂volume.restrict cell, ‖f y‖ ≤ B) {ζ : Point}
    (hx : ‖N.forward p ζ‖ ≤ π/2) (hs : 2 * N.δ p * (‖ζ‖ + d) ≤ π) :
    N.inverse p (a • TorusKernel.velocity (HeatVelocity.kernel α) f (N.forward p ζ)) =
    N.inverse p (a • TorusKernel.velocity (error α ρ d (N.inverse p)) f (N.forward p ζ)) +
    (a * N.δ p ^ (-α)) • Kernel.convolve
      (Kernel.velocity (Kernel.potential α (HeatKernel.coefficient α) ρ d⁻¹))
      (fun y => f (N.forward p y)) ζ := by
  have he := (eq_sub_iff_add_eq.mp (velocity_sub N p d hα h1 hc hf hB hx)).symm
  rw [he,smul_add,map_add,map_smul (N.inverse p) a (TorusKernel.velocity
    (Kernel.rotate _ _) f _),local_scale N p hd hc f hs,smul_smul]

private theorem cell_bound {f : Field} (hf : Continuous f) :
    ∃ B : ℝ, ∀ᵐ y ∂volume.restrict cell, ‖f y‖ ≤ B := by
  obtain ⟨b,hb⟩ := (isCompact_Icc : IsCompact cell).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨b,(ae_restrict_mem measurableSet_Icc).mono hb⟩

private theorem continuous_integrable (hα : 0 < α) (h1 : α < 1) {f : Field}
    (hf : Continuous f) (x : Point) :
    Integrable (fun y => f y • HeatVelocity.kernel α (x-y)) (volume.restrict cell) := by
  obtain ⟨_,hB⟩ := cell_bound hf
  exact HeatVelocity.convolution_exists hα h1 hf.aestronglyMeasurable hB x

section Physical
open StripSpace StripSpace.Parameters StripSource
variable {a : Parameters} {T : ℝ} (v : Family a T) (j : ℕ)

theorem shifted_velocity (hα : 0 < a.α) (h1 : a.α < 1) (p : a.space × Icc 0 T) (b : ℝ) :
    v.u p.1 p.2 = TorusKernel.velocity (HeatVelocity.kernel a.α)
      (fun y => v.θ p.1 p.2 y - b) := by
  have hs := v.solves p.1
  have hf := Lifetime.slice hs p.2.property
  have hc : Continuous (fun y => v.θ p.1 p.2 y - b) := hf.1.continuous.sub continuous_const
  have hp : Periodic (fun y => v.θ p.1 p.2 y - b) := fun y k => by simp only [hf.2 y k]
  obtain ⟨_,hB⟩ := cell_bound hc
  exact FourierUnique.velocity_unique (Transport.velocity_slice hs p.2.property).continuous
    (HeatVelocity.velocity_continuous hα h1 hc hp) (hs.velocityPeriodic _ p.2.property)
    (HeatVelocity.velocity_periodic _ _)
    (Shift.velocity_sub_const hf.1.continuous (hs.law _ p.2.property) b)
    (HeatVelocity.velocity_law hα h1 hc.aestronglyMeasurable hB)

/-- The three physical contributions are obtained from the Fourier law
of the given solution. Only the older strips are centered. -/
theorem physical_split (ha : StripData.Conclusions a) (hα : 0 < a.α) (h1 : a.α < 1)
    (p : a.space × Icc 0 T) (z : Point) :
    v.u p.1 p.2 z =
      TorusKernel.velocity (HeatVelocity.kernel a.α) (v.centeredSum j p) z +
      a.amplitude p.1 (j+1) • TorusKernel.velocity (HeatVelocity.kernel a.α) (v.strip (j+1) p) z +
      TorusKernel.velocity (HeatVelocity.kernel a.α) (v.tail (j+1) p) z := by
  let b := ∑ i ∈ Finset.range (j+1), a.amplitude p.1 i
  have he (y : Point) : v.θ p.1 p.2 y - b =
      v.centeredSum j p y + a.amplitude p.1 (j+1) * v.strip (j+1) p y + v.tail (j+1) p y := by
    rw [v.split ha (j+1), Finset.sum_range_succ _ (j+1)]
    simp only [Family.centeredSum, mul_sub, mul_one, Finset.sum_sub_distrib,b]
    ring
  have hO := continuous_integrable hα h1 (StripMatrix.centered_smooth v j p).1.continuous z
  have hQ := continuous_integrable hα h1 (StripMatrix.strip_smooth v (j+1) p).1.continuous z
  have hT := continuous_integrable hα h1 (tail_smooth v (j+1) ha p).1.continuous z
  have hA := hQ.smul (a.amplitude p.1 (j+1))
  rw [shifted_velocity v hα h1 p b]
  simp only [TorusKernel.velocity,he,add_smul,mul_smul]
  have hsum := integral_add (hO.add hA) hT
  have hsum₀ := integral_add hO hA
  simp only [Pi.add_apply,Pi.smul_apply] at hsum hsum₀
  rw [hsum,hsum₀,integral_smul]

end Physical

/-- The uncut singular part is rotationally invariant as a vector kernel. -/
theorem plane_scale (f : Field) (ζ : Point) :
    N.inverse p (Kernel.convolve (HeatAnalytic.plane α) f (N.forward p ζ)) =
    N.δ p ^ (-α) • Kernel.convolve (HeatAnalytic.plane α) (fun y => f (N.forward p y)) ζ := by
  have hpot (σ : ℝ) :
      Kernel.potential α (HeatKernel.coefficient α) (fun _ => 1) σ =
        HeatAnalytic.planePotential α := by
    funext z
    simp [Kernel.potential, HeatAnalytic.planePotential]
  have hr := HeatCutoff.localized_eq (N.unit p) α (fun _ => 1) 1
  have hl : HeatCutoff.localized α (fun _ => 1) 1 (N.e p) =
      HeatAnalytic.planePotential α := by
    funext z
    simp [HeatCutoff.localized]
  rw [hpot,hl] at hr
  have ht := Kernel.convolution_scale α (HeatKernel.coefficient α) (fun _ => 1) 0 (N.pos p)
    (HeatCutoff.frame (N.unit p)) (HeatCutoff.frame_det (N.unit p)) f ζ
  rw [hpot,hr,hpot] at ht
  exact ht

theorem inside_eq (f : X → Field) (k : Mat → Point → Point) (ζ : Point) :
    inside N f k p ζ = TorusKernel.velocity (k (N.inverse p))
      ((N.region p).indicator (f p)) (N.forward p ζ) := by
  rw [inside, TorusKernel.velocity, ← setIntegral_indicator (N.compact p).measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ∈ N.region p <;> simp [h,response]

theorem inside_split (hα : 0 < α) (h1 : α < 1) {f : Field} {B : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict cell))
    (hB : ∀ᵐ y ∂volume.restrict cell, ‖f y‖ ≤ B) (hz : ∀ y ∉ cell, f y = 0)
    {x : Point} (hx : ‖x‖ ≤ π/2) :
    TorusKernel.velocity (HeatVelocity.kernel α) f x =
      TorusKernel.velocity (HeatAnalytic.regular α) f x +
      Kernel.convolve (HeatAnalytic.plane α) f x := by
  have hc : ContinuousOn (fun y => HeatAnalytic.regular α (x-y)) cell := by
    apply (HeatAnalytic.regular_smooth hα h1).continuousOn.comp
      (f := fun y : Point => x-y) (continuous_const.sub continuous_id).continuousOn
    intro y hy
    rw [TorusKernel.cell_eq,mem_closedBall_zero_iff] at hy
    exact HeatRegularity.box_mem (by linarith [norm_sub_le x y])
  have hi : Integrable (fun y => f y • HeatAnalytic.regular α (x-y)) (volume.restrict cell) :=
    (hc.integrableOn_compact (isCompact_Icc : IsCompact cell)).bdd_smul B hf hB
  have ht := HeatVelocity.convolution_exists hα h1 hf hB x
  rw [add_comm,← sub_eq_iff_eq_add,TorusKernel.velocity,TorusKernel.velocity,
    ← integral_sub ht hi,Kernel.convolve_eq]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := cell)
    (fun y hy => by rw [hz y hy,zero_smul]))
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  change y ∈ cell at hy
  dsimp only
  rw [TorusKernel.cell_eq,mem_closedBall_zero_iff] at hy
  rw [HeatCutoff.kernel_all hα h1 (HeatRegularity.box_mem (by linarith [norm_sub_le x y])),
    smul_add,add_sub_cancel_right]

theorem region_cell {R : ℝ} (hr : N.r p ≤ R) (hs : N.s p ≤ R)
    (hR : 2 * N.δ p * R ≤ π) : N.region p ⊆ cell := by
  intro y hy
  rw [TorusKernel.cell_eq,mem_closedBall_zero_iff]
  exact (N.region_in_ball hr hs hy).trans hR

theorem pull_indicator (f : Field) :
    (fun y => (N.region p).indicator f (N.forward p y)) =
      (box (N.r p) (N.s p)).indicator (fun y => f (N.forward p y)) := by
  funext y
  have h : N.forward p y ∈ N.region p ↔ y ∈ box (N.r p) (N.s p) := by
    rw [N.mem_iff,N.inverse_forward]; rfl
  by_cases hy : y ∈ box (N.r p) (N.s p)
  · rw [indicator_of_mem (h.mpr hy), indicator_of_mem hy]
  · rw [indicator_of_notMem (mt h.mp hy),indicator_of_notMem hy]

theorem pull_outside (f : Field) :
    (fun y => (N.region p)ᶜ.indicator f (N.forward p y)) =
      (box (N.r p) (N.s p))ᶜ.indicator (fun y => f (N.forward p y)) := by
  funext y
  simp only [Set.indicator,mem_compl_iff,N.mem_iff,N.inverse_forward,box,Set.mem_ofPred_eq]

theorem convolve_indicator_mul (k : Point → Point) (f : Field) (s : Set Point) (b : ℝ)
    (x : Point) :
    Kernel.convolve k (s.indicator (fun y => b * f y)) x =
      b • Kernel.convolve k (s.indicator f) x := by
  have he : s.indicator (fun y => b * f y) = fun y => b * s.indicator f y := by
    funext y
    by_cases hy : y ∈ s <;> simp [hy]
  simp only [he, Kernel.convolve, mul_smul, integral_smul]

private theorem indicator_bound {s : Set Point} {f : Field} (hf : Continuous f) :
    ∃ B : ℝ, ∀ᵐ y ∂volume.restrict cell, ‖s.indicator f y‖ ≤ B := by
  obtain ⟨B,hB⟩ := cell_bound hf
  refine ⟨max 0 B,?_⟩
  filter_upwards [hB] with y hy
  by_cases h : y ∈ s
  · rw [indicator_of_mem h]
    exact hy.trans (le_max_right _ _)
  · rw [indicator_of_notMem h,norm_zero]
    exact le_max_left _ _

theorem partition {s : Set Point} (hs : MeasurableSet s) (hα : 0 < α) (h1 : α < 1)
    {f : Field} (hf : Continuous f) (x : Point) :
    TorusKernel.velocity (HeatVelocity.kernel α) f x =
      TorusKernel.velocity (HeatVelocity.kernel α) (sᶜ.indicator f) x +
      TorusKernel.velocity (HeatVelocity.kernel α) (s.indicator f) x := by
  obtain ⟨_,hI⟩ := indicator_bound (s := s) hf
  obtain ⟨_,hO⟩ := indicator_bound (s := sᶜ) hf
  have hi := HeatVelocity.convolution_exists hα h1
    (hf.aestronglyMeasurable.indicator hs) hI x
  have ho := HeatVelocity.convolution_exists hα h1
    (hf.aestronglyMeasurable.indicator hs.compl) hO x
  rw [TorusKernel.velocity,TorusKernel.velocity,TorusKernel.velocity,← integral_add ho hi]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ s <;> simp [hy]

theorem inside_scale (hα : 0 < α) (h1 : α < 1) (hn : N.region p ⊆ cell)
    {f : X → Field} (hf : Continuous (f p)) {ζ : Point} (hx : ‖N.forward p ζ‖ ≤ π/2) :
    N.inverse p (TorusKernel.velocity (HeatVelocity.kernel α)
      ((N.region p).indicator (f p)) (N.forward p ζ)) =
    N.inverse p (inside N f (fun _ => HeatAnalytic.regular α) p ζ) +
    Kernel.convolve (HeatAnalytic.plane α)
      ((box (N.r p) (N.s p)).indicator (fun y => N.δ p ^ (-α) * f p (N.forward p y))) ζ := by
  obtain ⟨_,hB⟩ := indicator_bound (s := N.region p) hf
  have he := inside_split hα h1
    (hf.aestronglyMeasurable.indicator (N.compact p).measurableSet) hB
    (fun _ hy => indicator_of_notMem (mt (@hn _) hy) _) hx
  rw [he,map_add,inside_eq,plane_scale,pull_indicator]
  exact congrArg (_ + ·) (convolve_indicator_mul _ (fun y => f p (N.forward p y)) _ _ _).symm

theorem outside_scale (hd : 0 < d) (hα : 0 < α) (h1 : α < 1)
    (hc : HeatCutoff.Cutoff ρ C) {f : X → Field} (hf : Continuous (f p))
    {ζ : Point} (hx : ‖N.forward p ζ‖ ≤ π/2) (hs : 2 * N.δ p * (‖ζ‖ + d) ≤ π)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    N.inverse p (TorusKernel.velocity (HeatVelocity.kernel α)
      ((N.region p)ᶜ.indicator (f p)) (N.forward p ζ)) =
    N.inverse p (outside N f (error α ρ d) p ζ) +
    (a * N.δ p ^ (-α) * (b/a)) • Kernel.convolve
      (Kernel.velocity (Kernel.potential α (HeatKernel.coefficient α) ρ d⁻¹))
      ((box (N.r p) (N.s p))ᶜ.indicator (fun y => b⁻¹ * f p (N.forward p y))) ζ := by
  obtain ⟨_,hB⟩ := indicator_bound (s := (N.region p)ᶜ) hf
  have he := self_split N p 1 hd hα h1 hc
    (hf.aestronglyMeasurable.indicator (N.compact p).measurableSet.compl) hB hx hs
  rw [one_smul,one_smul,one_mul,pull_outside] at he
  rw [he,outside_eq,convolve_indicator_mul _ (fun y => f p (N.forward p y)),smul_smul]
  have ht : a * N.δ p ^ (-α) * (b/a) * b⁻¹ = N.δ p ^ (-α) := by field_simp
  rw [ht]

section Actual
open StripSpace StripSpace.Parameters StripSource
variable {a : Parameters} {T : ℝ} (v : Family a T) (j : ℕ)

/-- Total amplitude strictly after strip j. -/
def mass (x : a.space) (j : ℕ) := ∑' n, a.amplitude x (j+1+n)

theorem mass_bounds (ha : StripData.Conclusions a) (x : a.space) (j : ℕ) :
    0 < mass x j ∧ mass x j ≤ a.amplitude x j := by
  have h := ha.tails x j
  refine ⟨h.1.tsum_pos (fun _ => (ha.amplitudes x _).le) 0 (ha.amplitudes x _),?_⟩
  have hs : Summable (fun n => a.amplitude x (j+n)) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.add_assoc,Nat.add_comm 1] using h.1
  have ht := hs.tsum_eq_zero_add
  simp only [Nat.add_zero,← Nat.add_assoc] at ht
  have he : (∑' n, a.amplitude x (j+n)) = a.amplitude x j + mass x j := by
    rw [ht]
    exact congrArg (_ + ·) (tsum_congr fun i => by rw [Nat.add_right_comm])
  unfold mass at he ⊢
  linarith [h.2.2.2]

theorem older_eq (O N : Rect (a.space × Icc 0 T)) (p : a.space × Icc 0 T)
    (hON : O.forward p = N.forward p) (hO : ∀ z ∈ O.region p, v.centeredSum j p z = 0)
    (ζ : Point) :
    StripExterior.exterior O (v.centeredSum j) a.α p ζ =
      TorusKernel.velocity (HeatVelocity.kernel a.α) (v.centeredSum j p) (N.forward p ζ) := by
  have he : (O.region p)ᶜ.indicator (v.centeredSum j p) = v.centeredSum j p := by
    funext z
    by_cases hz : z ∈ O.region p
    · simp [hz,hO z hz]
    · simp [hz]
  rw [StripExterior.exterior,he,hON]


/-- Lemma 6.17, identity (ou:splitE). Neither a velocity decomposition
nor a periodic continuation of the rough source is assumed. -/
theorem split (ha : StripData.Conclusions a) (hα : 0 < a.α) (h1 : a.α < 1)
    (M : (a.space × Icc 0 T) → Mat) (O N : Rect (a.space × Icc 0 T))
    (p : a.space × Icc 0 T) (hON : O.forward p = N.forward p)
    (hO : ∀ z ∈ O.region p, v.centeredSum j p z = 0)
    (hn : N.region p ⊆ cell) (hd : 0 < d) (hc : HeatCutoff.Cutoff ρ C)
    {ζ : Point} (hx : ‖N.forward p ζ‖ ≤ π/2) (hs : 2 * N.δ p * (‖ζ‖ + d) ≤ π) :
    N.inverse p (v.u p.1 p.2 (N.forward p ζ) - M p (N.forward p ζ)) =
    raw v j M O N ρ d p ζ +
      Kernel.convolve (HeatAnalytic.plane a.α)
        ((box (N.r p) (N.s p)).indicator (fun y =>
          N.δ p ^ (-a.α) * v.tail (j+1) p (N.forward p y))) ζ +
      (a.amplitude p.1 (j+1) * N.δ p ^ (-a.α)) • Kernel.convolve
        (Kernel.velocity (Kernel.potential a.α (HeatKernel.coefficient a.α) ρ d⁻¹))
        (fun y => v.strip (j+1) p (N.forward p y)) ζ +
      (a.amplitude p.1 (j+1) * N.δ p ^ (-a.α) *
        (mass p.1 (j+1)/a.amplitude p.1 (j+1))) • Kernel.convolve
        (Kernel.velocity (Kernel.potential a.α (HeatKernel.coefficient a.α) ρ d⁻¹))
        ((box (N.r p) (N.s p))ᶜ.indicator (fun y =>
          (mass p.1 (j+1))⁻¹ * v.tail (j+1) p (N.forward p y))) ζ := by
  have hf := (StripMatrix.strip_smooth v (j+1) p).1.continuous
  have ht := (tail_smooth v (j+1) ha p).1.continuous
  obtain ⟨_,hB⟩ := cell_bound hf
  have he := self_split N p (a.amplitude p.1 (j+1)) hd hα h1 hc
    hf.aestronglyMeasurable hB hx hs
  have hi := inside_scale N p hα h1 hn (f := v.tail (j+1)) ht hx
  have ho := outside_scale N p hd hα h1 hc (f := v.tail (j+1)) ht hx hs
    (ha.amplitudes p.1 (j+1)) (mass_bounds ha p.1 (j+1)).1
  have hq : entire N (v.strip (j+1)) (error a.α ρ d) p ζ =
      TorusKernel.velocity (error a.α ρ d (N.inverse p)) (v.strip (j+1) p) (N.forward p ζ) := rfl
  rw [physical_split v j ha hα h1,partition (N.compact p).measurableSet hα h1 ht,
    raw,older_eq v j O N p hON hO,hq]
  simp only [map_sub,map_add]
  rw [he,hi,ho]
  abel

end Actual

section Estimates

theorem inverse_norm (z : Point) :
    ‖N.inverse p z‖ ≤ (N.δ p)⁻¹ * (2 * ‖z‖) := by
  change ‖(N.δ p)⁻¹ • transpose (N.e p) z‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (N.pos p))]
  exact mul_le_mul_of_nonneg_left (((transpose _).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (HeatCutoff.transpose_norm (N.unit p)) (norm_nonneg _)))
    (inv_pos.mpr (N.pos p)).le

theorem forward_radius (z : Point) :
    Kernel.radius (N.forward p z) = N.δ p * Kernel.radius z := by
  have h := HeatCutoff.transpose_radius (N.unit p) (rotation (N.e p) z)
  rw [transpose_rotation (N.unit p)] at h
  change Kernel.radius (N.δ p • rotation (N.e p) z) = _
  rw [Kernel.radius_smul (N.pos p),h]

/-- A bound at the physical scale yields one uniform constant in moving
coordinates for every strip, time and datum. -/
theorem scaled_holder (h1 : α < 1) {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    {f : Field} (ζ : Point)
    (hv : ‖TorusKernel.velocity (HeatVelocity.kernel α) f (N.forward p ζ)‖ ≤
      K * B * Kernel.radius (N.forward p ζ) ^ (1-α)) :
    ‖N.inverse p (TorusKernel.velocity (HeatVelocity.kernel α) f (N.forward p ζ))‖ ≤
      (2 * K * 2 ^ (1-α)) * (B * N.δ p ^ (-α)) * ‖ζ‖ ^ (1-α) := by
  have hδ := N.pos p
  have hz : 0 ≤ Kernel.radius ζ := (norm_nonneg _).trans (Kernel.norm_le_radius _)
  have he : N.δ p ^ (1-α) = N.δ p * N.δ p ^ (-α) := by
    rw [sub_eq_add_neg,Real.rpow_add hδ,Real.rpow_one]
  rw [forward_radius,Real.mul_rpow hδ.le hz,he] at hv
  refine (inverse_norm N p _).trans ?_
  calc
    _ ≤ (N.δ p)⁻¹ * (2 * (K * B * ((N.δ p * N.δ p ^ (-α)) *
        (2 * ‖ζ‖) ^ (1-α)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply hv.trans
      gcongr
      exact Kernel.radius_le _
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg _)]
      field_simp

open StripSpace StripSpace.Parameters StripSource
variable {a : Parameters} {T : ℝ} (v : Family a T) (j : ℕ)

/-- Control the older contribution by the Taylor remainder of Lemma 6.16. -/
theorem linear_error (z : Point) {b : ℝ} (hz : ‖z‖ ≤ N.δ p / 2 * b) :
    ‖N.inverse p z‖ ≤ b := by
  have hδ := N.pos p
  apply (inverse_norm N p z).trans
  rw [inv_mul_le_iff₀ hδ]
  linarith

theorem self_speed (α : ℝ) (z : Point) {a H : ℝ} (ha : 0 ≤ a)
    (hH : a * N.δ p ^ (-α) ≤ 2*H) :
    ‖N.inverse p (a • z)‖ ≤ 2 * H * (2 * N.δ p ^ (α-1) * ‖z‖) := by
  have hδ := N.pos p
  apply (inverse_norm N p _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
  calc
    _ = (a * N.δ p ^ (-α)) * (2 * N.δ p ^ (α-1) * ‖z‖) := by
      rw [Real.rpow_sub hδ,Real.rpow_one,Real.rpow_neg hδ.le]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hH (by positivity)

/-- Exact norm bookkeeping before choosing either a Hölder or a shell
estimate for the current strip. -/
theorem three_terms (ha : StripData.Conclusions a) (hα : 0 < a.α) (h1 : a.α < 1)
    (N : Rect (a.space × Icc 0 T)) (p : a.space × Icc 0 T) (M : Mat)
    (ζ : Point) {b : ℝ} (ho : ‖TorusKernel.velocity (HeatVelocity.kernel a.α)
      (v.centeredSum j p) (N.forward p ζ) - M (N.forward p ζ)‖ ≤ N.δ p / 2 * b) :
    ‖N.inverse p (v.u p.1 p.2 (N.forward p ζ) - M (N.forward p ζ)) -
      N.inverse p (a.amplitude p.1 (j+1) • TorusKernel.velocity (HeatVelocity.kernel a.α)
        (v.strip (j+1) p) (N.forward p ζ))‖ ≤
      b + ‖N.inverse p (TorusKernel.velocity (HeatVelocity.kernel a.α)
        (v.tail (j+1) p) (N.forward p ζ))‖ := by
  rw [physical_split v j ha hα h1,← map_sub]
  have rearrange (u q t m : Point) : u + q + t - m - q = u - m + t := by abel
  rw [rearrange,map_add]
  exact (norm_add_le _ _).trans (add_le_add (linear_error N p _ ho) le_rfl)

def Bound (a : Parameters) (C : ℝ) : Prop :=
  ∀ {T : ℝ} (v : Family a T) (j : ℕ) (N : Rect (a.space × Icc 0 T))
    (p : a.space × Icc 0 T) (M : Mat) (ζ : Point) {b : ℝ},
    ‖TorusKernel.velocity (HeatVelocity.kernel a.α)
      (v.centeredSum j p) (N.forward p ζ) - M (N.forward p ζ)‖ ≤ N.δ p / 2 * b →
    (‖N.inverse p (v.u p.1 p.2 (N.forward p ζ) - M (N.forward p ζ)) -
      N.inverse p (a.amplitude p.1 (j+1) • TorusKernel.velocity (HeatVelocity.kernel a.α)
        (v.strip (j+1) p) (N.forward p ζ))‖ ≤
      b + C * mass p.1 (j+1) * N.δ p ^ (-a.α) * ‖ζ‖ ^ (1-a.α)) ∧
    (‖N.inverse p (v.u p.1 p.2 (N.forward p ζ) - M (N.forward p ζ))‖ ≤
      b + 2 * C * (a.amplitude p.1 (j+1) * N.δ p ^ (-a.α)) * ‖ζ‖ ^ (1-a.α))

/-- The constant in both estimates depends only on α. The first estimate
retains the actual velocity of the current strip for use in Lemma 6.19. -/
theorem uniform_bound (hα : 0 < α) (h1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Parameters}, a.α = α → StripData.Conclusions a → Bound a C := by
  obtain ⟨K,hK,hv⟩ := HeatGradient.velocity_holder hα h1
  refine ⟨2 * K * 2 ^ (1-α),by positivity,?_⟩
  intro a he ha T v j N p M ζ b ho
  subst α
  let C := 2 * K * 2 ^ (1-a.α)
  let q := v.strip (j+1) p
  let t := v.tail (j+1) p
  let A := a.amplitude p.1 (j+1)
  let U := N.inverse p (v.u p.1 p.2 (N.forward p ζ) - M (N.forward p ζ))
  let Q := N.inverse p (A • TorusKernel.velocity (HeatVelocity.kernel a.α) q (N.forward p ζ))
  have hA : 0 < A := ha.amplitudes p.1 _
  have hC : 0 < C := by unfold C; positivity
  have hδ := N.pos p
  have hm := mass_bounds ha p.1 (j+1)
  have ht : ∀ᵐ y ∂volume.restrict cell, ‖t y‖ ≤ mass p.1 (j+1) := by
    filter_upwards with y
    have h : t y ∈ Icc (0:ℝ) (mass p.1 (j+1)) := tail_bound ha p.1 (j+1) (v.back p y)
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  have hq : ∀ᵐ y ∂volume.restrict cell, ‖q y‖ ≤ 1 := by
    filter_upwards with y
    have h : q y ∈ Icc (0:ℝ) 1 := (a.stripBounds p.1.property).range (j+1) (v.back p y)
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  have ht' := scaled_holder N p h1 hK.le hm.1.le ζ
    (hv t _ (tail_smooth v (j+1) ha p).1.continuous.aestronglyMeasurable
      hm.1.le ht (v.tail_even h1.le (j+1) p) _).2
  have hq' := scaled_holder N p h1 hK.le zero_le_one ζ
    (hv q _ (StripMatrix.strip_smooth v (j+1) p).1.continuous.aestronglyMeasurable
      zero_le_one hq (v.strip_even h1.le (j+1) p) _).2
  have hrest : ‖U - Q‖ ≤ b + C * mass p.1 (j+1) * N.δ p ^ (-a.α) * ‖ζ‖ ^ (1-a.α) := by
    apply (three_terms v j ha hα h1 N p M ζ ho).trans
    rw [← mul_assoc (2 * K * 2 ^ (1-a.α))] at ht'
    exact add_le_add le_rfl ht'
  refine ⟨hrest,?_⟩
  change ‖U‖ ≤ b + 2 * C * (A * N.δ p ^ (-a.α)) * ‖ζ‖ ^ (1-a.α)
  have hQ : ‖Q‖ ≤ C * (A * N.δ p ^ (-a.α)) * ‖ζ‖ ^ (1-a.α) := by
    unfold Q
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hA]
    apply (mul_le_mul_of_nonneg_left hq' hA.le).trans
    unfold C
    exact le_of_eq (by ring)
  calc
    _ ≤ ‖U - Q‖ + ‖Q‖ := by simpa only [sub_add_cancel] using norm_add_le (U-Q) Q
    _ ≤ b + C * A * N.δ p ^ (-a.α) * ‖ζ‖ ^ (1-a.α) +
        C * (A * N.δ p ^ (-a.α)) * ‖ζ‖ ^ (1-a.α) := by
      apply add_le_add (hrest.trans _) hQ
      have hm' : mass p.1 (j+1) ≤ A := hm.2
      gcongr
    _ = _ := by ring

theorem velocity_bound (ha : StripData.Conclusions a) (hα : 0 < a.α) (h1 : a.α < 1) :
    ∃ C : ℝ, 0 < C ∧ Bound a C := by
  obtain ⟨C,hC,h⟩ := uniform_bound hα h1
  exact ⟨C,hC,h rfl ha⟩

end Estimates

end Gsqg.VelocitySplit
