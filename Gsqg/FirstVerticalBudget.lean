module

public import Gsqg.FirstMatrix
public import Gsqg.FirstSmoothInput

@[expose] public section

/-!
# The vertical displacement budget in Proposition 5.13(ii)

Take the physical supremum over all horizontal lifts. The convolution is
continuous in time at each fixed centre, so measurability does not require
a measurable choice of maximizer. The rounded frequency gives a periodic
correction of order L⁻²⁰⁰, smaller than the graph displacement L⁻⁷⁸.
-/

noncomputable section
namespace Gsqg.FirstVerticalBudget

open Set Filter MeasureTheory Real FirstStretch FirstScale
open FirstVelocityError (Kper Supported d)
open FirstPeriodize (lift)
open FirstTransport (plane first Shape)
open HeatVelocity (kernel)
open scoped Topology ContDiff GraphFront

set_option maxRecDepth 8192

variable {α δ T B L f hi γ : ℝ} {W : Path}

def band (δ : ℝ) := {z : Point | |z.2| ≤ δ/2}

def rate (δ : ℝ) (V : ℝ → Point → Point) (t : ℝ) :=
  ⨆ z : band δ, |(V t z).2|

/-- The actual supremum, with integrability and the pointwise majorization
needed to use it on a moving trajectory. -/
structure Budget (δ T γ : ℝ) (V : ℝ → Point → Point) : Prop where
  integrable : IntervalIntegrable (rate δ V) volume 0 T
  major : ∀ t ∈ Icc 0 T, ∀ z : Point, |z.2| ≤ δ/2 → |(V t z).2| ≤ rate δ V t
  bound : (∫ t in (0:ℝ)..T, rate δ V t) ≤ γ*δ/8

variable {V : ℝ → Point → Point}

theorem Budget.vertical (h : Budget δ T γ V) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 T ∧
      (∀ t ∈ Icc 0 T, ∀ z : Point, |z.2| ≤ δ/2 → |(V t z).2| ≤ g t) ∧
      (∫ t in (0:ℝ)..T, g t) ≤ γ*δ/8 :=
  ⟨rate δ V,h.integrable,h.major,h.bound⟩

theorem of_constant (hd : 0 < δ) (ht : 0 ≤ T)
    (hv : ∀ z, Continuous fun t : Icc 0 T => V t z)
    (hu : ∀ t ∈ Icc 0 T, ∀ z : Point, |z.2| ≤ δ/2 → |(V t z).2| ≤ B)
    (hb : T * B ≤ γ*δ/8) :
    Budget δ T γ V := by
  let z₀ : band δ := ⟨0,by change |(0:ℝ)| ≤ δ/2; rw [abs_zero]; positivity⟩
  have : Nonempty (band δ) := ⟨z₀⟩
  have H (t) (h : t ∈ Icc 0 T) : BddAbove (range fun z : band δ => |(V t z).2|) :=
    ⟨B,forall_mem_range.mpr (fun z => hu t h z z.property)⟩
  have hle (t) (h : t ∈ Icc 0 T) : rate δ V t ≤ B :=
    ciSup_le fun z => hu t h z z.property
  have hc : LowerSemicontinuous (fun t : Icc 0 T => rate δ V t) :=
    lowerSemicontinuous_ciSup (f := fun (z : band δ) (t : Icc 0 T) => |(V t z).2|)
      (fun t => H t t.property) (fun z => (hv z).snd.abs.lowerSemicontinuous)
  have hm : AEStronglyMeasurable (rate δ V) (volume.restrict (Icc 0 T)) :=
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hc.measurable).aestronglyMeasurable
  have hi : IntervalIntegrable (fun _ => B) volume 0 T := intervalIntegrable_const
  have hr : IntervalIntegrable (rate δ V) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht] at hi ⊢
    refine Integrable.mono' hi hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
    rw [Real.norm_of_nonneg (show 0 ≤ rate δ V t from (abs_nonneg _).trans (le_ciSup (H t h) z₀))]
    exact hle t h
  refine ⟨hr,fun t h z hz => le_ciSup (H t h) (⟨z,hz⟩ : band δ),
    (intervalIntegral.integral_mono_on ht hr hi hle).trans ?_⟩
  rwa [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

def vel (α δ : ℝ) (W : Path) (t : ℝ) :=
  δ^α • TorusKernel.velocity (kernel α) (W t)

def flow (α δ : ℝ) (W : Path) (t : ℝ) :=
  δ^α • Synthesis.velocity α (W t)

theorem continuous_velocity (hα : 0 < α) (h1 : α < 1)
    (h : Shape δ (Icc 0 T) W) (x : Point) :
    Continuous (fun t : Icc 0 T => vel α δ W t x) := by
  let F := fun (t : Icc 0 T) (y : Point) => W t y • kernel α (x-y)
  have hm (t : Icc 0 T) : AEStronglyMeasurable (F t) (volume.restrict cell) := by
    have hw : Continuous (W t) := continuousOn_univ.mp
      (h.reg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨t.property,trivial⟩))
    exact hw.aestronglyMeasurable.smul
      ((HeatVelocity.kernel_measurable hα h1).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hi : Integrable (fun y => ‖kernel α (x-y)‖) (volume.restrict cell) := by
    have H := HeatVelocity.convolution_exists (f := fun _ => 1) (B := 1) hα h1
      aestronglyMeasurable_const (ae_of_all _ (by simp)) x
    simpa using H.norm
  have hb (t : Icc 0 T) : ∀ᵐ y ∂volume.restrict cell, ‖F t y‖ ≤ ‖kernel α (x-y)‖ := by
    refine ae_of_all _ fun y => ?_
    rw [show F t y = _ from rfl,norm_smul,Real.norm_of_nonneg (h.range _ t.property y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.range _ t.property y).2
  have hc (y : Point) : Continuous (fun t : Icc 0 T => W t y) :=
    continuousOn_univ.mp (h.reg.continuousOn.comp
      (continuous_subtypeVal.prodMk continuous_const).continuousOn (fun t _ => ⟨t.property,trivial⟩))
  exact continuous_const.smul (continuous_of_dominated hm hb hi
    (ae_of_all _ fun y => (hc y).smul continuous_const))

theorem synthesis (hα : 0 < α) (h1 : α < 1)
    (h : Shape δ (Icc 0 T) W) (hw : ∀ t ∈ Icc 0 T, SmoothPeriodic (W t))
    (hd : 0 < δ) (ht : 0 ≤ T)
    (hu : ∀ t ∈ Icc 0 T, ∀ z : Point, |z.2| ≤ δ/2 → |(vel α δ W t z).2| ≤ B)
    (hb : T * B ≤ γ*δ/8) : Budget δ T γ (flow α δ W) := by
  have he (t) (ht : t ∈ Icc 0 T) : flow α δ W t = vel α δ W t :=
    by rw [flow,vel,HeatVelocity.velocity_eq_synthesis hα h1 (hw t ht)]
  refine of_constant hd ht (fun z => ?_) (fun t h z h' => ?_) hb
  · exact (continuous_velocity hα h1 h z).congr fun t =>
      congrFun (he t t.property).symm _
  · rw [he t h]
    exact hu t h z h'

/-- Work on the entire physical band, with no choice of horizontal
representative. The conversion multiplies the rescaled velocity by δ. -/
theorem rescale {w : Field} (hd : 0 < δ)
    (h : ∀ z : Point, |z.2| ≤ 1/2 → |(Kper α δ w z).2| ≤ B)
    (z : Point) (hz : |z.2| ≤ δ/2) :
    |(δ^α • TorusKernel.velocity (kernel α) (lift δ w) z).2| ≤ δ*B := by
  have he : δ • Kper α δ w (δ⁻¹ • z) =
      δ^α • TorusKernel.velocity (kernel α) (lift δ w) z := by
    rw [Kper,smul_inv_smul₀ hd.ne',← mul_smul,Real.rpow_sub_one hd.ne',mul_div_cancel₀ _ hd.ne']
  rw [← he]
  change |δ * _| ≤ _
  rw [abs_mul,abs_of_pos hd]
  refine mul_le_mul_of_nonneg_left (h _ ?_) hd.le
  change |δ⁻¹ * z.2| ≤ 1/2
  rw [abs_mul,abs_of_pos (inv_pos.mpr hd),inv_mul_eq_div,div_le_iff₀ hd]
  linarith

/-- First-scale pointwise estimate, keeping the periodic error term
separate from the flat-profile subtraction. -/
theorem pointwise (hα : 0 < α) (h1 : α < 1) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ {w : Field} {δ B : ℝ} {P : Weighted.Front}, P.ε ≤ 1/10 →
      0 < δ → δ ≤ 1 → Continuous w → (∀ z, w z ∈ Icc (0:ℝ) 1) →
      (∀ z : Point, 23/20 ≤ |z.2| → w z = 0) →
      (∀ X Y, w (X+2*π/δ,Y) = w (X,Y)) →
      (∀ z, |w z - StripVelocityCore.background (Weighted.p P) z| ≤ B) →
      ∀ z : Point, |z.2| ≤ δ/2 →
        |(δ^α • TorusKernel.velocity (kernel α) (lift δ w) z).2| ≤ δ*(C*δ^α + D*B) := by
  obtain ⟨C,hC⟩ := FirstVelocityError.uniform hα h1
  obtain ⟨D,hD,hK⟩ := StripVelocityCore.measurable_velocity GevreyBump.cutoff hα h1
  have hc := hC.positive
  refine ⟨8*π*C*1,D,by positivity,hD,?_⟩
  intro w δ B P he hd hu hw hb hs hp hh
  have H : Supported w := ⟨fun z hz => hs z (by linarith),hw⟩
  have H' (z) : ‖w z‖ ≤ 1 := (Real.norm_of_nonneg (hb z).1).trans_le (hb z).2
  refine rescale hd (fun z hz => ?_)
  let u := LevelVelocity.Kd GevreyBump.ρ α (d δ) w z
  have hkd : |u.2| ≤ D*B :=
    (hK (FirstVelocityError.d_pos hd) (KernelProfile.Signed.front P he)
      hw.aestronglyMeasurable hb (fun z hz => hs z (by linarith)) hh z).2
  have hk : |(Kper α δ w z).2 - u.2| ≤ 8*π*C*1*δ^α :=
    (norm_snd_le (Kper α δ w z - u)).trans
      (hC.velocity hα h1 hd hu H H' hp z (by linarith))
  linarith only [hkd,hk,abs_sub_abs_le_abs_sub (Kper α δ w z).2 u.2]

theorem scale (hα : 0 < α) (h1 : α < 1)
    (hL : 2 ≤ L) (hf : 0 < f) (hh : f ≤ hi) (hl : hi ≤ L) :
    let δ := f / (waveCount α L : ℝ)
    0 < δ ∧ δ ≤ 1 ∧ δ^α ≤ hi^α * freq L := by
  have hN := (waveCount_bounds hα h1 hL).2.1
  have hL' : 1 ≤ L := by linarith
  have h0 := zero_lt_one.trans_le hL'
  have hhi := hf.trans_le hh
  refine ⟨(first_amplitude_pos hα h1 hL hf).2.1,
    (div_le_one (h0.trans_le hN)).mpr (hh.trans (hl.trans hN)),
    (reciprocal_period_bounds hα h1 hL hf hh).1.trans ?_⟩
  rw [div_eq_mul_inv,← inv_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ hL') (by norm_num : (78:ℕ) ≤ 200)) (by positivity)

theorem small (K : ℝ) (hg : 0 < γ) :
    ∀ᶠ L in atTop, ∀ δ : ℝ, 0 < δ → time L * (δ*(K*freq L)) ≤ γ*δ/8 := by
  have he : Tendsto (fun L : ℝ => L⁻¹^38) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (38:ℕ) ≠ 0)] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 38
  filter_upwards [eventually_gt_atTop 0,(he.const_mul K).eventually
    (ge_mem_nhds (show K*0 < γ/8 by rw [mul_zero]; positivity))] with L hl hh
  intro δ hd
  have h : K * L⁻¹ ^ 38 ≤ γ/8 := hh
  calc
    time L * (δ*(K*freq L)) = δ*(K*L⁻¹^38) := by unfold time freq; field_simp
    _ ≤ δ*(γ/8) := mul_le_mul_of_nonneg_left h hd.le
    _ = γ*δ/8 := by ring

def PeriodicGraph (P : Weighted.Front) (L f δ : ℝ) (Z : LevelGraph.Point → ℝ) :=
  ∀ t ∈ full L, ∀ x, ∀ y ∈ LevelGraph.bands P.ε,
    Z ((t,x+f*(2*π/δ)),y) = Z ((t,x),y)

def Displacement (P : Weighted.Front) (L : ℝ) (Z : LevelGraph.Point → ℝ) :=
  ∀ t ∈ full L, ∀ x, ∀ y ∈ LevelGraph.bands P.ε, |Z ((t,x),y)| ≤ 4*freq L

/-- Uniform over all first graph data. The upper frequency cap, front,
and exponent are fixed before choosing the large-L threshold. -/
theorem uniform (hα : 0 < α) (h1 : α < 1)
    (P : Weighted.Front) (he : P.ε ≤ 1/10) (hi : ℝ) (hg : 0 < γ) :
    ∀ᶠ L in atTop, ∀ {f : ℝ} {Z : LevelGraph.Point → ℝ}, 0 < f → f ≤ hi →
      LevelGraph.Admissible P.ε (full L) (Weighted.p P) Z →
      (∀ t ∈ full L, ∀ x, ∀ y ∈ LevelGraph.bands P.ε, Z ((t,-x),-y) = -Z ((t,x),y)) →
      Displacement P L Z →
      let δ := f / (waveCount α L : ℝ)
      let U := first P f δ Z
      PeriodicGraph P L f δ Z →
      Budget δ (time L) γ (vel α δ U) ∧
      ((∀ t ∈ full L, SmoothPeriodic (U t)) → Budget δ (time L) γ (flow α δ U)) := by
  obtain ⟨C,D,hC,hD,hV⟩ := pointwise hα h1
  obtain ⟨B,hB⟩ := LevelVelocity.front_bound P
  let K := C*hi^α + 8*D*(B:ℝ)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop hi,small K hg] with L hL hhi hk
  intro f Z hf hh ha ho hZ δ U hp
  obtain ⟨hd,hu,hpow⟩ := scale hα h1 hL hf hh hhi
  have hpos : 0 < L := by linarith
  have ht : 0 < time L := by unfold time; positivity
  have hi' : UniqueDiffOn ℝ (full L) := uniqueDiffOn_Icc ht
  have hshape : Shape δ (full L) U := FirstTransport.shape ha hi' ho hp hd hu
  have hB' (y : ℝ) : |Weighted.p P y| ≤ (B:ℝ) := by simpa using hB y
  have hbound (t) (h : t ∈ full L) (z : Point) (h' : |z.2| ≤ δ/2) :
      |(vel α δ U t z).2| ≤ δ*(K*freq L) := by
    have hw : Continuous (plane P f Z t) :=
      (LevelVelocity.slice_smooth (FirstTransport.level_regular ha hi' f) h).continuous
    have hb := FirstTransport.plane_bounds ha hi' ho f h
    have hprof (z : Point) :
        |plane P f Z t z - StripVelocityCore.background (Weighted.p P) z| ≤
          2*(B:ℝ)*(4*freq L) :=
      ComparisonLate.profile_bound (lam := fun _ => f) ha h hB'
        (by unfold freq; positivity) z (fun y hy => hZ t h _ y hy)
    refine (hV he hd hu hw (fun z => (hb z).1)
      (fun z hz => (hb z).2.2 (by linarith)) (FirstTransport.plane_period ha hp h)
      hprof z h').trans (mul_le_mul_of_nonneg_left ?_ hd.le)
    unfold K
    linarith only [mul_le_mul_of_nonneg_left hpow hC.le]
  exact ⟨of_constant hd ht.le (continuous_velocity hα h1 hshape) hbound (hk δ hd),
    fun hw => synthesis hα h1 hshape hw hd ht.le hbound (hk δ hd)⟩

/-- Direct application to the oriented seed in the first-strip construction.
Only the C⁰ wave approximation, admissibility, oddness and the period are
used before upgrading the kernel velocity to the Fourier velocity. -/
theorem oriented (hα : 0 < α) (h1 : α < 1)
    (P : Weighted.Front) (he : P.ε ≤ 1/10) (hi : ℝ) (hg : 0 < γ) :
    ∀ᶠ L in atTop, ∀ {f u R G z} (g : WaveCone.Frozen P hα h1 f u R G z),
      0 < f → f ≤ hi → ∀ {Z : LevelGraph.Point → ℝ},
      let δ := FirstMatrix.delta α L f
      let U := first P f δ Z
      FirstMatrix.Graph P (WaveAssembly.seed g 0) L f Z →
      PeriodicGraph P L f δ Z →
      Budget δ (time L) γ (vel α δ U) ∧
      ((∀ t ∈ full L, ContDiff ℝ ∞ (U t)) → Budget δ (time L) γ (flow α δ U)) := by
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop hi,
    uniform hα h1 P he hi hg] with L hL hhi h
  intro f u R G z g hf hh Z δ U hG hp
  obtain ⟨hd,hu,_⟩ := scale hα h1 hL hf hh hhi
  have hpos : 0 < L := by linarith
  have hn := (StripVelocityMatrix.normalized_seed g).1
  have hz : Displacement P L Z := by
    have hL' : 1 ≤ L := by linarith
    have hr : 0 < freq L := by unfold freq; positivity
    have he : FirstMatrix.noise L ≤ freq L := mul_le_of_le_one_left hr.le
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL'))
    intro t ht x y hy
    refine (hG.displacement hn hpos ht x y hy).1.trans ?_
    linarith only [he,hr,(FirstMatrix.wave_range hpos hf hh ht).2]
  obtain ⟨hb,hs⟩ := h hf hh hG.levels hG.odd hz hp
  have hshape : Shape δ (full L) U := FirstTransport.shape hG.levels
    (FirstMatrix.unique hpos) hG.odd hp hd hu
  exact ⟨hb,fun hw => hs fun t ht => ⟨hw t ht,hshape.periodic t ht⟩⟩

theorem PeriodicGraph.of_period {P : Weighted.Front} {Z : LevelGraph.Point → ℝ}
    {N : ℕ} (hf : 0 < f)
    (hp : ∀ t ∈ full L, ∀ y ∈ LevelGraph.bands P.ε,
      Function.Periodic (fun x => Z ((t,x),y)) (2*π*N)) :
    PeriodicGraph P L f (f/(N:ℝ)) Z := by
  intro t ht x y hy
  rw [show f*(2*π/(f/(N:ℝ))) = 2*π*N by rw [div_div_eq_mul_div]; field_simp]
  exact hp t ht y hy x

/-- The precise field consumed by FirstPlateau.FirstSolution. Agreement
only on the closed time interval is required. -/
theorem Budget.outer {b : StripSpace.Parameters} {U : Path}
    (h : Budget δ T γ (flow b.α δ U)) (hδ : b.δ = δ)
    (hw : ∀ t ∈ Icc 0 T, W t = U t) (x : b.space) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 T ∧
      (∀ t ∈ Icc 0 T, ∀ z : Point, |z.2| ≤ b.δ/2 →
        |(b.amplitude x 0 • Synthesis.velocity b.α (W t) z).2| ≤ g t) ∧
      (∫ t in (0:ℝ)..T, g t) ≤ γ*b.δ/8 := by
  simp only [StripSpace.Parameters.amplitude,hδ]
  exact ⟨_,h.integrable,fun t ht => by rw [hw t ht]; exact h.major t ht,h.bound⟩

/-- The physical-kernel version can be used before differentiating the
solution to all orders. This avoids a circular smoothness assumption. -/
theorem Budget.input {b : StripSpace.Parameters} {U : Path}
    (h : Budget δ T γ (vel b.α δ U)) (hδ : b.δ = δ)
    (hw : ∀ t ∈ Icc 0 T, W t = U t) (x : b.space) :
    FirstSmoothInput.Vertical (T := T) x γ W := by
  refine ⟨_,h.integrable,?_,by rw [hδ]; exact h.bound⟩
  intro t ht z hz
  rw [hδ] at hz
  rw [hw t ht,StripSpace.Parameters.amplitude,hδ]
  exact h.major t ht z hz

end Gsqg.FirstVerticalBudget
