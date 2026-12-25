module

public import Gsqg.ExteriorPeriodic
public import Gsqg.ExteriorRescaling

@[expose] public section

/-!
# Fourier inversion for the exterior stream on the first strip

Proposition 5.13, Step 3. A source with only L¹ control on the thin
slab produces a continuous horizontal profile away from that slab.
Exponential summability identifies its Fourier series everywhere.
This includes the horizontal mean before composition with the graph.
-/

noncomputable section
open Set Real MeasureTheory Filter
namespace Gsqg.ExteriorInversion
open ExteriorGaussian ExteriorPeriodic HeatPotential FrozenPositive

variable {α P Y δ f γ : ℝ} {N : ℕ}

/-- There is no discontinuity at a horizontal seam. Translate the
evaluation point into the closed cell and use a neighbourhood there. -/
lemma green_continuous (ha : 0 < α) (h1 : α < 1) (hP : 16 ≤ P)
    (hz : (Y:ℂ) ∈ region) {p : Point} (hp : p ∈ slab) :
    Continuous (fun X => green α P X (Y-p.2)) := by
  obtain ⟨_,_,hb⟩ := HeatPotentialBound.cell_regular ha h1
  let d := 2*π/P
  have hP' : 0 < P := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hy : 1/8 < |Y| := hz.1
  have hy' : |Y| < 15/8 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hz.2.2
  change |p.2| ≤ 1/8 at hp
  have hv : |d*(Y-p.2)| ≤ π := by
    rw [abs_mul,abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left
      (show |Y-p.2| ≤ 2 by linarith [abs_sub Y p.2]) hd.le).trans ?_
    rw [show d = 2*π/P from rfl,div_mul_eq_mul_div,div_le_iff₀ hP']
    nlinarith [pi_pos]
  have hv' : d*(Y-p.2) ≠ 0 := mul_ne_zero hd.ne'
    (sub_ne_zero.mpr (fun e => hy.not_ge (e ▸ hp)))
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨w,hw,k,hk⟩ := Gsqg.Quotient.exists_cell (d*x,0)
  let g := fun X : ℝ => (d*X,d*(Y-p.2)) - lattice (k.1,0)
  have he : g x = (w.1,d*(Y-p.2)) := by
    apply sub_eq_iff_eq_add.mpr
    apply Prod.ext
    · have hh := congrArg Prod.fst hk
      exact hh
    · simp [lattice]
  have he' : (fun X => green α P X (Y-p.2)) = fun X => d^α * potential α (g X) := by
    funext X
    have h := potential_periodic α (g X) (k.1,0)
    rw [show g X + lattice (k.1,0) = (d*X,d*(Y-p.2)) from sub_add_cancel _ _] at h
    exact congrArg (d^α * ·) h
  have hcell : g x ∈ cell := by
    rw [he]
    exact ⟨⟨hw.1.1,(abs_le.mp hv).1⟩,⟨hw.2.1,(abs_le.mp hv).2⟩⟩
  have hne : g x ≠ 0 := by rw [he]; exact fun e => hv' (congrArg Prod.snd e)
  have hg : Continuous g := by unfold g; fun_prop
  rw [he']
  exact continuousAt_const.mul ((hb (g x) hcell hne).1.continuousAt.comp hg.continuousAt)

theorem stream_continuous (ha : 0 < α) (h1 : α < 1) (hP : 16 ≤ P)
    (hz : (Y:ℂ) ∈ region) (q : Source) :
    Continuous fun X => stream α P q X Y := by
  obtain ⟨C,hc,hb⟩ := HeatPotentialBound.cell_regular ha h1
  let M := (2*π/P)^α * (C * (1 + (2*π/P*(|Y|-1/8)) ^ (-α)))
  have hi := (memLp_one_iff_integrable.mp (Lp.memLp q)).norm.integrableOn (s := slab)
  unfold stream
  apply continuous_const.mul
  refine continuous_of_dominated (bound := fun p => M * ‖q p‖) ?_ ?_ (hi.const_mul M) ?_
  · intro X
    have hm := measurable_potential ha h1
    have hq := (Lp.stronglyMeasurable q).measurable
    apply Measurable.aestronglyMeasurable
    unfold green
    fun_prop
  · intro X
    filter_upwards [ae_restrict_mem measurable_slab] with p hp
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (green_vertical_bound hP hz (fun z h₁ h₂ => (hb z h₁ h₂).2) hc ha _ hp)
      (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurable_slab] with p hp
    exact ((green_continuous ha h1 hP hz hp).comp (continuous_id.sub continuous_const)).mul
      continuous_const

theorem stream_periodic (hP : 0 < P) (α Y : ℝ) (q : Source) :
    Function.Periodic (fun X => (stream α P q X Y : ℂ)) P := by
  intro X
  simp only [stream]
  apply congrArg Complex.ofReal
  apply congrArg ((2*π/P)^(-α) * ·)
  apply setIntegral_congr_fun measurable_slab
  intro p _
  dsimp only
  rw [show X+P-p.1 = X-p.1+P by ring]
  exact congrArg (· * q p) (green_periodic hP α (Y-p.2) (X-p.1))

/-- A fixed positive mesh suffices here. Uniform weighted estimates as
the mesh tends to zero are supplied separately by ExteriorLattice. -/
lemma summable_envelope (h1 : α < 1) (hd : 0 < δ) :
    Summable fun m : ℤ => envelope α (δ*m) := by
  have h : Summable fun m : ℕ => exp (-(δ*m)/8) := by
    apply (summable_geometric_of_lt_one (exp_pos (-δ/8)).le
      (exp_lt_one_iff.mpr (by linarith))).congr
    intro m
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hs : Summable fun m : ℤ => exp (-|δ*m|/8) := by
    apply Summable.of_nat_of_neg
    · simpa [abs_mul,abs_of_pos hd,abs_of_nonneg] using h
    · simpa [abs_mul,abs_of_pos hd,abs_of_nonneg] using h
  apply (hs.mul_left (|cost α| * δ^(α-1))).of_norm_bounded_eventually
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with m hm
  have ht : δ ≤ |δ*m| := by
    rw [abs_mul,abs_of_pos hd]
    exact le_mul_of_one_le_right hd.le (by exact_mod_cast Int.one_le_abs hm)
  rw [envelope,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (exp_pos _),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd ht (by linarith)) (abs_nonneg _))
    (exp_pos _).le

theorem average_summable (ha : 0 < α) (h1 : α < 1) (hP : 16 ≤ P)
    (hz : (Y:ℂ) ∈ region) (q : Source) :
    Summable fun m : ℤ => average α P q m Y := by
  have hp : 0 < P := by linarith
  have hd : 0 < 2*π/P := by positivity
  have h := ((summable_envelope h1 hd).mul_right ‖q‖).mul_right
    (∑' n, ExteriorImages.decay n)
  apply (h.mul_left ((2*π/P)^(-α) * (2*π/P) * |normalization α|)).of_norm_bounded_eventually
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with m hm
  rw [coefficient_eq ha h1 hP hm hz q]
  exact ExteriorImages.coefficient_bound h1 hP (grid_spacing hp hm) hd q hz

section Circle
variable [Fact (0 < P)]

def profile (α P Y : ℝ) [Fact (0 < P)] (q : Source) :=
  AddCircle.liftIco P (-P/2) (fun X => (stream α P q X Y : ℂ))

lemma profile_value (α Y : ℝ) (q : Source) (x : ℝ) :
    profile α P Y q (x : AddCircle P) = (stream α P q x Y : ℂ) :=
  AddCircle.liftIco_coe_apply_of_periodic (stream_periodic Fact.out α Y q) _ _

lemma profile_average (α Y : ℝ) (q : Source) (m : ℤ) :
    AddCircle.fourierCoeff (profile α P Y q) m = average α P q m Y := by
  have hp : 0 < P := Fact.out
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ (-P/2),
    show -P/2+P = P/2 by ring,intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc,one_div,Complex.real_smul,ExteriorPeriodic.average]
  apply congrArg (fun t : ℂ => ((P⁻¹:ℝ):ℂ) * t)
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  dsimp only
  rw [profile_value,AddCircle.fourier_coe_apply,smul_eq_mul,wave]
  congr 2
  push_cast
  ring

lemma profile_continuous (ha : 0 < α) (h1 : α < 1) (hP : 16 ≤ P)
    (hz : (Y:ℂ) ∈ region) (q : Source) : Continuous (profile α P Y q) :=
  AddCircle.liftIco_continuous ((stream_periodic Fact.out α Y q) (-P/2)).symm
    (stream_continuous ha h1 hP hz q).ofReal.continuousOn

end Circle

/-- Fourier inversion at every horizontal position, including the seam. -/
theorem inversion (ha : 0 < α) (h1 : α < 1) (hP : 16 ≤ P)
    (hz : (Y:ℂ) ∈ region) (q : Source) (X : ℝ) :
    HasSum (fun m : ℤ => average α P q m Y *
      Complex.exp (((2*π/P*m*X:ℝ):ℂ)*Complex.I)) (stream α P q X Y : ℂ) := by
  let : Fact (0 < P) := ⟨by linarith⟩
  let u : C(AddCircle P, ℂ) := ⟨_,profile_continuous ha h1 hP hz q⟩
  have hs : Summable (AddCircle.fourierCoeff u) :=
    (average_summable ha h1 hP hz q).congr (fun m => (profile_average α Y q m).symm)
  have he := AddCircle.hasSum_fourier_series_apply_of_summable hs (X : AddCircle P)
  change HasSum (fun m => AddCircle.fourierCoeff (profile α P Y q) m •
    AddCircle.fourier m (X : AddCircle P)) (profile α P Y q (X : AddCircle P)) at he
  rw [profile_value] at he
  apply he.congr_fun
  intro m
  rw [profile_average,smul_eq_mul,AddCircle.fourier_coe_apply]
  congr 2
  push_cast
  ring

/-- The dimensionless graph variable is x=fX, so each phase is exp(i m x/N).
Its amplitude uses the physical frequency f m/N, also at m=0. -/
theorem grid_inversion (ha : 0 < α) (h1 : α < 1) (hf : 0 < f) (hN : 0 < N)
    (hP : 16 ≤ ExteriorImages.period f N) (hz : (Y:ℂ) ∈ region) (q : Source) (x : ℝ) :
    HasSum (fun m : ℤ => ExteriorZero.frequency α f N q (f*((m:ℝ)/N)) Y *
      Complex.exp ((((m:ℝ)/N*x:ℝ):ℂ)*Complex.I))
      (stream α (ExteriorImages.period f N) q (x/f) Y : ℂ) := by
  apply (inversion ha h1 hP hz q (x/f)).congr_fun
  intro m
  have he : 2*π / ExteriorImages.period f N = f/N := by
    rw [ExteriorImages.period,div_div_eq_mul_div,mul_div_cancel_left₀ _ (by positivity)]
  rw [all_modes ha h1 hf hN hP hz q,he,
    show f/(N:ℝ)*m*(x/f) = (m:ℝ)/N*x by field_simp]

open ExteriorRescaling

/-- Absolute convergence at each horizontal position. -/
theorem slab_integrable (ha : 0 < α) (h1 : α < 1) (hP : 16 ≤ P)
    (hz : (Y:ℂ) ∈ region) (q : Source) (X : ℝ) :
    IntegrableOn (fun p : Point => green α P (X-p.1) (Y-p.2) * q p) slab := by
  obtain ⟨C,hc,hb⟩ := HeatPotentialBound.cell_regular ha h1
  let M := (2*π/P)^α * (C * (1 + (2*π/P*(|Y|-1/8)) ^ (-α)))
  have hi := (memLp_one_iff_integrable.mp (Lp.memLp q)).norm.integrableOn (s := slab)
  apply (hi.const_mul M).mono'
  · have hm := measurable_potential ha h1
    have hq := (Lp.stronglyMeasurable q).measurable
    apply Measurable.aestronglyMeasurable
    unfold green
    fun_prop
  · filter_upwards [ae_restrict_mem measurable_slab] with p hp
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (green_vertical_bound hP hz (fun z h₁ h₂ => (hb z h₁ h₂).2) hc ha _ hp)
      (norm_nonneg _)

def original (α δ X Y : ℝ) (θ : CellSource) (p : Point) :=
  potential α ((δ*X,δ*Y)-p) * θ p

lemma source_ae (hδ : 0 < δ) (hg : γ ≤ 1/16) {θ : CellSource}
    (h : ∀ᵐ p ∂volume.restrict cell, θ p ≠ 0 → |p.2| ≤ 2*γ*δ) (α X Y : ℝ) :
    (fun p : Point => cell.indicator (original α δ X Y θ) (δ • p)) =ᵐ[volume]
    slab.indicator (fun p => δ^(-α) *
      (green α (2*π/δ) (X-p.1) (Y-p.2) * ExteriorRescaling.rescale hδ θ p)) := by
  filter_upwards [rescale_ae hδ θ,rescale_support hδ h] with p he hp
  have ht : cell.indicator (original α δ X Y θ) (δ • p) =
      potential α ((δ*X,δ*Y) - δ • p) * ExteriorRescaling.rescale hδ θ p := by
    rw [he]
    by_cases hm : δ • p ∈ cell <;> simp [hm,original]
  rw [ht]
  by_cases hs : p ∈ slab
  · rw [indicator_of_mem hs,green,show 2*π/(2*π/δ) = δ by
        rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ (by positivity)],
      ← mul_assoc,← mul_assoc,← Real.rpow_add hδ,neg_add_cancel,Real.rpow_zero,one_mul]
    congr 2
    ext <;> simp [mul_sub]
  · have he' : ExteriorRescaling.rescale hδ θ p = 0 := by
      by_contra hn
      apply hs
      change |p.2| ≤ 1/8
      linarith [(hp hn).2]
    rw [indicator_of_notMem hs,he',mul_zero]

/-- Returning to the 2π-cell cancels the two powers of δ from the
kernel and the field. Only the Jacobian δ⁻² remains. -/
theorem original_integral (ha : 0 < α) (h1 : α < 1) (hδ : 0 < δ)
    (hP : 16 ≤ 2*π/δ) (hg : γ ≤ 1/16) {θ : CellSource}
    (h : ∀ᵐ p ∂volume.restrict cell, θ p ≠ 0 → |p.2| ≤ 2*γ*δ)
    (hz : (Y:ℂ) ∈ region) (X : ℝ) :
    IntegrableOn (original α δ X Y θ) cell ∧
    stream α (2*π/δ) (ExteriorRescaling.rescale hδ θ) X Y =
      (δ^2)⁻¹ * ∫ p in cell, original α δ X Y θ p := by
  have hPlane : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have he := source_ae hδ hg h α X Y
  have hm : MeasurableSet cell := measurableSet_Icc
  constructor
  · apply (integrable_indicator_iff hm).mp
    apply (integrable_comp_smul_iff volume _ hδ.ne').mp
    exact ((integrable_indicator_iff measurable_slab).mpr
      ((slab_integrable ha h1 hP hz (ExteriorRescaling.rescale hδ θ) X).const_mul _)).congr he.symm
  · have he' := integral_congr_ae he
    rw [Measure.integral_comp_smul_of_nonneg volume _ δ (hR := hδ.le),
      show Module.finrank ℝ Point = 2 by simp [Point,Module.finrank_prod],
      integral_indicator hm,smul_eq_mul,integral_indicator measurable_slab,
      integral_const_mul] at he'
    rw [stream,show 2*π/(2*π/δ) = δ by
        rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ (by positivity)]]
    exact he'.symm

/-- Pointwise expansion for the prescribed source on the original torus. -/
theorem original_inversion (ha : 0 < α) (h1 : α < 1) (hf : 0 < f) (hN : 0 < N)
    (hP : 16 ≤ ExteriorImages.period f N) (hg : γ ≤ 1/16) {θ : CellSource}
    (h : ∀ᵐ p ∂volume.restrict cell, θ p ≠ 0 → |p.2| ≤ 2*γ*(f/N))
    (hz : (Y:ℂ) ∈ region) (x : ℝ) :
    HasSum (fun m : ℤ => ExteriorZero.frequency α f N
      (ExteriorRescaling.rescale (by positivity : 0 < f/N) θ) (f*((m:ℝ)/N)) Y *
      Complex.exp ((((m:ℝ)/N*x:ℝ):ℂ)*Complex.I))
      (((((f/N)^2)⁻¹ * ∫ p in cell, original α (f/N) (x/f) Y θ p : ℝ)):ℂ) := by
  have hd : 0 < f/N := by positivity
  rw [← (original_integral ha h1 hd hP hg h hz (x/f)).2]
  exact grid_inversion ha h1 hf hN hP hz (ExteriorRescaling.rescale hd θ) x

open Mixed

/-- Compatible with CompositionCauchy.Field.value. Only the values on the
grid are needed, regardless of the off-grid representative. -/
theorem value_of_grid (ha : 0 < α) (h1 : α < 1) (hf : 0 < f) (hN : 0 < N)
    (hP : 16 ≤ ExteriorImages.period f N) (hz : (Y:ℂ) ∈ region) (q : Source) (x : ℝ)
    (g : ℝ → ℂ) (hg : ∀ n, g (firstGrid N hN n) =
      average α (ExteriorImages.period f N) q n Y) :
    (∫ k, Complex.exp (↑(k*x) * Complex.I) * g k ∂first N hN) =
      (stream α (ExteriorImages.period f N) q (x/f) Y : ℂ) := by
  have hs : HasSum (fun n => Complex.exp (↑(firstGrid N hN n*x) * Complex.I) *
      g (firstGrid N hN n)) (stream α (ExteriorImages.period f N) q (x/f) Y : ℂ) := by
    apply (grid_inversion ha h1 hf hN hP hz q x).congr_fun
    intro n
    rw [hg,firstGrid_apply,all_modes ha h1 hf hN hP hz q,mul_comm]
  have hI : Integrable (fun k : ℝ => Complex.exp (↑(k*x) * Complex.I) * g k)
      (atoms (firstGrid N hN)) := (integrable_atoms_iff _).mpr hs.summable.norm
  exact (integral_atoms hI).trans hs.tsum_eq

section Derivative

open scoped Topology

def term (α f : ℝ) (N : ℕ) (q : Source) (x : ℝ) (m : ℤ) (z : ℂ) :=
  ExteriorZero.frequency α f N q (f*((m:ℝ)/N)) z *
    Complex.exp ((((m:ℝ)/N*x:ℝ):ℂ)*Complex.I)

def extension (α f : ℝ) (N : ℕ) (q : Source) (x : ℝ) (z : ℂ) :=
  ∑' m, term α f N q x m z

lemma mesh (hf : 0 < f) (hN : 0 < N) (hP : 16 ≤ ExteriorImages.period f N) :
    f/N ≤ 1 := by
  have hd : 0 < f/N := by positivity
  rw [ExteriorImages.period,le_div_iff₀ hd] at hP
  linarith [Real.pi_lt_four]

theorem mode_analytic (ha : 0 < α) (h1 : α < 1) (hf : 0 < f) (hN : 0 < N)
    (hP : 16 ≤ ExteriorImages.period f N) (q : Source) (m : ℤ) :
    DifferentiableOn ℂ (ExteriorZero.frequency α f N q (f*((m:ℝ)/N))) region := by
  rw [ExteriorZero.frequency]
  split
  · exact fun _ hz => (ExteriorZero.coefficient_deriv ha h1 (by positivity)
      (mesh hf hN hP) _ q hz).differentiableAt.differentiableWithinAt
  · rename_i hk
    have hm : m ≠ 0 := by rintro rfl; simp at hk
    exact ExteriorImages.holomorphic h1 hP (ExteriorImages.spacing hf hN hm) _ q

lemma half_envelope (h1 : α < 1) {ξ : ℝ} (hk : ξ ≠ 0) :
    envelope α ξ * exp (|ξ| / 16) ≤ envelope α (ξ/2) := by
  have hu : 0 < (1-α)/2 := by linarith
  have hc : 0 < cost α := by unfold cost; exact mul_pos (by positivity) (Real.Gamma_pos_of_pos hu)
  have he : |ξ/2| = |ξ|/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [envelope,envelope,he,mul_assoc,← Real.exp_add,show -|ξ|/8+|ξ|/16 = -(|ξ|/2)/8 by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (half_pos (abs_pos.mpr hk)) (half_le_self (abs_nonneg _))
      (by linarith)) hc.le) (exp_pos _).le

/-- The majorant for the holomorphic continuation includes a separate
finite bound at zero. This one bound is allowed to depend on the mesh. -/
theorem weighted_majorant (h1 : α < 1) (hf : 0 < f) (hN : 0 < N)
    (hP : 16 ≤ ExteriorImages.period f N) (q : Source) :
    ∃ b : ℤ → ℝ, Summable b ∧ ∀ m : ℤ, ∀ z ∈ region,
      ‖ExteriorZero.frequency α f N q (f*((m:ℝ)/N)) z‖ *
        exp (|f*((m:ℝ)/N)|/16) ≤ b m := by
  let P := ExteriorImages.period f N
  let d := f/N
  have hp : 0 < P := by unfold P; linarith
  have hd : 0 < d := by unfold d; positivity
  let B := d^(-α) / P * (‖q‖ * |ExteriorZero.size α d|)
  let H := fun m : ℤ => d^(-α) * (2*π/P) * |normalization α| *
    ((envelope α (d/2*m) * ‖q‖) * ∑' n, ExteriorImages.decay n)
  have hi : Summable H := (((summable_envelope h1 (half_pos hd)).mul_right ‖q‖).mul_right
    (∑' n, ExteriorImages.decay n)).mul_left _
  refine ⟨fun m => if m = 0 then B else H m,?_,?_⟩
  · apply hi.norm.of_norm_bounded_eventually
    filter_upwards [eventually_cofinite_ne (0:ℤ)] with m hm
    rw [ite_eq_right hm]
  · intro m z hz
    by_cases hm : m = 0
    · subst m
      simp only [Int.cast_zero,zero_div,mul_zero,ExteriorZero.frequency,ite_true,
        abs_zero,Real.exp_zero,mul_one]
      change ‖ExteriorZero.coefficient α d P q z‖ ≤ B
      rw [ExteriorZero.coefficient,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (ExteriorZero.convolve_bound
        (fun _ hv => ExteriorZero.kernel_bound h1 hd (mesh hf hN hP) hv) q hz) (by positivity)
    · have hk : f*((m:ℝ)/N) ≠ 0 := mul_ne_zero hf.ne'
        (div_ne_zero (Int.cast_ne_zero.mpr hm) (by positivity))
      dsimp only
      rw [ExteriorZero.frequency,ite_eq_right hk,ite_eq_right hm]
      have he := ExteriorImages.coefficient_bound h1 hP (ExteriorImages.spacing hf hN hm) hd q hz
      unfold H
      rw [show d/2*(m:ℝ) = f*((m:ℝ)/N)/2 by unfold d; ring]
      apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
      rw [mul_assoc,mul_right_comm (envelope _ _ * _) _ (exp _),
        mul_right_comm (envelope _ _) _ (exp _)]
      have ht : 0 ≤ ∑' n, ExteriorImages.decay n := tsum_nonneg fun n => (ExteriorImages.decay_pos n).le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (half_envelope h1 hk) (norm_nonneg _)) ht) (by positivity)

theorem majorant (h1 : α < 1) (hf : 0 < f) (hN : 0 < N)
    (hP : 16 ≤ ExteriorImages.period f N) (q : Source) :
    ∃ b : ℤ → ℝ, Summable b ∧ ∀ x m z, z ∈ region → ‖term α f N q x m z‖ ≤ b m := by
  obtain ⟨b,hi,hb⟩ := weighted_majorant h1 hf hN hP q
  refine ⟨b,hi,fun x m z hz => ?_⟩
  rw [term,norm_mul,show ‖Complex.exp ((((m:ℝ)/N*x:ℝ):ℂ)*Complex.I)‖ = 1 by
    simp [Complex.norm_exp],mul_one]
  exact (le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp_iff.mpr (by positivity))).trans (hb m z hz)

theorem holomorphic (ha : 0 < α) (h1 : α < 1) (hf : 0 < f) (hN : 0 < N)
    (hP : 16 ≤ ExteriorImages.period f N) (q : Source) (x : ℝ) :
    DifferentiableOn ℂ (extension α f N q x) region := by
  obtain ⟨_,hi,hb⟩ := majorant h1 hf hN hP q
  exact Complex.differentiableOn_tsum_of_summable_norm hi
    (fun m => (mode_analytic ha h1 hf hN hP q m).mul_const _) open_region (hb x)

theorem vertical_series (ha : 0 < α) (h1 : α < 1) (hf : 0 < f) (hN : 0 < N)
    (hP : 16 ≤ ExteriorImages.period f N) {z : ℂ} (hz : z ∈ region)
    (q : Source) (x : ℝ) :
    HasSum (fun m : ℤ => deriv (ExteriorZero.frequency α f N q (f*((m:ℝ)/N))) z *
      Complex.exp ((((m:ℝ)/N*x:ℝ):ℂ)*Complex.I)) (deriv (extension α f N q x) z) := by
  obtain ⟨_,hi,hb⟩ := majorant h1 hf hN hP q
  have hd (m : ℤ) : DifferentiableOn ℂ (term α f N q x m) region :=
    (mode_analytic ha h1 hf hN hP q m).mul_const _
  apply (Complex.hasSum_deriv_of_summable_norm hi hd open_region (hb x) hz).congr_fun
  intro m
  have hm := (mode_analytic ha h1 hf hN hP q m).differentiableAt (open_region.mem_nhds hz)
  exact (hm.hasDerivAt.mul_const (Complex.exp ((((m:ℝ)/N*x:ℝ):ℂ)*Complex.I))).deriv.symm

/-- Differentiation of the actual stream at fixed x retains the
horizontal zero atom, in contrast with a horizontal derivative. -/
theorem stream_vertical (ha : 0 < α) (h1 : α < 1) (hf : 0 < f) (hN : 0 < N)
    (hP : 16 ≤ ExteriorImages.period f N) (hz : (Y:ℂ) ∈ region)
    (q : Source) (x : ℝ) :
    HasDerivAt (fun y => stream α (ExteriorImages.period f N) q (x/f) y)
      (∑' m : ℤ, deriv (ExteriorZero.frequency α f N q (f*((m:ℝ)/N))) Y *
        Complex.exp ((((m:ℝ)/N*x:ℝ):ℂ)*Complex.I)).re Y := by
  rw [(vertical_series ha h1 hf hN hP hz q x).tsum_eq]
  apply ((holomorphic ha h1 hf hN hP q x).differentiableAt
    (open_region.mem_nhds hz)).hasDerivAt.real_of_complex.congr_of_eventuallyEq
  filter_upwards [Complex.continuous_ofReal.continuousAt (open_region.mem_nhds hz)] with y hy
  have he : extension α f N q x y = (stream α (ExteriorImages.period f N) q (x/f) y : ℂ) :=
    (grid_inversion ha h1 hf hN hP hy q x).tsum_eq
  exact (congrArg Complex.re he).symm

/-- Complex horizontal coordinate X in physical units. -/
def band : Set ℂ := {X | |X.im| < 1/16}

lemma band_open : IsOpen band := isOpen_lt Complex.continuous_im.abs continuous_const

lemma band_real (X : ℝ) : (X:ℂ) ∈ band := by simp [band]

lemma band_exp {X : ℂ} (hX : X ∈ band) (ξ : ℝ) :
    ‖Complex.exp ((ξ:ℂ)*X*Complex.I)‖ ≤ exp (|ξ|/16) := by
  rw [Complex.norm_exp,Real.exp_le_exp]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,add_zero,mul_one,zero_sub]
  calc
    -(ξ*X.im) ≤ |ξ*X.im| := neg_le_abs _
    _ = |ξ| * |X.im| := abs_mul _ _
    _ ≤ |ξ| * (1/16) := mul_le_mul_of_nonneg_left (le_of_lt hX) (abs_nonneg _)
    _ = _ := by ring

def harmonic (α f : ℝ) (N : ℕ) (q : Source) (z : ℂ) (m : ℤ) (X : ℂ) :=
  ExteriorZero.frequency α f N q (f*((m:ℝ)/N)) z *
    Complex.exp (((f*((m:ℝ)/N):ℝ):ℂ)*X*Complex.I)

def synthesis (α f : ℝ) (N : ℕ) (q : Source) (z X : ℂ) :=
  ∑' m, harmonic α f N q z m X

theorem harmonic_deriv (α f : ℝ) (N : ℕ) (q : Source) (z : ℂ) (m : ℤ) (X : ℂ) :
    HasDerivAt (harmonic α f N q z m)
      (harmonic α f N q z m X * (((f*((m:ℝ)/N):ℝ):ℂ)*Complex.I)) X := by
  let ξ := f*((m:ℝ)/N)
  refine (((((hasDerivAt_id' X).const_mul (ξ:ℂ)).mul_const Complex.I).cexp.const_mul
    (ExteriorZero.frequency α f N q ξ z))).congr_deriv ?_
  unfold harmonic ξ
  ring

theorem synthesis_complex (h1 : α < 1) (hf : 0 < f) (hN : 0 < N)
    (hP : 16 ≤ ExteriorImages.period f N) {z X : ℂ} (hz : z ∈ region)
    (hX : X ∈ band) (q : Source) :
    DifferentiableOn ℂ (synthesis α f N q z) band ∧
    HasSum (fun m : ℤ => harmonic α f N q z m X * (((f*((m:ℝ)/N):ℝ):ℂ)*Complex.I))
      (deriv (synthesis α f N q z) X) := by
  obtain ⟨b,hi,hb⟩ := weighted_majorant h1 hf hN hP q
  have hb' (m : ℤ) (u : ℂ) (hu : u ∈ band) : ‖harmonic α f N q z m u‖ ≤ b m := by
    rw [harmonic,norm_mul]
    exact (mul_le_mul_of_nonneg_left (band_exp hu _) (norm_nonneg _)).trans (hb m z hz)
  have hd (m : ℤ) : DifferentiableOn ℂ (harmonic α f N q z m) band :=
    fun u _ => (harmonic_deriv α f N q z m u).differentiableAt.differentiableWithinAt
  exact ⟨Complex.differentiableOn_tsum_of_summable_norm hi hd band_open hb',
    (Complex.hasSum_deriv_of_summable_norm hi hd band_open hb' hX).congr_fun
      (fun m => (harmonic_deriv α f N q z m X).deriv.symm)⟩

theorem synthesis_real (ha : 0 < α) (h1 : α < 1) (hf : 0 < f) (hN : 0 < N)
    (hP : 16 ≤ ExteriorImages.period f N) (hz : (Y:ℂ) ∈ region) (q : Source) (X : ℝ) :
    synthesis α f N q Y X = (stream α (ExteriorImages.period f N) q X Y : ℂ) := by
  have he := (grid_inversion ha h1 hf hN hP hz q (f*X)).tsum_eq
  rw [mul_div_cancel_left₀ _ hf.ne'] at he
  rw [← he,synthesis]
  apply tsum_congr
  intro m
  rw [harmonic,← Complex.ofReal_mul,show f*((m:ℝ)/N)*X = (m:ℝ)/N*(f*X) by ring]

/-- The factor iξ annihilates exactly the horizontal zero coefficient. -/
theorem stream_horizontal (ha : 0 < α) (h1 : α < 1) (hf : 0 < f) (hN : 0 < N)
    (hP : 16 ≤ ExteriorImages.period f N) (hz : (Y:ℂ) ∈ region) (q : Source) (X : ℝ) :
    HasDerivAt (fun u => stream α (ExteriorImages.period f N) q u Y)
      (∑' m : ℤ, harmonic α f N q Y m X * (((f*((m:ℝ)/N):ℝ):ℂ)*Complex.I)).re X := by
  obtain ⟨ha',hd⟩ := synthesis_complex h1 hf hN hP hz (band_real X) q
  rw [hd.tsum_eq]
  have hX := ha'.differentiableAt (band_open.mem_nhds (band_real X))
  apply hX.hasDerivAt.real_of_complex.congr_of_eventuallyEq
  exact Eventually.of_forall fun u => (congrArg Complex.re
    (synthesis_real ha h1 hf hN hP hz q u)).symm

end Derivative
end Gsqg.ExteriorInversion
