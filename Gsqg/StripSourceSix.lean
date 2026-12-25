module

public import Gsqg.ExteriorSmooth
public import Gsqg.CompositionFirst

@[expose] public section

/-!
# The actual exterior input of the sixth source difference

Lemma 5.8(ii), T₆. The compactly supported Fourier polynomial and the
rough Gaussian potential are evaluated at the same physical time and
frequency. We transfer their combined bound to the mixed measure before
Taylor expansion. All integer coefficients of this Lebesgue input vanish.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Gsqg.CompositionCauchy
namespace Gsqg.StripSourceSix

open ExteriorGaussian (Source normalization region)
open ExteriorJets (discs)
open ExteriorSmooth (Jets sharpHat)
open Mixed (mixed)
open ModeLeibniz (profile)

/-- One whole family of late times. The upper bound A may be a power
of Q. The functions a and b stand for λ and ν⁻¹, respectively. -/
structure Input (I : Type*) where
  α : ℝ
  f : ℝ
  A : ℝ
  Ξ : ℝ
  M : ℝ
  C : ℝ
  B : ℝ
  d : ℝ
  R : ℝ
  N : ℕ
  χ : ℝ → ℝ
  a : I → ℝ
  b : I → ℝ
  smooth : I → Jets
  rough : I → Source
  positive : 0 < α
  subcritical : α < 1
  lower : 0 < f
  dilation : ∀ t, a t ∈ Icc f A
  reciprocal : ∀ t, b t ∈ Icc 0 A
  scale : ExteriorSmooth.Scales C d Ξ N
  cutoff : ExteriorSmooth.Cut Ξ χ
  jets : ∀ t, ExteriorSmooth.Data C B d R N (smooth t)
  mass_nonneg : 0 ≤ M
  mass : ∀ t, ‖rough t‖ ≤ M

namespace Input

variable {I : Type*} (D : Input I)

def polynomial (t : I) (z : discs) (ξ : ℝ) : ℂ :=
  deriv (sharpHat D.N D.χ (D.smooth t) ξ) z

def gaussian := ExteriorJets.mode 1 D.α D.rough

def U := ExteriorSmooth.coefficient D.R D.C D.B D.d D.N

def V := ExteriorGaussian.jetCost 1 D.α (normalization D.α) D.M

theorem disc_mem : discs ⊆ region :=
  fun _ hz => ExteriorGaussian.closedBall_region (Or.inl hz)
    (Metric.mem_closedBall_self (by norm_num))

theorem dil_pos (t : I) : 0 < D.a t := D.lower.trans_le (D.dilation t).1

theorem continuous_polynomial (t : I) (z : discs) : Continuous (D.polynomial t z) := by
  unfold polynomial
  simp_rw [ExteriorSmooth.sharpHat_deriv, ExteriorSmooth.series]
  exact continuous_finsetSum _ fun j hj => continuous_const.mul
    (ExteriorSmooth.cutHat_continuous D.cutoff ((D.jets t).slice _ (Finset.mem_range.mp hj)))

/-- Both terms of the vertical derivative, with the cutoff, strip
separation and the power |ξ|^(α-1) proved before dilation. -/
theorem fourier : TimeWeight.FourierBounds D.a D.b D.polynomial D.gaussian
    D.α (D.f/16) D.f D.Ξ D.A D.A D.U D.V := by
  have h := ExteriorJets.mode_bounds D.positive D.subcritical D.lower
    D.dilation D.reciprocal D.mass_nonneg D.mass 1
  refine ⟨D.positive,D.subcritical,D.lower,h.lower,h.upper,le_rfl,D.scale.pos.le,
    D.scale.le,h.inv_nonneg,h.inv_bound,?_,?_,h.second,h.nonneg,
    fun t z => (D.continuous_polynomial t z).continuousOn,h.regular₁⟩
  · intro t z ξ hξ
    exact (ExteriorSmooth.outside D.cutoff hξ D.N (D.smooth t) z).2
  · intro t z ξ
    have hz : ‖(z:ℂ)‖ ≤ 2 := (disc_mem z.property).2.2.le.trans (by norm_num)
    exact ((D.jets t).coefficient_bounds D.scale D.cutoff ξ hz).2

/-- Scaled coefficient with respect to dk, before insertion into the
mixed measure. -/
def raw (t : I) (k : ℝ) (z : ℂ) :=
  (D.b t * D.a t) •
    (deriv (sharpHat D.N D.χ (D.smooth t) (D.a t*k)) z +
      normalization D.α • iteratedDeriv 1
        (ExteriorGaussian.density D.α (D.a t*k) (D.rough t)) z)

theorem raw_norm (t : I) (k : ℝ) (z : discs) :
    ‖D.raw t k z‖ = TimeWeight.coeff D.a D.b D.polynomial D.gaussian t z k := by
  unfold raw TimeWeight.coeff
  rw [norm_smul,Real.norm_of_nonneg (mul_nonneg (D.reciprocal t).1 (D.dil_pos t).le)]
  rfl

theorem raw_holo (t : I) {k : ℝ} (hk : k ≠ 0) :
    DifferentiableOn ℂ (D.raw t k) region := by
  have h := (ExteriorGaussian.holomorphic D.subcritical
    (mul_ne_zero (D.dil_pos t).ne' hk) (D.rough t)).deriv ExteriorGaussian.open_region
  unfold raw
  simp only [iteratedDeriv_one,ExteriorSmooth.sharpHat_deriv,Complex.real_smul]
  apply DifferentiableOn.const_mul
  apply DifferentiableOn.add _ (h.const_mul _)
  unfold ExteriorSmooth.series
  fun_prop

theorem raw_measurable (t : I) (z : discs) : Measurable (fun k => D.raw t k z) := by
  have hi : MapsTo (fun k => D.a t * k) {k | k ≠ 0} {ξ | ξ ≠ 0} :=
    fun k hk => mul_ne_zero (D.dil_pos t).ne' hk
  have hc := (continuousOn_const (c := D.b t * D.a t)).smul
    (((D.fourier.regular₀ t z).add (D.fourier.regular₁ t z)).comp
      ((continuousOn_const (c := D.a t)).mul continuousOn_id) hi)
  exact (hc.stronglyMeasurable_of_countable_compl (by simp)).measurable

/-- The point values at integers record atomic masses only. -/
def data (t : I) (k : ℝ) : ℂ → ℂ := by
  classical
  exact if k ∈ range Mixed.integers then 0 else D.raw t k

theorem data_int (t : I) (n : ℤ) : D.data t n = 0 := by
  rw [data,ite_eq_left (show (n:ℝ) ∈ range Mixed.integers from ⟨n,rfl⟩)]

theorem holo (t : I) (k : ℝ) : DifferentiableOn ℂ (D.data t k) region := by
  rw [data]
  split
  · exact differentiableOn_const _
  · rename_i hk
    exact D.raw_holo t (by rintro rfl; exact hk ⟨0,by simp⟩)

theorem measurable (t : I) (z : discs) : Measurable (fun k => D.data t k z) := by
  apply (D.raw_measurable t z).measurable_of_countable_ne
  apply (countable_range Mixed.integers).mono
  intro k hk
  by_contra h
  exact hk (by rw [data,ite_eq_right h])

def field (t : I) : CompositionCauchy.Field :=
  CompositionCauchy.Field.ofFunction (D.data t) (fun z hz => D.measurable t ⟨z,hz⟩)
    (fun k => (D.holo t k).continuousOn.mono disc_mem)
    (fun k => (D.holo t k).mono (interior_subset.trans disc_mem))

theorem hat (t : I) (k : ℝ) {z : ℂ} (hz : z ∈ discs) :
    (D.field t).hat k z = D.data t k z :=
  CompositionCauchy.Field.ofFunction_hat _ _ _ _ k hz

theorem field_int (t : I) (n : ℤ) : (D.field t).ψ n = 0 := by
  simp only [CompositionCauchy.Field.ψ_eq,D.hat t _ (Subtype.property _),D.data_int,
    Pi.zero_apply,norm_zero,ciSup_const]

/-- Cost of the common majorant. Only powers of the late scale A
and constants depending on α and f are lost. -/
def cost :=
  4 * Real.exp (1/16) * D.A * (4 * D.Ξ / D.f * (D.A * D.U)) +
    (4096 * (D.A * D.A) * D.V * D.f ^ (D.α - 1)) *
      (2 * ((1 / (D.f / 32)) ^ D.α * Real.Gamma D.α))

def peak := TimeWeight.density (fun t => TimeWeight.weight (D.f/16) (D.a t))
  D.a D.b D.polynomial D.gaussian

/-- Both factors of the varying time weight are evaluated at the
coefficient's time. This supremum precedes integration. -/
theorem peak_mass [Nonempty I] :
    Integrable D.peak ∧ (∫ k, D.peak k) ≤ D.cost :=
  D.fourier.integral_weight

def control := Mixed.ofDensity D.peak

theorem control_int (n : ℤ) : D.control n = 0 := Mixed.ofDensity_int _ _

theorem control_mass [Nonempty I] :
    Integrable D.control mixed ∧ (∫ k, D.control k ∂mixed) ≤ D.cost :=
  ⟨Mixed.integrable_ofDensity_iff.mpr D.peak_mass.1,
    (Mixed.integral_ofDensity D.peak_mass.1).trans_le D.peak_mass.2⟩

theorem control_bounds (t : I) (k : ℝ) :
    TimeWeight.weight (D.f/16) (D.a t) k * (D.field t).ψ k ≤ D.control k := by
  by_cases h : k ∈ range Mixed.integers
  · obtain ⟨n,rfl⟩ := h
    rw [Mixed.integers_apply,D.control_int,D.field_int,mul_zero]
  have hk : k ≠ 0 := by rintro rfl; exact h ⟨0,by simp⟩
  have hb : BddAbove (range fun p : I × discs =>
      TimeWeight.weight (D.f/16) (D.a p.1) k *
      TimeWeight.coeff D.a D.b D.polynomial D.gaussian p.1 p.2 k) := by
    refine ⟨ClockCoefficients.Input.model D.α D.f D.Ξ D.A D.A D.U D.V k,?_⟩
    rintro _ ⟨p,rfl⟩
    exact D.fourier.bounds.pointwise p.1 p.2 hk
  rw [control,Mixed.ofDensity,Mixed.assemble,dite_eq_right h,CompositionCauchy.Field.ψ_eq,
    Real.mul_iSup_of_nonneg (by unfold TimeWeight.weight; positivity)]
  apply ciSup_le
  intro z
  rw [D.hat _ _ z.property,data,ite_eq_right h,D.raw_norm]
  exact le_ciSup hb (t,z)

theorem control_nonneg (t : I) (k : ℝ) : 0 ≤ D.control k :=
  (mul_nonneg (by unfold TimeWeight.weight; positivity) ((D.field t).ψ_nonneg k)).trans
    (D.control_bounds t k)

def envelope (k : ℝ) := (1+D.f⁻¹) * D.control k

theorem envelope_mass [Nonempty I] : Integrable D.envelope mixed ∧
    (∫ k, D.envelope k ∂mixed) ≤ (1+D.f⁻¹)*D.cost := by
  refine ⟨D.control_mass.1.const_mul _,?_⟩
  unfold envelope
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left D.control_mass.2
    (add_nonneg zero_le_one (inv_nonneg.mpr D.lower.le))

theorem horizontal (t : I) {r : ℝ} (hr : r ≤ D.f/16) (k : ℝ) :
    TimeWeight.horizontal r k * (D.field t).ψ k ≤ D.envelope k := by
  have h : TimeWeight.horizontal r k ≤ TimeWeight.horizontal (D.f/16) k :=
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (abs_nonneg k))) (by positivity)
  refine (mul_le_mul_of_nonneg_right (h.trans
    (TimeWeight.horizontal_le_weight D.lower (D.dilation t).1)) ((D.field t).ψ_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (D.control_bounds t k)
    (add_nonneg zero_le_one (inv_nonneg.mpr D.lower.le))

/-- The common horizontal majorant now controls the actual C¹
Taylor coefficients, uniformly in t, before the convolution with Z. -/
theorem coeff_majorant {δ r : ℝ} (he : δ ≤ 1/10) (t : I) (hr : r ≤ D.f/16)
    (q : ℕ) (k : ℝ) :
    TimeWeight.horizontal r k * ‖CompositionFirst.coeff (D.field t) he q k‖ ≤
      (8 * (40/3:ℝ)^q) * D.envelope k := by
  refine (mul_le_mul_of_nonneg_left (CompositionFirst.norm_coeff (D.field t) he q k)
    (by unfold TimeWeight.horizontal; positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (D.horizontal t hr k) (by positivity)

open AnalyticGraph VerticalJet
open CompositionFirst (size Small Represents)

/-- Translation between the real weight in (st:src) and the
nonnegative extended-real Wiener norm in (nl:N4). -/
theorem joint_eq (r k : ℝ) :
    Wiener.joint 1 r 1 k = ENNReal.ofReal (TimeWeight.horizontal r k) := by
  rw [Wiener.joint,Wiener.analytic,Wiener.horizontal,TimeWeight.horizontal,one_mul,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_one,pow_one]

theorem envelope_nonneg (t : I) (k : ℝ) : 0 ≤ D.envelope k :=
  mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr D.lower.le)) (D.control_nonneg t k)

theorem field_bound (t : I) {r : ℝ} (hr : r ≤ D.f/16) :
    AnalyticGraph.mass mixed 1 r 1 (D.field t).ψ ≤
      ENNReal.ofReal ((1+D.f⁻¹)*D.cost) := by
  have : Nonempty I := ⟨t⟩
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal D.envelope_mass.2)
  rw [ofReal_integral_eq_lintegral_ofReal D.envelope_mass.1 (ae_of_all _ (D.envelope_nonneg t))]
  apply lintegral_mono
  intro k
  dsimp only
  rw [joint_eq,← ofReal_norm,Real.norm_of_nonneg ((D.field t).ψ_nonneg _),
    mul_comm, ← ENNReal.ofReal_mul (by unfold TimeWeight.horizontal; positivity)]
  exact ENNReal.ofReal_le_ofReal (D.horizontal t hr k)

theorem size_bound (t : I) {r : ℝ} (hr : r ≤ D.f/16) :
    size mixed r 1 (D.field t).ψ ≤ (1+D.f⁻¹)*D.cost := by
  have : Nonempty I := ⟨t⟩
  have hn := (integral_nonneg (D.envelope_nonneg t) (μ := mixed)).trans D.envelope_mass.2
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (D.field_bound t hr)).trans_eq
    (ENNReal.toReal_ofReal hn)

theorem integrable_field (t : I) : Integrable (D.field t).ψ mixed := by
  have h : IsGraph mixed 1 0 1 (D.field t).ψ :=
    ⟨(D.field t).ψ_measurable.aestronglyMeasurable,
      (D.field_bound t (by have := D.lower; positivity)).trans_lt ENNReal.ofReal_lt_top⟩
  exact h.integrable le_rfl

/-- The coefficient is integrated against dk in the physical field.
No value of the Gaussian transform at ξ = 0 is required. -/
theorem value_eq (t : I) (x : ℝ) {z : ℂ} (hz : z ∈ discs) :
    (D.field t).value mixed x z =
      ∫ k, Complex.exp (↑(k*x) * Complex.I) * D.raw t k z := by
  have hi := (D.field t).value_integrable (D.integrable_field t) x hz
  rw [CompositionCauchy.Field.value,Mixed.integral_mixed hi]
  simp only [D.hat t _ hz,D.data_int, Pi.zero_apply,mul_zero,tsum_zero,add_zero]
  apply integral_congr_ae
  filter_upwards [(countable_range Mixed.integers).ae_notMem volume] with k hk
  rw [data,ite_eq_right hk]

/-- An instance of the first-derivative composition theorem for the actual
rescaled input and any admissible graph, including the convex interpolants
between the two graphs in T₆. -/
theorem composition (t : I) {δ r : ℝ} (he : δ ≤ 1/10) (hr₀ : 0 ≤ r) (hr : r ≤ D.f/16)
    {Z : ℝ → Jet (profile δ) 1} (hZ : IsGraph mixed 1 r 1 Z) (hs : Small mixed r 1 Z) :
    ∃ F : ℝ → Jet (profile δ) 1, IsGraph mixed 1 r 1 F ∧ Represents (D.field t) mixed Z F ∧
      size mixed r 1 F ≤ 8*CompositionFirst.bound*((1+D.f⁻¹)*D.cost) * (1+size mixed r 1 Z)^2 := by
  obtain ⟨F,hF,hval,hb⟩ := CompositionFirst.composition (D.field t) he
    (Or.inl rfl) hr₀ zero_le_one
    ((D.field_bound t hr).trans_lt ENNReal.ofReal_lt_top) hZ hs
  refine ⟨F,hF,hval,hb.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (D.size_bound t hr)
      (by unfold CompositionFirst.bound; positivity)) (sq_nonneg _)

section Physical
open ExteriorGaussian ExteriorJets Metric

set_option maxHeartbeats 500000 in
/-- Differentiate the *complex* Fourier inversion of the rough potential
along real heights. The derivative is therefore real, with the same
normalization as the vertical-density term used in T₆. -/
theorem rough_vertical {α : ℝ} (hα : 0 < α) (ha : α < 1)
    (θ : Source) (hs : ∀ᵐ p ∂volume, θ p ≠ 0 → p ∈ slab)
    (X : ℝ) {Y : ℝ} (hy : (Y:ℂ) ∈ region) :
    HasDerivAt (fun y : ℝ => (potential α θ (X,y) : ℂ))
      (∫ ξ, ExteriorJets.raw α θ 0 1 X Y ξ) Y := by
  obtain ⟨R,hR,hr⟩ := nhds_basis_closedBall.mem_iff.mp (open_region.mem_nhds hy)
  have hp := half_pos hR
  let W := Complex.ofReal ⁻¹' ball (Y:ℂ) (R/2)
  have hw : W ∈ 𝓝 Y := Complex.continuous_ofReal.continuousAt (ball_mem_nhds _ hp)
  have hball (y : ℝ) (hy' : y ∈ W) : closedBall (y:ℂ) (R/2) ⊆ region := by
    intro z hz
    apply hr
    have he : dist (y:ℂ) (Y:ℂ) < R/2 := hy'
    rw [mem_closedBall]
    linarith [dist_triangle z y Y,mem_closedBall.mp hz]
  have hmem (y : ℝ) (hy' : y ∈ W) := hball y hy' (mem_closedBall_self hp.le)
  have hd (ξ : ℝ) (hξ : ξ ≠ 0) (y : ℝ) (h : y ∈ W) :
      HasDerivAt (fun s : ℝ => ExteriorJets.raw α θ 0 0 X s ξ)
        (ExteriorJets.raw α θ 0 1 X y ξ) y := by
    have hi := (holomorphic ha hξ θ).differentiableAt (open_region.mem_nhds (hmem y h))
    simp only [ExteriorJets.raw,iteratedDeriv_zero,iteratedDeriv_one,Complex.real_smul]
    exact (hi.hasDerivAt.comp_ofReal.const_mul _).const_mul _
  have hi := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y : ℝ => ExteriorJets.raw α θ 0 0 X y)
    (F' := fun y : ℝ => ExteriorJets.raw α θ 0 1 X y)
    hw (Eventually.mono hw fun y h =>
      (raw_integrable hα ha (hmem y h) X 0 0 θ).aestronglyMeasurable)
    (raw_integrable hα ha hy X 0 0 θ)
    (raw_integrable hα ha hy X 0 1 θ).aestronglyMeasurable
    ((Measure.ae_ne volume (0:ℝ)).mono fun _ hk y h =>
      raw_bound ha hk hp (hball y h) X 0 1 θ)
    (majorant_integrable hα (R/2) 1 0 θ)
    ((Measure.ae_ne volume (0:ℝ)).mono hd)).2
  refine hi.congr_of_eventuallyEq ?_
  filter_upwards [hw] with y h
  simpa only [ExteriorJets.raw,potential,pow_zero,one_mul,iteratedDeriv_zero,StarProduct.synth,
    smul_eq_mul,Complex.ofReal_mul] using (synthesis hα ha θ hs X (hmem y h)).symm

def projectedTerm (t : I) (X : ℝ) (z : ℂ) (ξ : ℝ) :=
  ExteriorSmooth.wave X ξ * deriv (sharpHat D.N D.χ (D.smooth t) ξ) z

theorem smooth_integral (t : I) (X : ℝ) (z : ℂ) :
    Integrable (D.projectedTerm t X z) ∧
      (∫ ξ, D.projectedTerm t X z ξ) = deriv (ExteriorSmooth.sharp D.N D.χ (D.smooth t) X) z := by
  have hi (q : ℕ) (hq : q ∈ Finset.range D.N) := ExteriorSmooth.wave_int
    (ExteriorSmooth.cutHat_int D.cutoff ((D.jets t).slice (q+1) (Finset.mem_range.mp hq))) X
  unfold projectedTerm
  simp only [ExteriorSmooth.sharpHat_deriv,ExteriorSmooth.sharp_deriv,ExteriorSmooth.series,
    Finset.mul_sum,mul_left_comm (ExteriorSmooth.wave X _)]
  constructor
  · exact integrable_finsetSum _ fun q hq => (hi q hq).const_mul _
  · rw [integral_finsetSum _ fun q hq => (hi q hq).const_mul _]
    exact Finset.sum_congr rfl fun q _ => integral_const_mul _ _

/-- Vertical derivative of the total exterior field in physical coordinates,
evaluated after the change x = λX. -/
def physical (t : I) (x y : ℝ) :=
  D.b t • (ExteriorSmooth.sharp D.N D.χ (D.smooth t) (x/D.a t) y +
    (potential D.α (D.rough t) (x/D.a t,y) : ℂ))

set_option maxHeartbeats 500000 in
theorem physical_derivative (t : I) (x : ℝ) {y : ℝ} (hy : (y:ℂ) ∈ discs)
    (hs : ∀ᵐ p ∂volume, D.rough t p ≠ 0 → p ∈ slab) :
    HasDerivAt (D.physical t x) ((D.field t).value mixed x y) y := by
  have ha := D.dil_pos t
  let X := x / D.a t
  let R := ExteriorJets.raw D.α (D.rough t) 0 1 X y
  let S := D.projectedTerm t X y
  have hR : Integrable R := raw_integrable D.positive D.subcritical (disc_mem hy) X 0 1 _
  have hS : Integrable S := (D.smooth_integral t X y).1
  have hd : HasDerivAt (fun w : ℝ => ExteriorSmooth.sharp D.N D.χ (D.smooth t) X w)
      (∫ ξ, S ξ) y := by
    rw [show (∫ ξ, S ξ) = _ from (D.smooth_integral t X y).2,
      ExteriorSmooth.sharp_deriv]
    exact (ExteriorSmooth.series_deriv D.N
      (fun q => ExteriorSmooth.low D.χ (D.smooth t q) X) y).comp_ofReal
  have hr := rough_vertical D.positive D.subcritical (D.rough t) hs X (disc_mem hy)
  have hg : HasDerivAt (D.physical t x) (D.b t • ((∫ ξ, S ξ) + ∫ ξ, R ξ)) y :=
    (hd.add hr).const_smul (D.b t)
  refine hg.congr_deriv ?_
  rw [← integral_add hS hR,D.value_eq t x hy]
  let J := fun ξ => S ξ + R ξ
  calc
    _ = ∫ k, (D.b t * D.a t) • J (D.a t*k) := by
      rw [integral_smul,Measure.integral_comp_mul_left J,abs_of_pos (inv_pos.mpr ha),
        mul_smul,smul_inv_smul₀ ha.ne']
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with k
      have he : ExteriorSmooth.wave X (D.a t*k) = Complex.exp (↑(k*x)*Complex.I) := by
        unfold ExteriorSmooth.wave X
        congr 1
        push_cast
        have h : (D.a t:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
        field_simp
      have hf : Complex.exp (((D.a t*k : ℝ):ℂ) * (X:ℂ) * Complex.I) =
          Complex.exp (↑(k*x)*Complex.I) := by
        rw [← Complex.ofReal_mul,show D.a t*k*X = k*x by unfold X; field_simp]
      simp only [J,S,R,projectedTerm,ExteriorJets.raw,Input.raw,pow_zero,one_mul,
        he,hf,mul_add,smul_add,Complex.real_smul]
      ring

end Physical
end Input

section Late

open Real StripTimes TimeChange
open ExteriorGaussian (Rough jetCost)
open ExteriorSmooth (bandwidth coefficient order scale_cost order_bounds)

/-- The scale D and the Taylor parameter M_a of Section 5. -/
def width (α l : ℝ) := exp (α/100 * √l)
def count (m l : ℝ) := q l ^ m

lemma width_ge {α : ℝ} (ha : 0 < α) (l : ℝ) : 1 ≤ width α l :=
  Real.one_le_exp (by positivity)

lemma count_ge {m : ℝ} (hm : 0 ≤ m) (l : ℝ) : 1 ≤ count m l :=
  Real.one_le_rpow (q_ge_one l) hm

/-- Coefficient of the polynomial part after frequency integration
but before the two powers of the clock scale. -/
def polynomialCost (C α m l : ℝ) :=
  4 * bandwidth C (count m l) (width α l) *
    coefficient (Widths.Rb α l) C (Widths.Rb α l * width α l ^ (-α/2))
      (width α l / (100 * count m l)) (order (count m l))

def polynomialConstant (C : ℝ) :=
  128000000 * exp 2 ^ 2 * C^3 * 100

theorem polynomial_bound {C α m : ℝ} (hC : 0 < C) (hm : 0 ≤ m) (l : ℝ) :
    polynomialCost C α m l ≤
      polynomialConstant C * q l ^ (6*m + 2000) * width α l ^ (-α/2) := by
  have hM := count_ge hm l
  have hD : 0 < width α l := exp_pos _
  have hq := q_pos l
  have hm' := zero_lt_one.trans_le hM
  have he : Widths.Rb α l = width α l * q l ^ (1000:ℕ) := rfl
  unfold polynomialCost
  rw [he,scale_cost hD _ _ hM]
  calc
    _ ≤ 128000000 * exp 2 ^ 2 * C^3 * count m l ^ 4 *
        (10 * count m l)^2 * (q l ^ (1000:ℕ))^2 * width α l ^ (-α/2) := by
      gcongr
      exact (order_bounds hM).2.2
    _ = _ := by
      have e : q l ^ (6*m + 2000) = count m l ^ 6 * (q l ^ (1000:ℕ))^2 := by
        rw [Real.rpow_add hq,mul_comm (6:ℝ),count,
          ← Real.rpow_mul_natCast hq.le m 6,← pow_mul,← Real.rpow_natCast]
        norm_num
      rw [e, polynomialConstant]
      ring

variable {lo C α m c₁ : ℝ}

def smoothPart (C α m l f : ℝ) := (4*exp (1/16) / f) *
  (q l ^ exponent α)^2 * polynomialCost C α m l

/-- The implicit Q^C losses in T₆ are fixed before the data and the
choice of λ_f. The bound is uniform over f ≥ lo. -/
theorem smooth_small (hC : 0 < C) (ha : 0 < α) (hm : 0 ≤ m) (hlo : 0 < lo) :
    ∀ᶠ l : ℝ in atTop, ∀ {f : ℝ}, lo ≤ f → smoothPart C α m l f ≤ epsilon l ^ 2 / 2 := by
  let K := (4*exp (1/16)/lo)*polynomialConstant C
  let N := 2 * exponent α + (6*m+2000)
  filter_upwards [power_absorbed (2*K) 0 (show (0:ℝ) < 1 by norm_num),
    strip_comparisons ha hC (1+N) m] with l hk hs
  intro f hf
  have hf' := hlo.trans_le hf
  have hq := q_pos l
  have hd := width_ge ha l
  have hd' := zero_lt_one.trans_le hd
  have hp := polynomial_bound (α := α) hC hm l
  have hK : 0 ≤ K := by unfold K polynomialConstant; positivity
  rw [Real.rpow_zero,mul_one,Real.rpow_one] at hk
  have hm₁ : width α l ^ (-α/2) ≤ width α l ^ (-α/4) :=
    Real.rpow_le_rpow_of_exponent_le hd (by linarith)
  have hm₂ : width α l ^ (-α/4) ≤ width α l ^ (-α/4) +
      (width α l / (100 * q l ^ m)) ^ (-α) + exp (-(l ^ (1/10:ℝ))) :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  unfold smoothPart
  calc
    _ ≤ (4*exp (1/16)/lo) * (q l ^ exponent α)^2 *
        (polynomialConstant C * q l ^ (6*m+2000) * width α l ^ (-α/2)) * 2 := by
      have hpc : 0 ≤ polynomialConstant C := by unfold polynomialConstant; positivity
      refine mul_le_mul_of_nonneg_right (le_trans
        (mul_le_mul_of_nonneg_left hp (by positivity)) ?_) (by positivity)
      gcongr
    _ = (2*K) * q l ^ N * width α l ^ (-α/2) := by
      unfold K N
      conv_rhs => rw [Real.rpow_add hq, mul_comm (2:ℝ) (exponent α)]
      rw [show q l ^ (exponent α * 2) = (q l ^ exponent α)^2 by
        simpa using Real.rpow_mul_natCast hq.le (exponent α) 2]
      ring
    _ ≤ q l ^ (1+N) *
        (width α l ^ (-α/4) + (width α l / (100*q l^m))^(-α) + exp (-(l^(1/10:ℝ)))) := by
      conv_rhs => rw [Real.rpow_add hq,Real.rpow_one]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hk (by positivity))
        (hm₁.trans hm₂) (by positivity) (by positivity)
    _ ≤ _ := hs.2.1

def roughPart (α c₁ l f : ℝ) :=
  4096 * ((q l ^ exponent α) * (q l ^ exponent α)) *
    jetCost 1 α (normalization α) (Widths.Rb α l * exp (-(c₁ * nextScale l))) *
    f ^ (α-1) * (2 * ((1/(f/32)) ^ α * Gamma α))

theorem rough_bound {l f : ℝ} (hα : 0 < α) (ha : α < 1) (hf : 0 < f) :
    roughPart α c₁ l f ≤ ExteriorJets.massCost α f * (q l ^ exponent α)^2 *
      (Widths.Rb α l * exp (-(c₁ * nextScale l))) := by
  have h₁ : 0 < (1-α)/2 := by linarith
  have hG := Gamma_pos_of_pos hα
  have hR : 0 ≤ Widths.Rb α l := by unfold Widths.Rb; positivity
  have hq := q_pos l
  have hr : 0 ≤ jetCost 0 α (normalization α) 1 := by
    unfold jetCost ExteriorGaussian.cost
    positivity
  refine le_trans ?_ (show 4096 * jetCost 1 α (normalization α) 1 * f ^ (α-1) *
      (2 * ((1/(f/32)) ^ α * Gamma α)) * (q l ^ exponent α)^2 *
      (Widths.Rb α l * exp (-(c₁ * nextScale l))) ≤ _ from ?_)
  · unfold roughPart jetCost
    exact le_of_eq (by ring)
  · unfold ExteriorJets.massCost
    gcongr
    exact le_add_of_nonneg_left hr

theorem rough_small (hα : 0 < α) (ha : α < 1) (hc : 0 < c₁) (hlo : 0 < lo) :
    ∀ᶠ l : ℝ in atTop, ∀ {f : ℝ}, lo ≤ f → roughPart α c₁ l f ≤ epsilon l ^ 2 / 2 := by
  filter_upwards [ExteriorJets.absorb hc (ExteriorJets.massCost α lo) α,
    eventually_gt_atTop (0:ℝ), log_losses (log 2) 0 2 (by norm_num : (0:ℝ) < 5/4)
      (by norm_num : (1:ℝ)/12 < 5/4) (by positivity : 0 < c₁/2)] with l h hl hsmall
  intro f hf
  have hR : 0 ≤ Widths.Rb α l := by unfold Widths.Rb; positivity
  refine (rough_bound hα ha (hlo.trans_le hf)).trans (le_trans ?_ (h.trans ?_))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ExteriorJets.massCost_le hα ha hlo hf) (sq_nonneg _))
      (by positivity)
  · rw [epsilon_eq hl,le_div_iff₀ (by norm_num : (0:ℝ) < 2),
      ← log_le_log_iff (by positivity) (by positivity),
      log_mul (exp_pos _).ne' (by norm_num),log_exp,Real.log_pow,log_exp]
    unfold nextScale
    norm_num
    linarith

theorem bandwidth_small (hα : 0 < α) (C m : ℝ) :
    ∀ᶠ l : ℝ in atTop, 2 * bandwidth C (count m l) (width α l) ≤ 1 := by
  let K := 2 * exp 2 * 40000 * C
  filter_upwards [log_losses K (3*m) 0 (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)<1/2) (by positivity : 0 < α/100)] with l h
  have hq := q_pos l
  unfold bandwidth count width
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul,← mul_assoc,← mul_assoc,← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right
    (show K ≤ exp K by linarith [Real.add_one_le_exp K]) (by positivity)) ?_
  rw [Real.rpow_def_of_pos hq, ← exp_natCast_mul, ← exp_add, Real.sqrt_eq_rpow,exp_le_exp]
  norm_num
  linarith

/-- H2 supplies the late clock and join, H3 supplies the cut-off
potential, and H4 supplies the exterior density. No Fourier estimate
of the differentiated fields is imposed in this interface. -/
structure LateData (α C c₁ lo m l : ℝ) where
  t₀ : ℝ
  T : ℝ
  f : ℝ
  H : ℝ
  S : ℝ
  C' : ℝ
  γ : ℝ
  g : ℝ → ℝ
  b : ℝ → ℝ
  bstar : ℝ → ℝ
  floor : lo ≤ f
  thin : γ ≤ 1/16
  late : Late t₀ T α C' l (q l) S f g b bstar (speed α H T g)
  join : freq f T g t₀ = q l ^ exponent α
  φ : Icc t₀ T → Gsqg.Field
  θ : Icc t₀ T → Source
  smooth : ∀ t, ExteriorSmooth.Potential C (Widths.Rb α l * width α l ^ (-α/2))
    (width α l / (100 * count m l)) (Widths.Rb α l) (φ t)
  rough : ∀ t, Rough (Widths.Rb α l) γ c₁ (nextScale l) (θ t)

namespace LateData

variable {l : ℝ} (D : LateData α C c₁ lo m l)
  (hα : 0 < α) (ha : α < 1) (hC : 0 < C) (hm : 0 ≤ m) (hlo : 0 < lo)
  (hΞ : 2 * bandwidth C (count m l) (width α l) ≤ 1)

def input : Input (Icc D.t₀ D.T) where
  α := α
  f := D.f
  A := q l ^ exponent α
  Ξ := bandwidth C (count m l) (width α l)
  M := Widths.Rb α l * exp (-(c₁*nextScale l))
  C := C
  B := Widths.Rb α l * width α l ^ (-α/2)
  d := width α l / (100 * count m l)
  R := Widths.Rb α l
  N := order (count m l)
  χ := ExteriorSmooth.window (bandwidth C (count m l) (width α l))
  a t := freq D.f D.T D.g t
  b t := (speed α D.H D.T D.g t)⁻¹
  smooth t := ExteriorSmooth.evalJets (D.φ t)
  rough := D.θ
  positive := hα
  subcritical := ha
  lower := hlo.trans_le D.floor
  dilation t := (ExteriorJets.physical_scales D.late D.join t.property).1
  reciprocal t := (ExteriorJets.physical_scales D.late D.join t.property).2
  scale := ExteriorSmooth.scales_of_choice (count_ge hm l) hC (exp_pos _) hΞ
  cutoff := ExteriorSmooth.window_cut
    (ExteriorSmooth.scales_of_choice (count_ge hm l) hC (exp_pos _) hΞ).pos
  jets t := (D.smooth t).data (by unfold Widths.Rb; positivity) hC.le
    (by unfold Widths.Rb width; positivity) (by unfold width count; have := q_pos l; positivity)
    (order_bounds (count_ge hm l)).1
  mass_nonneg := by unfold Widths.Rb; positivity
  mass t := (D.rough t).mass D.thin (by unfold Widths.Rb; positivity)

theorem input_cost :
    (D.input hα ha hC hm hlo hΞ).cost = smoothPart C α m l D.f + roughPart α c₁ l D.f := by
  unfold Input.cost Input.U Input.V
  simp only [input,smoothPart,polynomialCost,roughPart]
  ring

theorem derivative (t : Icc D.t₀ D.T) (x : ℝ) {y : ℝ} (hy : (y:ℂ) ∈ discs) :
    let d := D.input hα ha hC hm hlo hΞ
    HasDerivAt (d.physical t x) ((d.field t).value mixed x y) y :=
  (D.input hα ha hC hm hlo hΞ).physical_derivative t x hy
    ((D.rough t).in_slab D.thin)

end LateData

/-- Lemma 5.8(ii). The T₆ estimate uses the weight and coefficient at the same time. The threshold
is independent of the time interval, dilation and potential data. The
first integral is against dk, the second against the mixed measure. -/
theorem source_six_input (hα : 0 < α) (ha : α < 1) (hC : 0 < C) (hm : 0 ≤ m)
    (hlo : 0 < lo) (hc : 0 < c₁) :
    ∀ᶠ l : ℝ in atTop, ∃ hΞ : 2 * bandwidth C (count m l) (width α l) ≤ 1,
      ∀ D : LateData α C c₁ lo m l,
      let d := D.input hα ha hC hm hlo hΞ
      d.cost ≤ epsilon l ^ 2 ∧ Integrable d.peak ∧ (∫ k, d.peak k) ≤ epsilon l ^ 2 ∧
      Integrable d.envelope mixed ∧
      (∫ k, d.envelope k ∂mixed) ≤ (1+lo⁻¹) * epsilon l ^ 2 ∧
      (∀ (t : Icc D.t₀ D.T) (n : ℤ), (d.field t).ψ n = 0) ∧
      (∀ {δ : ℝ} (he : δ ≤ 1/10) (t : Icc D.t₀ D.T) (r : ℝ), r ≤ D.f/16 →
        ∀ (q : ℕ) (k : ℝ),
          TimeWeight.horizontal r k * ‖CompositionFirst.coeff (d.field t) he q k‖ ≤
            (8 * (40/3:ℝ)^q) * d.envelope k) := by
  filter_upwards [bandwidth_small hα C m, smooth_small hC hα hm hlo,
    rough_small hα ha hc hlo] with l hΞ h₀ h₁
  refine ⟨hΞ,?_⟩
  intro D d
  have : Nonempty (Icc D.t₀ D.T) := ⟨⟨D.t₀,left_mem_Icc.mpr D.late.rescale.start⟩⟩
  have hd : d.cost ≤ epsilon l ^ 2 := by
    rw [show d.cost = _ from D.input_cost hα ha hC hm hlo hΞ]
    exact (add_le_add (h₀ D.floor) (h₁ D.floor)).trans_eq (add_halves _)
  refine ⟨hd,d.peak_mass.1,d.peak_mass.2.trans hd,d.envelope_mass.1,
    d.envelope_mass.2.trans ?_,d.field_int,fun he t _ hr => d.coeff_majorant he t hr⟩
  have hlow : lo ≤ d.f := D.floor
  have hf := hlo.trans_le hlow
  have hi : d.f⁻¹ ≤ lo⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hlo hlow
  exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1+d.f⁻¹)).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hi) (sq_nonneg _))

end Late
end Gsqg.StripSourceSix
