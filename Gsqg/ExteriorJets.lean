module

public import Gsqg.ExteriorGaussian
public import Gsqg.Partials
public import Gsqg.Widths
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# Physical derivatives of the rough exterior stream function

In Lemma 5.4(c), differentiation horizontally costs powers of |ξ|,
while vertical derivatives are taken by the Cauchy formula on a
separated complex disc. The integral estimates are uniform in X. We
work on an open neighbourhood of both closed physical bands, so the
assertions at their endpoints are classical, two-sided derivatives.
-/

noncomputable section
open Set Filter MeasureTheory Real Metric
open scoped Topology
namespace Gsqg.ExteriorJets
open ExteriorGaussian

variable {α X Y ξ R : ℝ} {θ : Source}

def potential (α : ℝ) (θ : Source) (x : Point) :=
  ∫ p, HeatAnalytic.planePotential α (x-p) * θ p

def raw (α : ℝ) (θ : Source) (m n : ℕ) (X Y : ℂ) (ξ : ℝ) : ℂ :=
  ((ξ : ℂ) * Complex.I)^m * Complex.exp ((ξ : ℂ)*X*Complex.I) *
    (normalization α • iteratedDeriv n (density α ξ θ) Y)

def term (α : ℝ) (θ : Source) (m n : ℕ) (X Y ξ : ℝ) :=
  (raw α θ m n X Y ξ).re

def jet (α : ℝ) (θ : Source) (m n : ℕ) (X Y : ℝ) :=
  ∫ ξ, term α θ m n X Y ξ

def factor (α R : ℝ) (n : ℕ) :=
  |normalization α| * (n.factorial * cost α / R^n)

def majorant (α R : ℝ) (n m : ℕ) (θ : Source) (ξ : ℝ) :=
  (factor α R n * ‖θ‖) * TimeWeight.tail (α + m) 4 ξ

theorem majorant_integrable (hα : 0 < α) (R : ℝ) (n m : ℕ) (θ : Source) :
    Integrable (majorant α R n m θ) :=
  (TimeWeight.tail_integrable (by positivity : 0 < α + m) (by norm_num : (0:ℝ) < 4)).const_mul _

theorem raw_bound (ha : α < 1) (hk : ξ ≠ 0) (hR : 0 < R)
    (hy : closedBall (Y:ℂ) R ⊆ region) (X : ℝ) (m n : ℕ) (θ : Source) :
    ‖raw α θ m n X Y ξ‖ ≤ majorant α R n m θ ξ := by
  have hv := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    ((holomorphic ha hk θ).diffContOnCl_ball hy)
    (fun _ hw => density_bound ha hk θ (hy (sphere_subset_closedBall hw)))
  rw [raw,norm_mul,norm_mul,norm_pow,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,← Complex.ofReal_mul,
    Complex.norm_exp_ofReal_mul_I,mul_one,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
    (by positivity)).trans_eq ?_
  unfold envelope majorant factor TimeWeight.tail
  rw [show α + (m:ℝ) - 1 = (α-1) + m by ring,Real.rpow_add (abs_pos.mpr hk),
    Real.rpow_natCast,show -|ξ|/8 = -(4/32*|ξ|) by ring]
  ring

theorem term_bound (ha : α < 1) (hk : ξ ≠ 0) (hR : 0 < R)
    (hy : closedBall (Y:ℂ) R ⊆ region) (X : ℝ) (m n : ℕ) (θ : Source) :
    ‖term α θ m n X Y ξ‖ ≤ majorant α R n m θ ξ := by
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (raw_bound ha hk hR hy X m n θ)

theorem raw_measurable (ha : α < 1) (hR : 0 < R)
    (hy : closedBall (Y:ℂ) R ⊆ region) (X : ℝ) (m n : ℕ) (θ : Source) :
    StronglyMeasurable (raw α θ m n X Y) := by
  have hc : ContinuousOn (raw α θ m n X Y) {k | k ≠ 0} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hd := continuous_jets_of_ball (X := ClockCoefficients.NZ)
      (k := fun k => k.val) (y := fun _ => (Y:ℂ)) (q := fun _ => θ) n
      ha continuous_subtypeVal continuous_const continuous_const (fun k => k.property)
      hR (fun _ => hy)
    refine Continuous.mul ?_ ((continuous_const (y := normalization α)).smul hd)
    fun_prop
  exact hc.stronglyMeasurable_of_countable_compl (by simp)

theorem raw_integrable (hα : 0 < α) (ha : α < 1) (hz : (Y:ℂ) ∈ region)
    (X : ℝ) (m n : ℕ) (θ : Source) : Integrable (raw α θ m n X Y) := by
  obtain ⟨R,hR,hy⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (open_region.mem_nhds hz)
  refine (majorant_integrable hα R n m θ).mono'
    (raw_measurable ha hR hy X m n θ).aestronglyMeasurable ?_
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with k hk using raw_bound ha hk hR hy X m n θ

theorem term_integrable (hα : 0 < α) (ha : α < 1) (hz : (Y:ℂ) ∈ region)
    (X : ℝ) (m n : ℕ) (θ : Source) : Integrable (term α θ m n X Y) :=
  (raw_integrable hα ha hz X m n θ).re

theorem term_horizontal (α ξ X Y : ℝ) (m n : ℕ) (θ : Source) :
    HasDerivAt (fun x => term α θ m n x Y ξ) (term α θ (m+1) n X Y ξ) X := by
  have hd : HasDerivAt (fun x => raw α θ m n x Y ξ) (raw α θ (m+1) n X Y ξ) (X:ℂ) := by
    refine ((((((hasDerivAt_id' (X:ℂ)).const_mul (ξ:ℂ)).mul_const Complex.I).cexp.const_mul
      (((ξ:ℂ)*Complex.I)^m))).mul_const _).congr_deriv ?_
    unfold raw
    rw [pow_succ]
    ring
  exact hd.real_of_complex

theorem term_vertical (ha : α < 1) (hk : ξ ≠ 0) (hy : (Y:ℂ) ∈ region)
    (X : ℝ) (m n : ℕ) (θ : Source) :
    HasDerivAt (fun y => term α θ m n X y ξ) (term α θ m (n+1) X Y ξ) Y := by
  have ha' := (holomorphic ha hk θ).analyticAt (open_region.mem_nhds hy)
  have hd : AnalyticAt ℂ (iteratedDeriv n (density α ξ θ)) (Y:ℂ) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hd' : HasDerivAt (fun y => raw α θ m n X y ξ) (raw α θ m (n+1) X Y ξ) (Y:ℂ) := by
    simp only [raw,Complex.real_smul,iteratedDeriv_succ]
    exact (hd.differentiableAt.hasDerivAt.const_mul _).const_mul _
  exact hd'.real_of_complex

theorem jet_horizontal (hα : 0 < α) (ha : α < 1) (hy : (Y:ℂ) ∈ region)
    (X : ℝ) (m n : ℕ) (θ : Source) :
    HasDerivAt (fun x => jet α θ m n x Y) (jet α θ (m+1) n X Y) X := by
  obtain ⟨R,hR,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (open_region.mem_nhds hy)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x => term α θ m n x Y) (F' := fun x => term α θ (m+1) n x Y)
    univ_mem
    (Eventually.of_forall fun x => (term_integrable hα ha hy x m n θ).aestronglyMeasurable)
    (term_integrable hα ha hy X m n θ)
    (term_integrable hα ha hy X (m+1) n θ).aestronglyMeasurable
    ((Measure.ae_ne volume (0:ℝ)).mono fun _ hk x _ => term_bound ha hk hR hr x (m+1) n θ)
    (majorant_integrable hα R n (m+1) θ)
    (ae_of_all _ fun k x _ => term_horizontal α k x Y m n θ)).2

theorem jet_vertical (hα : 0 < α) (ha : α < 1) (hy : (Y:ℂ) ∈ region)
    (X : ℝ) (m n : ℕ) (θ : Source) :
    HasDerivAt (fun y => jet α θ m n X y) (jet α θ m (n+1) X Y) Y := by
  obtain ⟨R,hR,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (open_region.mem_nhds hy)
  have hp := half_pos hR
  let W : Set ℝ := (Complex.ofReal ⁻¹' ball (Y:ℂ) (R/2))
  have hw : W ∈ 𝓝 Y := Complex.continuous_ofReal.continuousAt (ball_mem_nhds _ hp)
  have hball (y : ℝ) (hy' : y ∈ W) : closedBall (y:ℂ) (R/2) ⊆ region := by
    intro z hz
    apply hr
    have he : dist (y:ℂ) (Y:ℂ) < R/2 := hy'
    rw [mem_closedBall]
    linarith [dist_triangle z y Y,mem_closedBall.mp hz]
  have hmem (y : ℝ) (hy' : y ∈ W) := hball y hy' (mem_closedBall_self hp.le)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y => term α θ m n X y) (F' := fun y => term α θ m (n+1) X y)
    hw (Eventually.mono hw fun y h =>
      (term_integrable hα ha (hmem y h) X m n θ).aestronglyMeasurable)
    (term_integrable hα ha hy X m n θ)
    (term_integrable hα ha hy X m (n+1) θ).aestronglyMeasurable
    ((Measure.ae_ne volume (0:ℝ)).mono fun _ hk y h => term_bound ha hk hp (hball y h) X m (n+1) θ)
    (majorant_integrable hα (R/2) (n+1) m θ)
    ((Measure.ae_ne volume (0:ℝ)).mono fun _ hk y h =>
      term_vertical ha hk (hmem y h) X m n θ)).2

theorem jet_zero (hα : 0 < α) (ha : α < 1)
    (hs : ∀ᵐ p ∂volume, θ p ≠ 0 → p ∈ slab) (hy : (Y:ℂ) ∈ region) (X : ℝ) :
    jet α θ 0 0 X Y = potential α θ (X,Y) := by
  have h := synthesis hα ha θ hs X hy
  have he : (∫ ξ, raw α θ 0 0 X Y ξ) = (potential α θ (X,Y):ℂ) := by
    simpa only [raw,potential,pow_zero,one_mul,iteratedDeriv_zero,StarProduct.synth,
      smul_eq_mul,Complex.ofReal_mul] using h
  have hi := integral_re (raw_integrable hα ha hy X 0 0 θ)
  rw [he] at hi
  exact hi

open Partials

/-- Coordinate derivatives, including all derivatives at the edges of
the bands. The neighborhood is essential when taking the next one. -/
theorem vertical_formula (hα : 0 < α) (ha : α < 1)
    (hs : ∀ᵐ p ∂volume, θ p ≠ 0 → p ∈ slab) (hy : (Y:ℂ) ∈ region) (X : ℝ) (n : ℕ) :
    (dy^[n] (potential α θ)) (X,Y) = jet α θ 0 n X Y := by
  induction n generalizing Y with
  | zero => exact (jet_zero hα ha hs hy X).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have he : (fun y => (dy^[n] (potential α θ)) (X,y)) =ᶠ[𝓝 Y] jet α θ 0 n X := by
      filter_upwards [Complex.continuous_ofReal.continuousAt (open_region.mem_nhds hy)]
        with y h using ih h
    exact he.deriv_eq.trans (jet_vertical hα ha hy X 0 n θ).deriv

theorem partial_formula (hα : 0 < α) (ha : α < 1)
    (hs : ∀ᵐ p ∂volume, θ p ≠ 0 → p ∈ slab) (hy : (Y:ℂ) ∈ region) (X : ℝ) (m n : ℕ) :
    (dx^[m] (dy^[n] (potential α θ))) (X,Y) = jet α θ m n X Y := by
  induction m generalizing X with
  | zero => exact vertical_formula hα ha hs hy X n
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have he : (fun x => (dx^[m] (dy^[n] (potential α θ))) (x,Y)) =ᶠ[𝓝 X]
        (fun x => jet α θ m n x Y) := Eventually.of_forall ih
    exact he.deriv_eq.trans (jet_horizontal hα ha hy X m n θ).deriv

/-- Only the derivative order and α enter this constant. -/
def constant (α : ℝ) (m n : ℕ) :=
  factor α (1/20) n * (2 * ((1 / (4 / 32)) ^ (α + m) * Gamma (α + m)))

theorem constant_nonneg (hα : 0 < α) (ha : α < 1) (m n : ℕ) : 0 ≤ constant α m n := by
  have hs : 0 < (1-α)/2 := by linarith
  unfold constant factor cost
  positivity

theorem jet_bound (hα : 0 < α) (ha : α < 1) (hy : |Y| ∈ Icc (1/2:ℝ) (3/2))
    (X : ℝ) (m n : ℕ) (θ : Source) :
    |jet α θ m n X Y| ≤ constant α m n * ‖θ‖ := by
  have hr : closedBall (Y:ℂ) (1/20) ⊆ region := fun _ hw => band_region hy hw
  rw [jet,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (majorant_integrable hα (1/20) n m θ) ?_).trans_eq ?_
  · filter_upwards [Measure.ae_ne volume (0:ℝ)] with k hk using
      term_bound ha hk (by norm_num) hr X m n θ
  · unfold majorant constant
    rw [integral_const_mul,TimeWeight.tail_mass (by positivity : 0 < α + m) (by norm_num)]
    ring

/-- The mixed physical derivative bound in (st:ext)(c) from (H4). -/
theorem physical_bound {γ c₁ L : ℝ} (hα : 0 < α) (ha : α < 1)
    (hγ : γ ≤ 1/16) (hR : 0 ≤ R) (h : Rough R γ c₁ L θ)
    (hy : |Y| ∈ Icc (1/2:ℝ) (3/2)) (X : ℝ) (m n : ℕ) :
    |(dx^[m] (dy^[n] (potential α θ))) (X,Y)| ≤
      constant α m n * R * exp (-(c₁*L)) := by
  rw [partial_formula hα ha (h.in_slab hγ) (band_region hy (mem_closedBall_self (by norm_num))),
    mul_assoc]
  exact (jet_bound hα ha hy X m n θ).trans
    (mul_le_mul_of_nonneg_left (h.mass hγ hR) (constant_nonneg hα ha m n))

/-- Evenness follows from simultaneous inversion in the plane. The
source symmetry is required only almost everywhere. -/
theorem potential_even (α : ℝ) (h : ∀ᵐ p ∂volume, θ (-p) = θ p) (x : Point) :
    potential α θ (-x) = potential α θ x := by
  unfold potential
  have hPlane : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  conv_lhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards [h] with p hp
  rw [hp,show -x - -p = -(x-p) by abel]
  simp [HeatAnalytic.planePotential,Kernel.radius,sub_sq_comm p.1 x.1,sub_sq_comm p.2 x.2]

/-- On the closed bands every mixed derivative varies continuously
with both position and the L¹ source, for a uniformly bounded family. -/
theorem continuous_partials {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
    {φ : Z → Source} {x y : Z → ℝ} {M : ℝ}
    (hα : 0 < α) (ha : α < 1) (hx : Continuous x) (hy : Continuous y)
    (hφ : Continuous φ) (hm : ∀ i, ‖φ i‖ ≤ M)
    (hs : ∀ i, ∀ᵐ p ∂volume, φ i p ≠ 0 → p ∈ slab)
    (hb : ∀ i, |y i| ∈ Icc (1/2:ℝ) (3/2)) (m n : ℕ) :
    Continuous fun i => (dx^[m] (dy^[n] (potential α (φ i)))) (x i,y i) := by
  have hc (i) : (y i:ℂ) ∈ centres := Or.inr ⟨_,hb i,rfl⟩
  have hreg (i) := band_region (hb i) (mem_closedBall_self (by norm_num))
  have hformula (i) := partial_formula hα ha (hs i) (hreg i) (x i) m n
  simp_rw [hformula]
  have hcost : 0 ≤ factor α (1/20) n := by
    have hp : 0 < (1-α)/2 := by linarith
    unfold factor cost
    positivity
  rw [continuous_iff_continuousAt]
  intro i
  change Tendsto (fun j => ∫ k, term α (φ j) m n (x j) (y j) k) (𝓝 i)
    (𝓝 (∫ k, term α (φ i) m n (x i) (y i) k))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun k => (factor α (1/20) n * M) * TimeWeight.tail (α + m) 4 k)
  · exact Eventually.of_forall fun j =>
      (term_integrable hα ha (hreg j) (x j) m n (φ j)).aestronglyMeasurable
  · refine Eventually.of_forall fun j => ?_
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with k hk
    apply (term_bound ha hk (by norm_num : (0:ℝ) < 1/20)
      (fun _ h => band_region (hb j) h) (x j) m n (φ j)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm j) hcost)
      (by unfold TimeWeight.tail; positivity)
  · exact (TimeWeight.tail_integrable (by positivity : 0 < α + m) (by norm_num)).const_mul _
  · filter_upwards [Measure.ae_ne volume (0:ℝ)] with k hk
    have hd := continuous_jets n ha (continuous_const (y := k))
      (Complex.continuous_ofReal.comp hy) hφ (fun _ => hk) hc
    have h : Continuous fun j => term α (φ j) m n (x j) (y j) k := by
      unfold term raw
      exact Complex.continuous_re.comp (Continuous.mul (by fun_prop)
        ((continuous_const (y := normalization α)).smul hd))
    exact h.tendsto i

section Mass

open TimeWeight

variable {I : Type*} {f A M : ℝ} {a b : I → ℝ} {φ : I → Source}

def discs : Set ℂ := closedBall 1 (1/4) ∪ closedBall (-1) (1/4)

instance : Nonempty discs := ⟨⟨1,Or.inl (mem_closedBall_self (by norm_num))⟩⟩

def mode (n : ℕ) (α : ℝ) (φ : I → Source) (t : I) (z : discs) (k : ℝ) : ℂ :=
  normalization α • iteratedDeriv n (density α k (φ t)) z

def value (α f : ℝ) (a b : I → ℝ) (φ : I → Source) (p : I × discs) (k : ℝ) :=
  TimeWeight.weight (f/16) (a p.1) k * (b p.1 * a p.1 *
    (‖mode 0 α φ p.1 p.2 (a p.1*k)‖ + ‖mode 1 α φ p.1 p.2 (a p.1*k)‖))

/-- The simultaneous supremum in Lemma 5.4(c), evaluated *before*
integrating the frequency. Its value at k = 0 does not affect that integral. -/
def psi (α f : ℝ) (a b : I → ℝ) (φ : I → Source) (k : ℝ) :=
  ⨆ p : I × discs, value α f a b φ p k

theorem mode_bounds (hα : 0 < α) (ha : α < 1) (hf : 0 < f)
    (hl : ∀ t, a t ∈ Icc f A) (hb : ∀ t, b t ∈ Icc 0 A)
    (hm : 0 ≤ M) (hM : ∀ t, ‖φ t‖ ≤ M) (n : ℕ) :
    FourierBounds a b (fun _ _ _ => 0) (mode n α φ) α (f/16) f 0 A A 0
      (jetCost n α (normalization α) M) where
  alpha_pos := hα
  alpha_lt := ha
  c_pos := hf
  lower t := (hl t).1
  upper t := (hl t).2
  radius := le_rfl
  cutoff_nonneg := le_rfl
  cutoff := by norm_num
  inv_nonneg t := (hb t).1
  inv_bound t := (hb t).2
  support _ _ _ _ := rfl
  first _ _ _ := by simp
  second t z _ hk := ExteriorGaussian.jet_bound n ha hk _ (hM t) (Or.inl z.property)
  nonneg := by
    have hs : 0 < (1-α)/2 := by linarith
    unfold jetCost cost
    positivity
  regular₀ _ _ := continuousOn_const
  regular₁ t z := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_const (y := normalization α)).smul (continuous_jets
      (X := ClockCoefficients.NZ) n ha continuous_subtypeVal (continuous_const (y := z.val))
      (continuous_const (y := φ t)) (fun k => k.property) (fun _ => Or.inl z.property)))

def massCost (α f : ℝ) := 4096 *
  (jetCost 0 α (normalization α) 1 + jetCost 1 α (normalization α) 1) *
    f^(α-1) * (2 * ((1 / (f / 32)) ^ α * Gamma α))

/-- A uniform frequency majorant for both vertical orders with no time
regularity assumptions. The two factors a and b are evaluated together. -/
theorem psi_mass [Nonempty I] (hα : 0 < α) (ha : α < 1) (hf : 0 < f)
    (hl : ∀ t, a t ∈ Icc f A) (hb : ∀ t, b t ∈ Icc 0 A)
    (hm : 0 ≤ M) (hM : ∀ t, ‖φ t‖ ≤ M) :
    Integrable (psi α f a b φ) ∧ (∫ k, psi α f a b φ k) ≤ massCost α f * A^2 * M := by
  let U (n : ℕ) := jetCost n α (normalization α) M
  have hu := mode_bounds hα ha hf hl hb hm hM
  have hi (n : ℕ) : Integrable (secondModel α f A A (U n)) :=
    (tail_integrable hα hf).const_mul _
  have hc (p : I × discs) : ContinuousOn (value α f a b φ p) {k | k ≠ 0} := by
    have hg (n) : ContinuousOn (fun k => mode n α φ p.1 p.2 (a p.1*k)) {k | k ≠ 0} :=
      ((hu n).regular₁ p.1 p.2).comp (continuousOn_const.mul continuousOn_id)
        (fun _ hk => mul_ne_zero (hf.trans_le (hl p.1).1).ne' hk)
    exact (show Continuous (TimeWeight.weight (f/16) (a p.1)) by unfold TimeWeight.weight; fun_prop).continuousOn.mul
      ((continuousOn_const (c := b p.1 * a p.1)).mul ((hg 0).norm.add (hg 1).norm))
  have hlo (p : I × discs) (k : ℝ) (_hk : k ≠ 0) : 0 ≤ value α f a b φ p k := by
    have := hf.trans_le (hl p.1).1
    have := (hb p.1).1
    unfold value TimeWeight.weight
    positivity
  have hhi (p : I × discs) (k : ℝ) (hk : k ≠ 0) :
      value α f a b φ p k ≤ secondModel α f A A (U 0) k + secondModel α f A A (U 1) k := by
    unfold value
    rw [mul_add,mul_add]
    exact add_le_add ((hu 0).second_le _ _ hk) ((hu 1).second_le _ _ hk)
  obtain ⟨i,h⟩ := integrable_sup_of_majorant (value α f a b φ) ((hi 0).add (hi 1)) hc hlo hhi
  refine ⟨i,h.trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hi 0) (hi 1)]
  unfold secondModel
  rw [integral_const_mul,integral_const_mul,tail_mass hα hf]
  unfold U massCost jetCost
  ring

theorem massCost_le {lo : ℝ} (hα : 0 < α) (ha : α < 1) (hlo : 0 < lo)
    (hl : lo ≤ f) : massCost α f ≤ massCost α lo := by
  have hf := hlo.trans_le hl
  have h₁ := Real.rpow_le_rpow_of_nonpos hlo hl (sub_nonpos.mpr ha.le)
  have h₂ := Real.rpow_le_rpow (by positivity : 0 ≤ 1 / (f / 32))
    (one_div_le_one_div_of_le (by positivity : 0 < lo / 32) (by linarith)) hα.le
  have hs : 0 < (1-α)/2 := by linarith
  unfold massCost jetCost cost
  gcongr

open StripTimes

/-- At each fixed α, domination of the prefactor by half the available
exponential decay is uniform over all admissible final frequencies. -/
theorem absorb {c₁ : ℝ} (hc : 0 < c₁) (D α : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      D * (q l ^ exponent α)^2 * (Widths.Rb α l * exp (-(c₁*nextScale l))) ≤
        exp (-(c₁*nextScale l)/2) := by
  filter_upwards [log_losses D (2 * exponent α + 1000) (α/100)
    (by norm_num : (0:ℝ) < 5/4) (by norm_num : (1:ℝ)/2 < 5/4)
    (by positivity : 0 < c₁/2)] with l h
  have hq := q_pos l
  have hR : 0 ≤ Widths.Rb α l := by unfold Widths.Rb; positivity
  have hD : D ≤ exp D := by linarith [add_one_le_exp D]
  calc
    _ ≤ exp D * (q l ^ exponent α)^2 * (Widths.Rb α l * exp (-(c₁*nextScale l))) := by
      gcongr
    _ = exp (D + (2 * exponent α + 1000) * log (q l) +
        α/100 * l^(1/2:ℝ) - c₁ * nextScale l) := by
      rw [show Widths.Rb α l = exp (α/100 * √l) * q l ^ 1000 from rfl,
        Real.sqrt_eq_rpow,Real.rpow_def_of_pos hq,← Real.rpow_natCast (q l) 1000,
        Real.rpow_def_of_pos hq,pow_two,← exp_add,← exp_add,← exp_add,← exp_add,← exp_add]
      congr 1
      norm_num
      ring
    _ ≤ _ := exp_le_exp.mpr (by unfold nextScale; linarith)

open TimeChange

theorem physical_scales {a T C l Q S H : ℝ} {g b bstar : ℝ → ℝ}
    (he : Late a T α C l Q S f g b bstar (speed α H T g))
    (hj : freq f T g a = Q ^ exponent α) {t : ℝ} (ht : t ∈ Icc a T) :
    freq f T g t ∈ Icc f (Q ^ exponent α) ∧
    (speed α H T g t)⁻¹ ∈ Icc 0 (Q ^ exponent α) := by
  have hm : clock T (speed α H T g) t ∈ span a T (speed α H T g) := by
    rw [← he.rescale.onto]
    exact mem_image_of_mem _ ht
  have hr := ClockCoefficients.frequency_range he hj hm.2
  dsimp only at hr
  rwa [max_eq_left hm.1,he.rescale.left ht] at hr

/-- Lemma 5.4(c), last estimate. Here a = t₀ is the joining time,
f = λ_f, and ν and λ are computed from the same frame length g. The
large-scale threshold is chosen before the time interval, f and the
entire family of (H4) sources are supplied. -/
theorem psi_small {lo c₁ : ℝ} (hα : 0 < α) (ha : α < 1)
    (hlo : 0 < lo) (hc : 0 < c₁) :
    ∀ᶠ l : ℝ in atTop, ∀ {a T f C S H γ : ℝ} {g b bstar : ℝ → ℝ},
      lo ≤ f → γ ≤ 1/16 →
      Late a T α C l (q l) S f g b bstar (speed α H T g) →
      freq f T g a = q l ^ exponent α →
      ∀ φ : Icc a T → Source, (∀ t, Rough (Widths.Rb α l) γ c₁ (nextScale l) (φ t)) →
      let Ψ := psi α f (fun t : Icc a T => freq f T g t)
        (fun t => (speed α H T g t)⁻¹) φ
      Integrable Ψ ∧ (∫ k, Ψ k) ≤ exp (-(c₁ * nextScale l)/2) := by
  filter_upwards [absorb hc (massCost α lo) α] with l h
  intro a T f C S H γ g b bstar hf hγ he hj φ hφ
  have : Nonempty (Icc a T) := ⟨⟨a,left_mem_Icc.mpr he.rescale.start⟩⟩
  have hR : 0 ≤ Widths.Rb α l := by unfold Widths.Rb; positivity
  obtain ⟨hi,hi'⟩ := psi_mass (a := fun t : Icc a T => freq f T g t)
    (b := fun t => (speed α H T g t)⁻¹) (φ := φ) hα ha (hlo.trans_le hf)
    (fun t => (physical_scales he hj t.property).1)
    (fun t => (physical_scales he hj t.property).2)
    (mul_nonneg hR (exp_pos _).le) (fun t => (hφ t).mass hγ hR)
  exact ⟨hi,hi'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (massCost_le hα ha hlo hf) (sq_nonneg _)) (mul_nonneg hR (exp_pos _).le)).trans h)⟩

end Mass

end Gsqg.ExteriorJets
