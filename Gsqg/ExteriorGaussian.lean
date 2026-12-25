module

public import Gsqg.GaussianTail
public import Gsqg.HeatAnalytic
public import Gsqg.StarProduct
public import Gsqg.HeatKernel
public import Gsqg.ClockCoefficients
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-!
# The separated Gaussian potential in Lemma 5.4(c)

The source is a real L¹ class on the plane. It is restricted to the
slab |Y'| ≤ 1/8, which contains the support in (H4). The complex
variable is the output height Y. The Fourier frequency ξ is real and
nonzero. No value at the atomic zero frequency is asserted here.
-/

noncomputable section
open Set Filter MeasureTheory Real Metric
open scoped Topology

namespace Gsqg.ExteriorGaussian

abbrev Source := Point →₁[volume] ℝ

def slab := {w : Point | |w.2| ≤ 1/8}

theorem measurable_slab : MeasurableSet slab :=
  (isClosed_le continuous_snd.abs continuous_const).measurableSet

/-- An open neighbourhood that leaves room for a vertical derivative. -/
def region := {z : ℂ | 1/8 < |z.re| ∧
  9/100 < (|z.re|-1/8)^2 - z.im^2 ∧ ‖z‖ < 15/8}

theorem open_region : IsOpen region := by
  have hc : Continuous (fun z : ℂ => (|z.re|-1/8)^2 - z.im^2) := by fun_prop
  unfold region
  exact (isOpen_lt (continuous_const (y := (1/8:ℝ))) Complex.continuous_re.abs).inter
    ((isOpen_lt (continuous_const (y := (9/100:ℝ))) hc).inter (isOpen_lt (show Continuous (fun z : ℂ => ‖z‖) by fun_prop) (continuous_const (y := (15/8:ℝ)))))

variable {z : ℂ} {p : Point} {α t ξ r u : ℝ}

theorem separated (hz : z ∈ region) (hp : p ∈ slab) :
    9/100 ≤ ((z - (p.2:ℂ))^2).re ∧ ‖z - (p.2:ℂ)‖ ≤ 2 := by
  change |p.2| ≤ 1/8 at hp
  have hd : |z.re| - 1/8 ≤ |z.re-p.2| := by
    linarith [abs_sub_abs_le_abs_sub z.re p.2]
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr hz.1.le) hd 2
  rw [sq_abs] at hs
  constructor
  · simp only [pow_two,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,
      Complex.sub_im,Complex.ofReal_im,sub_zero]
    nlinarith only [hs,hz.2.1]
  · refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith [hz.2.2]

theorem region_of_ball {R : ℝ} (hz : z ∈ closedBall (u:ℂ) R)
    (h : 1/8 < |u|-R) (h' : 9/100 < (|u|-R-1/8)^2 - R^2)
    (hu : |u| + R < 15/8) : z ∈ region := by
  have hnorm := mem_closedBall_iff_norm.mp hz
  have hr := (Complex.abs_re_le_norm _).trans hnorm
  have hi := (Complex.abs_im_le_norm _).trans hnorm
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero] at hr hi
  have hl : |u|-R ≤ |z.re| := by
    rw [abs_sub_comm] at hr
    linarith [abs_sub_abs_le_abs_sub u z.re]
  refine ⟨h.trans_le hl,h'.trans_le (sub_le_sub ?_ ?_),?_⟩
  · exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z.im) hi 2
  · have hn := norm_add_le (z-u) (u:ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at hn
    linarith

theorem disc_region (hu : |u| = 1) (hz : z ∈ closedBall (u:ℂ) (3/10)) :
    z ∈ region :=
  region_of_ball hz (by rw [hu]; norm_num) (by rw [hu]; norm_num) (by rw [hu]; norm_num)

theorem band_region (hu : |u| ∈ Icc (1/2:ℝ) (3/2))
    (hz : z ∈ closedBall (u:ℂ) (1/20)) : z ∈ region := by
  apply region_of_ball hz (by linarith [hu.1]) _ (by linarith [hu.2])
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2-1/20-1/8)
    (show (1/2:ℝ)-1/20-1/8 ≤ |u|-1/20-1/8 by linarith [hu.1]) 2
  linarith

/-- The τ-integral left after extracting horizontal exponential decay. -/
def major (α r t : ℝ) := t^((α-3)/2) * exp (-(r/t))

def cost (α : ℝ) := 8^((1-α)/2) * Gamma ((1-α)/2)

def envelope (α ξ : ℝ) := cost α * |ξ|^(α-1) * exp (-|ξ|/8)

theorem major_integrable (ha : α < 1) (hr : 0 < r) :
    IntegrableOn (major α r) (Ioi 0) := by
  have h := (HeatKernel.inverted_laplace (show 0 < (1-α)/2 by linarith) hr).1
  rw [show -((1-α)/2)-1 = (α-3)/2 by ring] at h
  exact h

theorem major_mass (ha : α < 1) (hk : ξ ≠ 0) :
    (∫ t in Ioi 0, major α (ξ^2/8) t) = cost α * |ξ|^(α-1) := by
  have h := (HeatKernel.inverted_laplace (show 0 < (1-α)/2 by linarith)
    (show 0 < ξ^2/8 by positivity)).2
  rw [show -((1-α)/2)-1 = (α-3)/2 by ring] at h
  refine h.trans ?_
  rw [cost,Real.div_rpow (by positivity) (by positivity),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 8),
    div_inv_eq_mul,← sq_abs ξ,← Real.rpow_natCast_mul (abs_nonneg _),Nat.cast_ofNat,
    show (2:ℝ)*-((1-α)/2) = α-1 by ring]
  ring

/-- Product integration in τ and the source point. -/
def measure : Measure (ℝ × Point) :=
  (volume.restrict (Ioi 0)).prod (volume.restrict slab)

theorem ae_pos : ∀ᵐ w ∂measure, 0 < w.1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)

theorem ae_slab : ∀ᵐ w ∂measure, w.2 ∈ slab :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurable_slab)

def phase (ξ : ℝ) (z : ℂ) (w : ℝ × Point) : ℂ :=
  -((ξ^2/(4*w.1) : ℝ) : ℂ) - w.1 * (z - w.2.2)^2 - (ξ * w.2.1 : ℝ) * Complex.I

def kernel (α ξ : ℝ) (z : ℂ) (w : ℝ × Point) : ℂ :=
  (w.1 ^ ((α-3)/2) : ℝ) • Complex.exp (phase ξ z w)

theorem phase_bound (ξ : ℝ) (hz : z ∈ region) (hp : p ∈ slab) (ht : 0 < t) :
    (phase ξ z (t,p)).re ≤ -(ξ^2/8/t) + -|ξ|/8 + -(t/20) := by
  simp only [phase,Complex.sub_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im, zero_mul,mul_zero,
    Complex.ofReal_im,sub_zero]
  have hs := mul_le_mul_of_nonneg_left (separated hz hp).1 ht.le
  have h : |ξ|/8 ≤ ξ^2/8/t + t/32 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ ht]
    have hsq := sq_nonneg (|ξ|-t/2)
    nlinarith [sq_abs ξ]
  rw [show ξ^2/(4*t) = 2*(ξ^2/8/t) by field_simp; ring]
  linarith

theorem kernel_bound (α ξ : ℝ) (hz : z ∈ region) (hp : p ∈ slab) (ht : 0 < t) :
    ‖kernel α ξ z (t,p)‖ ≤ major α (ξ^2/8) t * exp (-|ξ|/8) * exp (-(t/20)) := by
  rw [kernel,norm_smul,Complex.norm_exp,Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  have h := Real.exp_le_exp.mpr (phase_bound ξ hz hp ht)
  rw [Real.exp_add,Real.exp_add] at h
  exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht.le ((α-3)/2))).trans_eq
    (by unfold major; ring)

def sample (α ξ : ℝ) (θ : Source) (z : ℂ) (w : ℝ × Point) : ℂ :=
  θ w.2 • kernel α ξ z w

def density (α ξ : ℝ) (θ : Source) (z : ℂ) := ∫ w, sample α ξ θ z w ∂measure

def weight (α ξ : ℝ) (θ : Source) (w : ℝ × Point) :=
  major α (ξ^2/8) w.1 * exp (-|ξ|/8) * ‖θ w.2‖

theorem sample_measurable (α ξ : ℝ) (θ : Source) (z : ℂ) :
    Measurable (sample α ξ θ z) := by
  have h := (Lp.stronglyMeasurable θ).measurable
  unfold sample kernel phase
  fun_prop

theorem sample_bound (α ξ : ℝ) (θ : Source) (hz : z ∈ region) :
    ∀ᵐ w ∂measure, ‖sample α ξ θ z w‖ ≤ weight α ξ θ w := by
  filter_upwards [ae_pos,ae_slab] with w ht hp
  have h := kernel_bound α ξ hz hp ht
  rw [sample,norm_smul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h1 : exp (-(w.1/20)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact h.trans (mul_le_of_le_one_right (le_of_mul_le_mul_right
    (by simpa only [zero_mul] using (norm_nonneg _).trans h) (exp_pos _)) h1)

theorem weight_integrable (ha : α < 1) (hk : ξ ≠ 0) (θ : Source) :
    Integrable (weight α ξ θ) measure :=
  ((major_integrable ha (show 0 < ξ^2/8 by positivity)).mul_const _).mul_prod
    (memLp_one_iff_integrable.mp (Lp.memLp θ)).norm.integrableOn

theorem weight_mass (ha : α < 1) (hk : ξ ≠ 0) (θ : Source) :
    (∫ w, weight α ξ θ w ∂measure) ≤ envelope α ξ * ‖θ‖ := by
  unfold weight measure envelope
  rw [integral_prod_mul (fun t => major α (ξ^2/8) t * exp (-|ξ|/8)) (fun p => ‖θ p‖),
    integral_mul_const,major_mass ha hk,L1.norm_eq_integral_norm]
  have hs : 0 < (1-α)/2 := by linarith
  refine mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (memLp_one_iff_integrable.mp (Lp.memLp θ)).norm
      (ae_of_all _ (fun _ => norm_nonneg _))) ?_
  unfold cost
  positivity

theorem sample_integrable (ha : α < 1) (hk : ξ ≠ 0) (θ : Source) (hz : z ∈ region) :
    Integrable (sample α ξ θ z) measure :=
  (weight_integrable ha hk θ).mono' (sample_measurable _ _ _ _).aestronglyMeasurable
    (sample_bound α ξ θ hz)

theorem density_bound (ha : α < 1) (hk : ξ ≠ 0) (θ : Source) (hz : z ∈ region) :
    ‖density α ξ θ z‖ ≤ envelope α ξ * ‖θ‖ :=
  (norm_integral_le_of_norm_le (weight_integrable ha hk θ) (sample_bound α ξ θ hz)).trans
    (weight_mass ha hk θ)

/-- The L¹ distance of two sources pays for the entire difference,
uniformly on the complex region. -/
theorem density_sub (ha : α < 1) (hk : ξ ≠ 0) (θ ψ : Source) (hz : z ∈ region) :
    density α ξ θ z - density α ξ ψ z = density α ξ (θ-ψ) z := by
  unfold density
  rw [← integral_sub (sample_integrable ha hk θ hz) (sample_integrable ha hk ψ hz)]
  apply integral_congr_ae
  have he : ∀ᵐ w ∂measure, (θ-ψ) w.2 = θ w.2 - ψ w.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (Lp.coeFn_sub θ ψ))
  filter_upwards [he] with w hw
  rw [sample,sample,sample,hw,sub_smul]

theorem difference_bound (ha : α < 1) (hk : ξ ≠ 0) (θ ψ : Source) (hz : z ∈ region) :
    ‖density α ξ θ z - density α ξ ψ z‖ ≤ cost α * |ξ|^(α-1) * exp (-|ξ|/8) * ‖θ-ψ‖ := by
  rw [density_sub ha hk θ ψ hz]
  exact density_bound ha hk _ hz

theorem envelope_continuousAt (α : ℝ) (hk : ξ ≠ 0) : ContinuousAt (envelope α) ξ := by
  have h := (abs_pos.mpr hk).ne'
  exact (continuousAt_const.mul
    (continuousAt_id.abs.rpow_const (.inl h))).mul
      ((continuousAt_id.abs.neg.div_const (8:ℝ)).rexp)

theorem local_bound (α : ℝ) (hk : r ≤ ξ^2/8) (θ : Source) (hz : z ∈ region) :
    ∀ᵐ w ∂measure, ‖sample α ξ θ z w‖ ≤ major α r w.1 * ‖θ w.2‖ := by
  filter_upwards [sample_bound α ξ θ hz,ae_pos] with w hw ht
  refine hw.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  unfold major
  apply le_trans (mul_le_of_le_one_right (by positivity) (show exp (-|ξ|/8) ≤ 1 by
    rw [Real.exp_le_one_iff]; linarith [abs_nonneg ξ]))
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hk ht.le))) (by positivity)

section Continuity
variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {x : X}
    {k : X → ℝ} {y : X → ℂ} {q : X → Source}

theorem fixed_continuousAt (ha : α < 1) (hk : ContinuousAt k x) (hy : ContinuousAt y x)
    (h₀ : k x ≠ 0) (hz : y x ∈ region) (θ : Source) :
    ContinuousAt (fun s => density α (k s) θ (y s)) x := by
  let r := k x ^ 2 / 16
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < k x ^ 2 / 8 := by unfold r; linarith [sq_pos_of_ne_zero h₀]
  have he : ∀ᶠ u in 𝓝 x, r < k u ^ 2 / 8 :=
    ((hk.pow 2).div_const (8:ℝ)).eventually (lt_mem_nhds hr')
  have hy' : ∀ᶠ u in 𝓝 x, y u ∈ region := hy.eventually (open_region.mem_nhds hz)
  change Tendsto (fun s => ∫ w, sample α (k s) θ (y s) w ∂measure) (𝓝 x)
    (𝓝 (∫ w, sample α (k x) θ (y x) w ∂measure))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun w => major α r w.1 * ‖θ w.2‖)
  · exact Eventually.of_forall fun _ => (sample_measurable _ _ _ _).aestronglyMeasurable
  · filter_upwards [he,hy'] with u hu hu' using local_bound α hu.le θ hu'
  · exact (major_integrable ha hr).mul_prod
      (memLp_one_iff_integrable.mp (Lp.memLp θ)).norm.integrableOn
  · refine ae_of_all _ fun w => ?_
    change ContinuousAt (fun u => sample α (k u) θ (y u) w) x
    have hc : ContinuousAt (fun u => phase (k u) (y u) w) x := by
      have h₁ := (Complex.continuous_ofReal.continuousAt.comp
        ((hk.pow 2).div_const (4*w.1))).neg
      have h₂ := continuousAt_const (y := (w.1 : ℂ)) |>.mul
        ((hy.sub (continuousAt_const (y := (w.2.2 : ℂ)))).pow 2)
      have h₃ := (Complex.continuous_ofReal.continuousAt.comp
        (hk.mul (continuousAt_const (y := w.2.1)))).mul (continuousAt_const (y := Complex.I))
      exact (h₁.sub h₂).sub h₃
    exact (continuousAt_const (y := θ w.2)).smul ((continuousAt_const (y := (w.1 ^ ((α-3)/2):ℝ))).smul
      (Complex.continuous_exp.continuousAt.comp hc))

theorem joint_continuousAt (ha : α < 1) (hk : ContinuousAt k x) (hy : ContinuousAt y x)
    (hq : ContinuousAt q x) (h₀ : k x ≠ 0) (hz : y x ∈ region) :
    ContinuousAt (fun s => density α (k s) (q s) (y s)) x := by
  have hj := fixed_continuousAt ha hk hy h₀ hz (q x)
  have henv := (envelope_continuousAt α h₀).tendsto.comp hk.tendsto
  have hnorm := (hq.tendsto.sub (tendsto_const_nhds (x := q x))).norm
  have hb : Tendsto (fun s => envelope α (k s) * ‖q s - q x‖) (𝓝 x) (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self,norm_zero,mul_zero] using henv.mul hnorm
  have hdiff : Tendsto
      (fun s => density α (k s) (q s) (y s) - density α (k s) (q x) (y s)) (𝓝 x) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [hk.eventually (isOpen_ne.mem_nhds h₀),hy.eventually (open_region.mem_nhds hz)]
      with s hs hs' using difference_bound ha hs (q s) (q x) hs'
  unfold ContinuousAt
  simpa only [sub_add_cancel,zero_add] using hdiff.add hj.tendsto

end Continuity

def vertical (α ξ : ℝ) (θ : Source) (z : ℂ) (w : ℝ × Point) : ℂ :=
  sample α ξ θ z w * (-2 * w.1 * (z - w.2.2))

theorem sample_deriv (α ξ : ℝ) (θ : Source) (z : ℂ) (w : ℝ × Point) :
    HasDerivAt (fun y => sample α ξ θ y w) (vertical α ξ θ z w) z := by
  have hp : HasDerivAt (fun y => phase ξ y w) (-2 * w.1 * (z - w.2.2)) z := by
    refine (((((hasDerivAt_id' z).sub_const (w.2.2 : ℂ)).pow 2).const_mul (w.1 : ℂ)
      |>.const_sub (-((ξ^2/(4*w.1) : ℝ) : ℂ))).sub_const ((ξ*w.2.1:ℝ)*Complex.I)).congr_deriv ?_
    norm_num
    ring
  simp only [vertical,sample,kernel,Complex.real_smul]
  refine ((hp.cexp.const_mul ((w.1 ^ ((α-3)/2) : ℝ) : ℂ)).const_mul (θ w.2 : ℂ)).congr_deriv ?_
  ring

theorem vertical_bound (α ξ : ℝ) (θ : Source) :
    ∀ᵐ w ∂measure, ∀ z ∈ region, ‖vertical α ξ θ z w‖ ≤ 80 * weight α ξ θ w := by
  filter_upwards [ae_pos,ae_slab] with w ht hp
  intro z hz
  have h := kernel_bound α ξ hz hp ht
  have hmajor : 0 ≤ major α (ξ^2/8) w.1 * exp (-|ξ|/8) := by unfold major; positivity
  have h2 := (separated hz hp).2
  have he : exp (-(w.1/20)) * w.1 ≤ 20 := by
    rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
    linarith [Real.add_one_le_exp (w.1/20)]
  rw [vertical,norm_mul,sample,norm_smul,norm_mul,norm_mul,norm_neg,Complex.norm_two,
    Complex.norm_real,Real.norm_of_nonneg ht.le]
  calc
    _ ≤ ‖θ w.2‖ * (major α (ξ^2/8) w.1 * exp (-|ξ|/8) * exp (-(w.1/20))) *
        (2*w.1*2) := by gcongr
    _ = (4 * (major α (ξ^2/8) w.1 * exp (-|ξ|/8)) * ‖θ w.2‖) *
        (exp (-(w.1/20)) * w.1) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by unfold weight; ring)

theorem derivative (ha : α < 1) (hk : ξ ≠ 0) (θ : Source) (hz : z ∈ region) :
    HasDerivAt (density α ξ θ) (∫ w, vertical α ξ θ z w ∂measure) z := by
  have hm : Measurable (vertical α ξ θ z) := by
    have h := sample_measurable α ξ θ z
    unfold vertical
    fun_prop
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := sample α ξ θ) (F' := vertical α ξ θ)
    (open_region.mem_nhds hz)
    (Eventually.of_forall fun _ => (sample_measurable _ _ _ _).aestronglyMeasurable)
    (sample_integrable ha hk θ hz) hm.aestronglyMeasurable
    (vertical_bound α ξ θ) ((weight_integrable ha hk θ).const_mul 80)
    (ae_of_all _ fun w z _ => sample_deriv _ _ _ z w)).2

theorem holomorphic (ha : α < 1) (hk : ξ ≠ 0) (θ : Source) :
    DifferentiableOn ℂ (density α ξ θ) region :=
  fun _ hz => (derivative ha hk θ hz).differentiableAt.differentiableWithinAt

def centres : Set ℂ :=
  closedBall 1 (1/4) ∪ closedBall (-1) (1/4) ∪
    (Complex.ofReal '' {u : ℝ | |u| ∈ Icc (1/2:ℝ) (3/2)})

theorem closedBall_region (hz : z ∈ centres) : closedBall z (1/20) ⊆ region := by
  intro w hw
  rcases hz with (hz | hz) | ⟨u,hu,rfl⟩
  · apply disc_region (show |(1:ℝ)| = 1 by norm_num)
    rw [Complex.ofReal_one,mem_closedBall]
    linarith [dist_triangle w z 1,mem_closedBall.mp hw,mem_closedBall.mp hz]
  · apply disc_region (show |(-1:ℝ)| = 1 by norm_num)
    rw [Complex.ofReal_neg,Complex.ofReal_one,mem_closedBall]
    linarith [dist_triangle w z (-1),mem_closedBall.mp hw,mem_closedBall.mp hz]
  · exact band_region hu hw

theorem centres_compact : IsCompact centres := by
  apply ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)).union
  apply IsCompact.image _ Complex.continuous_ofReal
  refine (show IsCompact (Icc (-(3/2:ℝ)) (3/2)) from isCompact_Icc).of_isClosed_subset (isClosed_Icc.preimage continuous_abs) ?_
  exact fun _ hx => abs_le.mp hx.2

instance : CompactSpace centres := isCompact_iff_compactSpace.mp centres_compact

instance : Nonempty centres :=
  ⟨⟨1,Or.inl (Or.inl (mem_closedBall_self (by norm_num)))⟩⟩

theorem vertical_jets (n : ℕ) (ha : α < 1) (hk : ξ ≠ 0) (θ : Source) (hz : z ∈ centres) :
    ‖iteratedDeriv n (density α ξ θ) z‖ ≤
      (n.factorial * (20:ℝ)^n * cost α * ‖θ‖) * |ξ|^(α-1) * exp (-|ξ|/8) := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0:ℝ) < 1/20)
    ((holomorphic ha hk θ).diffContOnCl_ball (closedBall_region hz))
    (fun _ hw => density_bound ha hk θ (closedBall_region hz (sphere_subset_closedBall hw)))
  refine h.trans_eq ?_
  rw [div_pow,one_pow,div_div_eq_mul_div,div_one]
  unfold envelope
  ring

/-- Joint continuity of all vertical derivatives. Apply Cauchy's
estimate to the *difference* on two translated discs and curry the
continuous family on the common closed disc. -/
theorem continuous_jets_of_ball {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {k : X → ℝ} {y : X → ℂ} {q : X → Source}
    (n : ℕ) (ha : α < 1) (hk : Continuous k) (hy : Continuous y) (hq : Continuous q)
    (h₀ : ∀ x, k x ≠ 0) {R : ℝ} (hr : 0 < R) (hz : ∀ x, closedBall (y x) R ⊆ region) :
    Continuous (fun x => iteratedDeriv n (density α (k x) (q x)) (y x)) := by
  let K := closedBall (0:ℂ) R
  have hm (x : X) (z : ℂ) (h : z ∈ K) : z + y x ∈ region := by
    apply hz x
    rw [mem_closedBall_iff_norm,add_sub_cancel_right]
    exact mem_closedBall_zero_iff.mp h
  let D := fun x z => density α (k x) (q x) (z + y x)
  have hd (x : X) : DifferentiableOn ℂ (D x) K := by
    intro z h
    exact ((derivative ha (h₀ x) (q x) (hm x z h)).comp z
      ((hasDerivAt_id' _).add_const (y x))).differentiableAt.differentiableWithinAt
  have hc : Continuous fun z : X × K => D z.1 z.2 := by
    rw [continuous_iff_continuousAt]
    intro w
    exact joint_continuousAt (k := fun z : X × K => k z.1)
      (y := fun z => z.2.val + y z.1) (q := fun z => q z.1) ha
      (hk.comp continuous_fst).continuousAt
      (continuous_snd.subtypeVal.add (hy.comp continuous_fst)).continuousAt
      (hq.comp continuous_fst).continuousAt (h₀ _) (hm _ _ w.2.property)
  let L := (⟨_,hc⟩ : C(X × K,ℂ)).curry
  have hdif (x : X) : ContDiffAt ℂ n (D x) 0 :=
    ((hd x).analyticAt (closedBall_mem_nhds _ hr)).contDiffAt
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have hlim := (((L.continuous.tendsto x).sub (tendsto_const_nhds (x := L x))).norm.const_mul
    (n.factorial:ℝ)).div_const (R^n)
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun s => n.factorial * ‖L s - L x‖ / R^n) ?_ ?_
  · intro s
    have hb (z : ℂ) (h : z ∈ sphere (0:ℂ) R) : ‖(D s - D x) z‖ ≤ ‖L s - L x‖ :=
      (L s - L x).norm_coe_le_norm ⟨z,sphere_subset_closedBall h⟩
    have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
      (((hd s).sub (hd x)).diffContOnCl_ball (Subset.rfl : K ⊆ K)) hb
    rw [iteratedDeriv_sub (hdif s) (hdif x)] at he
    simp only [D,iteratedDeriv_comp_add_const,zero_add] at he
    rw [dist_eq_norm]
    exact he
  · simpa only [sub_self,norm_zero,mul_zero,zero_div] using hlim

theorem continuous_jets {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {k : X → ℝ} {y : X → ℂ} {q : X → Source}
    (n : ℕ) (ha : α < 1) (hk : Continuous k) (hy : Continuous y) (hq : Continuous q)
    (h₀ : ∀ x, k x ≠ 0) (hz : ∀ x, y x ∈ centres) :
    Continuous (fun x => iteratedDeriv n (density α (k x) (q x)) (y x)) := by
  exact continuous_jets_of_ball n ha hk hy hq h₀ (by norm_num : (0:ℝ) < 1/20)
    (fun s => closedBall_region (hz s))

def box (R : ℝ) := Icc (-(2*R)) (2*R) ×ˢ Icc (-(1/8:ℝ)) (1/8)

theorem box_mass {R : ℝ} (hR : 0 ≤ R) : volume.real (box R) = R := by
  rw [box, Measure.volume_eq_prod,measureReal_def,Measure.prod_prod,
    ENNReal.toReal_mul,← measureReal_def,← measureReal_def,
    Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- The area factor is R_b because the containing slab has height 1/4. -/
theorem source_mass {R A : ℝ} (hR : 0 ≤ R) (θ : Source)
    (hs : ∀ᵐ p ∂volume, θ p ≠ 0 → p ∈ box R) (hb : ∀ᵐ p ∂volume, |θ p| ≤ A) :
    ‖θ‖ ≤ R*A := by
  have hc : IsCompact (box R) := isCompact_Icc.prod isCompact_Icc
  have hi : Integrable ((box R).indicator (fun _ => A)) :=
    (integrableOn_const hc.measure_ne_top).integrable_indicator hc.measurableSet
  rw [L1.norm_eq_integral_norm]
  refine (integral_mono_ae (memLp_one_iff_integrable.mp (Lp.memLp θ)).norm hi ?_).trans_eq ?_
  · filter_upwards [hs,hb] with p hp hp'
    by_cases h : p ∈ box R
    · rwa [indicator_of_mem h,Real.norm_eq_abs]
    · rw [indicator_of_notMem h,not_ne_iff.mp (mt hp h),norm_zero]
  · rw [integral_indicator_const _ hc.measurableSet,box_mass hR,smul_eq_mul]

theorem iterated_difference (n : ℕ) (ha : α < 1) (hk : ξ ≠ 0) (θ ψ : Source)
    (hz : z ∈ centres) :
    ‖iteratedDeriv n (density α ξ θ) z - iteratedDeriv n (density α ξ ψ) z‖ ≤
      (n.factorial * (20:ℝ)^n * cost α * ‖θ-ψ‖) * |ξ|^(α-1) * exp (-|ξ|/8) := by
  have hr := open_region.mem_nhds (closedBall_region hz (mem_closedBall_self (by norm_num)))
  have h₁ := (holomorphic ha hk θ).analyticAt hr
  have h₂ := (holomorphic ha hk ψ).analyticAt hr
  have he : density α ξ θ - density α ξ ψ =ᶠ[𝓝 z] density α ξ (θ-ψ) := by
    filter_upwards [hr] with y hy using density_sub ha hk θ ψ hy
  rw [← iteratedDeriv_sub h₁.contDiffAt h₂.contDiffAt, he.iteratedDeriv_eq]
  exact vertical_jets n ha hk _ hz

open ClockCoefficients

def jetCost (n : ℕ) (α κ M : ℝ) := |κ| * (n.factorial * (20:ℝ)^n * cost α * M)

theorem jet_bound (n : ℕ) (ha : α < 1) (hk : ξ ≠ 0) (κ : ℝ)
    {θ : Source} {M : ℝ} (hM : ‖θ‖ ≤ M) (hz : z ∈ centres) :
    ‖κ • iteratedDeriv n (density α ξ θ) z‖ ≤
      jetCost n α κ M * |ξ|^(α-1) * exp (-|ξ|/8) := by
  have hs : 0 < (1-α)/2 := by linarith
  have hc : 0 ≤ cost α := by unfold cost; positivity
  rw [norm_smul,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (vertical_jets n ha hk θ hz) (abs_nonneg κ)).trans
  rw [← mul_assoc,← mul_assoc,jetCost]
  gcongr

/-- Every derivative of the Gaussian density gives a concrete rough
field for the frequency and clock comparison. Here κ is the fixed
Fourier normalization and M the common L¹ bound from (H4). -/
def input {X I : Type*} [TopologicalSpace X] [TopologicalSpace I]
    [FirstCountableTopology X] [FirstCountableTopology I]
    (n : ℕ) (ha : α < 1) (κ : ℝ) {θ : X × I → Source} (hθ : Continuous θ)
    {M : ℝ} (hm : 0 ≤ M) (hM : ∀ x, ‖θ x‖ ≤ M) :
    Input X I centres α 0 0 (jetCost n α κ M) where
  F _ _ _ := 0
  G x y k := κ • iteratedDeriv n (density α k (θ x)) y
  jointF := continuous_const
  jointG := (continuous_const (y := κ)).smul (continuous_jets (X := (X × I) × centres × NZ) n ha
    continuous_snd.snd.subtypeVal continuous_snd.fst.subtypeVal
    (hθ.comp continuous_fst) (fun z => z.2.2.property) (fun z => z.2.1.property))
  cutoff_nonneg := le_rfl
  cutoff := by norm_num
  support _ _ _ _ := rfl
  first _ _ _ := by simp
  second x y _ hk := jet_bound n ha hk κ (hM x) y.property
  nonneg := by
    have hs : 0 < (1-α)/2 := by linarith
    unfold jetCost cost
    positivity

section Synthesis

/-- The Fourier density with respect to dξ. The factor (4π)⁻¹/² comes
from the normalized transform of the horizontal Gaussian. -/
def normalization (α : ℝ) := HeatKernel.coefficient α / (√(4*π) * Gamma (α/2))

def oscillatory (α : ℝ) (θ : Source) (X Y : ℝ) (ξ : ℝ) (w : ℝ × Point) : ℂ :=
  Complex.exp ((ξ*X:ℝ)*Complex.I) * sample α ξ θ Y w

variable {X Y : ℝ}

instance : SFinite measure := by unfold measure; infer_instance

theorem envelope_integrable (hα : 0 < α) : Integrable (envelope α) := by
  have h : envelope α = fun k => cost α * TimeWeight.tail α 4 k := by
    funext k
    rw [envelope,TimeWeight.tail,show -|k|/8 = -(4/32*|k|) by ring]
    ring
  rw [h]
  exact (TimeWeight.tail_integrable hα (by norm_num)).const_mul _

/-- Absolute integrability for the joint ξ, τ, X', Y' integral. -/
theorem joint_integrable (hα : 0 < α) (ha : α < 1)
    (θ : Source) (X : ℝ) (hz : (Y:ℂ) ∈ region) :
    Integrable (Function.uncurry (oscillatory α θ X Y)) (volume.prod measure) := by
  have hm : Measurable (Function.uncurry (oscillatory α θ X Y)) := by
    have h := (Lp.stronglyMeasurable θ).measurable
    unfold Function.uncurry oscillatory sample kernel phase
    fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [Measure.ae_ne volume (0:ℝ)] with k hk
    exact (sample_integrable ha hk θ hz).const_mul (Complex.exp ((k*X:ℝ)*Complex.I))
  · have he := envelope_integrable hα
    refine (he.mul_const ‖θ‖).mono'
      hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with k hk
    refine le_trans ?_ (weight_mass ha hk θ)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    apply integral_mono_ae _ (weight_integrable ha hk θ)
    · filter_upwards [sample_bound α k θ hz] with w hw
      simp only [Function.uncurry,oscillatory,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
      exact hw
    · exact ((sample_integrable ha hk θ hz).const_mul
        (Complex.exp ((k*X:ℝ)*Complex.I))).norm

theorem horizontal_gaussian (α : ℝ) (θ : Source) (X Y : ℝ) (p : Point) (ht : 0 < t) :
    (∫ ξ : ℝ, oscillatory α θ X Y ξ (t,p)) =
      ((θ p * √(4*π) * (t ^ (α/2 - 1) *
        exp (-(Kernel.radius ((X,Y)-p)^2 * t))) : ℝ) : ℂ) := by
  let C := θ p * t^((α-3)/2) * exp (-(t*(Y-p.2)^2))
  have split (ξ : ℝ) :
      oscillatory α θ X Y ξ (t,p) =
        (C : ℂ) * (Complex.exp (Complex.I * (X-p.1:ℝ) * ξ) *
          (exp (-(ξ^2)/(4*t)) : ℂ)) := by
    simp only [C,oscillatory,sample,kernel,Complex.real_smul,
      Complex.ofReal_mul,Complex.ofReal_exp]
    rw [show Complex.exp ((ξ:ℂ) * X * Complex.I) *
        (↑(θ p) * ((↑(t^((α-3)/2):ℝ)) * Complex.exp (phase ξ Y (t,p)))) =
      ((↑(θ p) * (↑(t^((α-3)/2):ℝ))) *
       (Complex.exp ((ξ:ℂ) * X * Complex.I) * Complex.exp (phase ξ Y (t,p)))) by ring]
    simp only [phase, Complex.ofReal_mul]
    rw [mul_assoc _ (Complex.exp _),← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [split]
  rw [integral_const_mul,GaussianTail.integral_complex _ ht,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [HeatKernel.radius_sq]
  simp only [Prod.fst_sub,Prod.snd_sub]
  have he : exp (-(((X-p.1)^2+(Y-p.2)^2)*t)) =
      exp (-(t*(Y-p.2)^2)) * exp (-((X-p.1)^2)*t) := by
    rw [← Real.exp_add]; congr 1; ring
  have ht' : t^((α-3)/2) * √t = t^(α/2-1) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add ht]; congr 1; ring
  rw [he,← ht',Real.sqrt_mul (by positivity)]
  unfold C
  ring

theorem integrated_row (hα : 0 < α) (θ : Source) (X : ℝ) (hz : (Y:ℂ) ∈ region)
    (hp : p ∈ slab) :
    (normalization α : ℂ) *
      (∫ t in Ioi (0:ℝ), ∫ ξ, oscillatory α θ X Y ξ (t,p)) =
      ((HeatAnalytic.planePotential α ((X,Y)-p) * θ p : ℝ) : ℂ) := by
  have hne : (X,Y)-p ≠ 0 := by
    intro h
    have hy' : Y = p.2 := congrArg Prod.snd (sub_eq_zero.mp h)
    have hs := (separated hz hp).1
    rw [hy',sub_self] at hs
    norm_num at hs
  have hr := Kernel.radius_pos hne
  have he : (∫ t in Ioi (0:ℝ), ∫ ξ, oscillatory α θ X Y ξ (t,p)) =
      ∫ t in Ioi (0:ℝ), ((θ p * √(4*π) * (t ^ (α/2 - 1) *
        exp (-(Kernel.radius ((X,Y)-p)^2 * t))) : ℝ) : ℂ) := by
    exact setIntegral_congr_fun measurableSet_Ioi (fun _ ht => horizontal_gaussian _ _ _ _ _ ht)
  have hg := Gamma_pos_of_pos (show 0 < α/2 by positivity)
  rw [he,integral_complex_ofReal,integral_const_mul,(HeatKernel.laplace
    (show 0 < α/2 by positivity) (sq_pos_of_pos hr)).2,← Complex.ofReal_mul,Complex.ofReal_inj,
    ← Real.rpow_natCast_mul hr.le,Nat.cast_ofNat,show (2:ℝ)*-(α/2) = -α by ring,
    normalization,HeatAnalytic.planePotential]
  field_simp

/-- The complex synthesis is exactly the real convolution in (st:ext)(c).
The source support condition is only almost everywhere. No Fourier value
is prescribed for the unscaled kernel at ξ=0. -/
theorem synthesis (hα : 0 < α) (ha : α < 1) (θ : Source)
    (hs : ∀ᵐ p ∂volume, θ p ≠ 0 → p ∈ slab) (X : ℝ) (hz : (Y:ℂ) ∈ region) :
    StarProduct.synth volume (fun ξ => normalization α • density α ξ θ Y) X =
      ((∫ p, HeatAnalytic.planePotential α ((X,Y)-p) * θ p : ℝ) : ℂ) := by
  have hj := joint_integrable hα ha θ X hz
  have he (ξ : ℝ) :
      Complex.exp ((ξ*X : ℝ)*Complex.I) • (normalization α • density α ξ θ Y) =
      (normalization α : ℂ) * (∫ w, oscillatory α θ X Y ξ w ∂measure) := by
    rw [density,smul_eq_mul,Complex.real_smul]
    unfold oscillatory
    rw [integral_const_mul,mul_left_comm]
  unfold StarProduct.synth
  simp_rw [he]
  rw [integral_const_mul,integral_integral_swap hj]
  have hi := hj.integral_prod_right
  simp only [Function.uncurry] at hi
  unfold measure at hi ⊢
  rw [integral_prod_symm _ hi, ← integral_const_mul,← integral_complex_ofReal]
  have hsup : ∀ᵐ p ∂volume, p ∉ slab →
      ((HeatAnalytic.planePotential α ((X,Y)-p) * θ p : ℝ) : ℂ) = 0 := by
    filter_upwards [hs] with p hp
    intro hn
    rw [not_ne_iff.mp (mt hp hn),mul_zero,Complex.ofReal_zero]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hsup]
  exact setIntegral_congr_fun measurable_slab fun _ hp => integrated_row hα θ X hz hp


theorem density_integrable (hα : 0 < α) (ha : α < 1)
    (θ : Source) (hz : z ∈ region) :
    Integrable (fun ξ => normalization α • density α ξ θ z) := by
  have hm : ContinuousOn (fun ξ => density α ξ θ z) {k | k ≠ 0} :=
    fun _ hk => (joint_continuousAt ha continuousAt_id continuousAt_const
      continuousAt_const hk hz).continuousWithinAt
  have he := envelope_integrable hα
  have hi : Integrable (fun ξ => density α ξ θ z) := by
    refine (he.mul_const ‖θ‖).mono'
      (hm.stronglyMeasurable_of_countable_compl (by simp)).aestronglyMeasurable ?_
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with k hk using density_bound ha hk θ hz
  exact hi.smul (normalization α)

theorem convolution_integrable (hα : 0 < α) (ha : α < 1) (θ : Source)
    (hs : ∀ᵐ p ∂volume, θ p ≠ 0 → p ∈ slab) (X : ℝ) (hz : (Y:ℂ) ∈ region) :
    Integrable (fun p => HeatAnalytic.planePotential α ((X,Y)-p) * θ p) := by
  have hi := (joint_integrable hα ha θ X hz).integral_prod_right
  unfold measure at hi
  simp only [Function.uncurry] at hi
  have hs' := (hi.integral_prod_right.const_mul (normalization α : ℂ)).re
  refine (IntegrableOn.integrable_indicator hs' measurable_slab).congr ?_
  filter_upwards [hs] with p hp
  by_cases h : p ∈ slab
  · rw [indicator_of_mem h]
    change ((normalization α : ℂ) *
      (∫ t in Ioi (0:ℝ), ∫ ξ, oscillatory α θ X Y ξ (t,p))).re = _
    rw [integrated_row hα θ X hz h,Complex.ofReal_re]
  · rw [indicator_of_notMem h,not_ne_iff.mp (mt hp h),mul_zero]

end Synthesis

/-- The support and height requirements in (H4) that are used here.
No continuity of pointwise representatives is required. -/
structure Rough (R γ c₁ L : ℝ) (θ : Source) : Prop where
  size : ∀ᵐ p ∂volume, |θ p| ≤ exp (-(c₁*L))
  support : ∀ᵐ p ∂volume, θ p ≠ 0 → |p.1| ≤ 2*R ∧ |p.2| ≤ 2*γ

variable {R γ c₁ L : ℝ} {θ : Source}

theorem Rough.box_support (h : Rough R γ c₁ L θ) (hγ : γ ≤ 1/16) :
    ∀ᵐ p ∂volume, θ p ≠ 0 → p ∈ box R := by
  filter_upwards [h.support] with p hp
  intro hθ
  exact ⟨abs_le.mp (hp hθ).1,abs_le.mp ((hp hθ).2.trans (by linarith))⟩

theorem Rough.in_slab (h : Rough R γ c₁ L θ) (hγ : γ ≤ 1/16) :
    ∀ᵐ p ∂volume, θ p ≠ 0 → p ∈ slab := by
  filter_upwards [h.box_support hγ] with p hp
  exact fun hθ => abs_le.mpr (hp hθ).2

theorem Rough.mass (h : Rough R γ c₁ L θ) (hγ : γ ≤ 1/16) (hR : 0 ≤ R) :
    ‖θ‖ ≤ R * exp (-(c₁*L)) := source_mass hR θ (h.box_support hγ) h.size

/-- Specialization to a family of exterior sources at a fixed scale. -/
def roughInput {X I : Type*} [TopologicalSpace X] [TopologicalSpace I]
    [FirstCountableTopology X] [FirstCountableTopology I]
    (n : ℕ) (ha : α < 1) (hγ : γ ≤ 1/16) (hR : 0 ≤ R)
    {q : X × I → Source} (hq : Continuous q) (h : ∀ z, Rough R γ c₁ L (q z)) :
    Input X I centres α 0 0 (jetCost n α (normalization α) (R * exp (-(c₁*L)))) :=
  input n ha (normalization α) hq (by positivity) (fun x => (h x).mass hγ hR)

theorem rough_synthesis {X I : Type*} [TopologicalSpace X] [TopologicalSpace I]
    [FirstCountableTopology X] [FirstCountableTopology I]
    (hα : 0 < α) (ha : α < 1) (hγ : γ ≤ 1/16) (hR : 0 ≤ R)
    {q : X × I → Source} (hq : Continuous q) (h : ∀ z, Rough R γ c₁ L (q z))
    (x : X × I) (r : ℝ) {v : ℝ} (hv : |v| ∈ Icc (1/2:ℝ) (3/2)) :
    let y : centres := ⟨(v:ℂ),Or.inr ⟨v,hv,rfl⟩⟩
    StarProduct.synth volume ((roughInput 0 ha hγ hR hq h).G x y) r =
      ((∫ p, HeatAnalytic.planePotential α ((r,v)-p) * q x p : ℝ) : ℂ) := by
  exact synthesis hα ha (q x) ((h x).in_slab hγ) r
    (band_region hv (mem_closedBall_self (by norm_num)))

end Gsqg.ExteriorGaussian
