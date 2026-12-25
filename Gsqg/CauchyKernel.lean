module

public import Gsqg.Multilinear
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# Vertical holomorphy and derivative bounds for the gSQG potential

Section 3, Lemma 3.3(a) (`nl:ker`). The radius is Euclidean. All derivatives
in the final estimate are ordinary derivatives of a real-valued kernel.
-/

noncomputable section

open Metric Filter Set
open scoped Topology

namespace Gsqg.CauchyKernel

/-- The Euclidean radius at the centre of the vertical disc. -/
def radius (r v : ℝ) : ℝ := Real.sqrt (r^2 + v^2)

/-- The real kernel. -/
def potential (α c r v : ℝ) : ℝ := c * (r^2 + v^2) ^ (-α / 2)

/-- Extend the vertical coordinate to the complex plane using the principal power. -/
def extension (α c r : ℝ) (w : ℂ) : ℂ :=
  c * ((r : ℂ)^2 + w^2) ^ ((-α/2 : ℝ) : ℂ)

lemma radius_sq (r v : ℝ) : radius r v ^ 2 = r^2 + v^2 :=
  Real.sq_sqrt (by positivity)

lemma radius_pos {r v : ℝ} (hne : (r,v) ≠ (0,0)) : 0 < radius r v := by
  apply Real.sqrt_pos.mpr
  rcases eq_or_ne r 0 with hr|hr
  · have hv : v ≠ 0 := by intro hv; exact hne (Prod.ext hr hv)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr) (sq_nonneg _)

theorem extension_restrict (α c r v : ℝ) :
    extension α c r v = (potential α c r v : ℂ) := by
  rw [extension, potential, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity),
    Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]

/-- A direct estimate on the real part keeps the entire closed disc
inside the domain of the principal power. -/
theorem real_part_lower {r v : ℝ} {w : ℂ}
    (hw : w ∈ closedBall (v:ℂ) (radius r v / 4)) :
    (radius r v / 2)^2 ≤ ((r:ℂ)^2 + w^2).re := by
  have hw' := mem_closedBall_iff_norm.mp hw
  have hre := (Complex.abs_re_le_norm (w-v)).trans hw'
  have him := (Complex.abs_im_le_norm (w-v)).trans hw'
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hre him
  have hre₂ : (w.re - v)^2 ≤ (radius r v / 4)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hre 2
  have him₂ : w.im^2 ≤ (radius r v / 4)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) him 2
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  nlinarith [sq_nonneg (2 * w.re - v), radius_sq r v, sq_nonneg r, sq_nonneg v]

/-- An open complex neighbourhood of the closed disc on which the
extension is holomorphic. -/
theorem holomorphic {r v : ℝ} (α c : ℝ) (hne : (r,v) ≠ (0,0)) :
    ∃ U : Set ℂ, IsOpen U ∧ closedBall (v:ℂ) (radius r v / 4) ⊆ U ∧
      DifferentiableOn ℂ (extension α c r) U := by
  have hr := radius_pos hne
  refine ⟨{w | 0 < ((r:ℂ)^2 + w^2).re}, isOpen_lt continuous_const (by fun_prop), ?_, ?_⟩
  · intro w hw
    exact lt_of_lt_of_le (by positivity) (real_part_lower hw)
  · intro w hw
    have hp : DifferentiableAt ℂ (fun z : ℂ => (r:ℂ)^2 + z^2) w := by fun_prop
    exact ((hp.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).const_mul _).differentiableWithinAt

lemma quarter_power {α R : ℝ} (hα : α ≤ 1) (hR : 0 < R) :
    ((R / 2)^2) ^ (-α / 2) ≤ 2 * R ^ (-α) := by
  rw [← Real.rpow_natCast_mul (by positivity)]
  norm_num
  rw [show 2 * (-α/2) = -α by ring, Real.div_rpow hR.le (by norm_num),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hα).trans_eq (Real.rpow_one 2)

theorem extension_norm {r v α c : ℝ} (h₀ : 0 < α) (h₁ : α < 1)
    (hc : 0 ≤ c) (hne : (r,v) ≠ (0,0)) {w : ℂ}
    (hw : w ∈ closedBall (v:ℂ) (radius r v / 4)) :
    ‖extension α c r w‖ ≤ 2 * c * radius r v ^ (-α) := by
  have hr := radius_pos hne
  have hpow := Real.rpow_le_rpow_of_nonpos
    (by positivity : 0 < (radius r v / 2)^2)
    ((real_part_lower hw).trans (Complex.re_le_norm _))
    (by linarith : -α/2 ≤ 0)
  rw [extension, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, Complex.norm_cpow_real]
  exact (mul_le_mul_of_nonneg_left (hpow.trans (quarter_power h₁.le hr)) hc).trans_eq (by ring)

/-- For a holomorphic function, real vertical differentiation of its real
part agrees to every order with the real part of complex differentiation. -/
theorem iteratedDeriv_re {f : ℂ → ℂ} (n : ℕ) {x : ℝ} (hf : AnalyticAt ℂ f (x:ℂ)) :
    iteratedDeriv n (fun t : ℝ => (f t).re) x = (iteratedDeriv n f x).re := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hder : AnalyticAt ℂ (iteratedDeriv n f) (x:ℂ) := by
      clear ih
      induction n with
      | zero => simpa
      | succ n h => rw [iteratedDeriv_succ]; exact h.deriv
    have he : iteratedDeriv n (fun t : ℝ => (f t).re) =ᶠ[𝓝 x]
        fun t : ℝ => (iteratedDeriv n f t).re := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hf.eventually_analyticAt]
        with t ht using ih ht
    rw [he.deriv_eq]
    exact hder.differentiableAt.hasDerivAt.real_of_complex.deriv

/-- The Cauchy estimate in Lemma 3.3(a), including the zeroth derivative. -/
theorem vertical_bound {r v α c : ℝ} (n : ℕ) (h₀ : 0 < α) (h₁ : α < 1)
    (hc : 0 ≤ c) (hne : (r,v) ≠ (0,0)) :
    |iteratedDeriv n (potential α c r) v| ≤
      2 * c * n.factorial * 4^n * radius r v ^ (-α - (n:ℝ)) := by
  obtain ⟨U,hop,hmem,hdiff⟩ := holomorphic α c hne
  have hr := radius_pos hne
  have hR : 0 < radius r v / 4 := by positivity
  have ha := hdiff.analyticAt (hop.mem_nhds (hmem (mem_closedBall_self hR.le)))
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    (hdiff.diffContOnCl_ball hmem)
    (fun _ hw => extension_norm h₀ h₁ hc hne (sphere_subset_closedBall hw))
  have he : potential α c r = fun t : ℝ => (extension α c r t).re := by
    funext t; rw [extension_restrict, Complex.ofReal_re]
  rw [he, iteratedDeriv_re n ha]
  refine ((Complex.abs_re_le_norm _).trans h).trans_eq ?_
  rw [Real.rpow_sub hr, Real.rpow_natCast, div_pow]
  field_simp

lemma abs_first_le_radius (r v : ℝ) : |r| ≤ radius r v :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

lemma abs_second_le_radius (r v : ℝ) : |v| ≤ radius r v :=
  Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

lemma rpow_radius (r v β : ℝ) :
    (r^2 + v^2) ^ (β / 2) = radius r v ^ β := by
  rw [← radius_sq, ← Real.rpow_natCast_mul (by unfold radius; positivity)]
  norm_num
  rw [show 2 * (β / 2) = β by ring]

/-- The first derivative has two extra powers of radial decay on a
bounded vertical slab. The order-one Cauchy estimate alone loses one. -/
theorem potential_hasDerivAt {r v : ℝ} (α c : ℝ) (hne : (r,v) ≠ (0,0)) :
    HasDerivAt (potential α c r) (-α * c * v * radius r v ^ (-α-2)) v := by
  have hpos : 0 < r^2 + v^2 := by rw [← radius_sq]; exact sq_pos_of_pos (radius_pos hne)
  have ht := ((hasDerivAt_id' v).pow 2).const_add (r^2)
  have hd := (ht.rpow_const (p := -α/2) (Or.inl hpos.ne')).const_mul c
  convert! hd using 1
  rw [← rpow_radius]
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  rw [show (-α - 2)/2 = -α/2 - 1 by ring]
  ring

theorem derivative_far {r v α c : ℝ} (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hr : 4 ≤ |r|) (hv : |v| ≤ 3) :
    |deriv (potential α c r) v| ≤ 3 * c * |r| ^ (-α - 2) := by
  have hp : 0 < |r| := by linarith
  have hne : (r,v) ≠ (0,0) := by
    intro h
    have h' : r = 0 := congrArg Prod.fst h
    norm_num [h'] at hr
  have hle := Real.rpow_le_rpow_of_nonpos hp (abs_first_le_radius r v)
    (by linarith : -α - 2 ≤ 0)
  rw [(potential_hasDerivAt α c hne).deriv, abs_mul, abs_mul, abs_mul,
    abs_neg, abs_of_pos h₀, abs_of_nonneg hc,
    abs_of_nonneg (Real.rpow_nonneg (by unfold radius; positivity) _)]
  refine mul_le_mul ?_ hle (Real.rpow_nonneg (by unfold radius; positivity) _) (by positivity)
  calc
    _ ≤ 1 * c * 3 := by gcongr
    _ = _ := by ring

/-- Lemma 3.3(b) with absolute constant `2 c` for the differentiated
kernel. The order-one case uses its explicit formula. -/
theorem vertical_far {r v α c : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c) (hr : 4 ≤ |r|) (hv : |v| ≤ 3) :
    |iteratedDeriv n (potential α c r) v| ≤
      2 * c * n.factorial * 4^n * |r| ^ (-α - 2) := by
  rcases hn.eq_or_lt with he|ht
  · subst n
    rw [iteratedDeriv_one]
    refine (derivative_far h₀ h₁ hc hr hv).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    norm_num
    linarith
  have hp : 0 < |r| := by linarith
  have hne : (r,v) ≠ (0,0) := by
    intro h
    have h' : r = 0 := congrArg Prod.fst h
    norm_num [h'] at hr
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n from ht)
  refine (vertical_bound n h₀ h₁ hc hne).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (Real.rpow_le_rpow_of_nonpos hp (abs_first_le_radius r v) (by linarith : -α - (n:ℝ) ≤ 0)).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- The subtraction estimate at order zero in Lemma 3.3(b). -/
theorem difference_far {r v α c : ℝ} (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hr : 4 ≤ |r|) (hv : |v| ≤ 3) :
    |potential α c r v - potential α c r 0| ≤ 9 * c * |r| ^ (-α - 2) := by
  have hd : ∀ t ∈ Icc (-3 : ℝ) 3, DifferentiableAt ℝ (potential α c r) t := by
    intro t _
    apply (potential_hasDerivAt α c _).differentiableAt
    intro h
    have h' : r = 0 := congrArg Prod.fst h
    norm_num [h'] at hr
  have hb : ∀ t ∈ Icc (-3 : ℝ) 3, ‖deriv (potential α c r) t‖ ≤ 3 * c * |r| ^ (-α - 2) :=
    fun t ht => by rw [Real.norm_eq_abs]; exact derivative_far h₀ h₁ hc hr (abs_le.mpr ht)
  have ht := (convex_Icc (-3 : ℝ) 3).norm_image_sub_le_of_norm_deriv_le hd hb
    (by norm_num : (0 : ℝ) ∈ Icc (-3 : ℝ) 3) (abs_le.mp hv)
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at ht
  exact (ht.trans (mul_le_mul_of_nonneg_left hv (by positivity))).trans_eq (by ring)

/-- The product cutoff of §3.1. -/
def cutoff (ρ : ℝ → ℝ) (d α c r v : ℝ) : ℝ :=
  ρ (r/d) * ρ (v/d) * potential α c r v

variable {ρ : ℝ → ℝ} {r v d : ℝ}

/-- Lemma 3.3(c), reduction of the cutoff to the horizontal coordinate. -/
theorem cutoff_eq (α c r : ℝ) (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hd : 8 ≤ d) (hv : |v| ≤ 4) :
    cutoff ρ d α c r v = ρ (r/d) * potential α c r v := by
  have hd' : 0 < d := by linarith
  have h : |v / d| ≤ 1/2 := by
    rw [abs_div, abs_of_pos hd', div_le_iff₀ hd']; linarith
  rw [cutoff, hρ _ h, mul_one]

/-- The differentiated reduction used in Lemma 3.6. -/
theorem cutoff_deriv_eq (n : ℕ) (α c r : ℝ) (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hd : 8 ≤ d) (hv : |v| < 4) :
    iteratedDeriv n (cutoff ρ d α c r) v =
      ρ (r/d) * iteratedDeriv n (potential α c r) v := by
  have he : cutoff ρ d α c r =ᶠ[𝓝 v] fun t => ρ (r/d) * potential α c r t := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hv)]
      with t ht using cutoff_eq α c r hρ hd (le_of_lt ht)
  rw [he.iteratedDeriv_eq n, iteratedDeriv_const_mul_field]

open MeasureTheory

/-- Both primitives of Lemma 3.3(c) are genuine integrals, including on
the vertical line `r=0`. -/
theorem potential_integrable (r a b : ℝ) {α c : ℝ} (h₀ : 0 < α) (h₁ : α < 1)
    (hc : 0 ≤ c) : IntervalIntegrable (potential α c r) volume a b := by
  have hloc : LocallyIntegrable (potential α c r) volume := by
    refine locallyIntegrable_of_norm_le_rpow (α := α) (C := c)
      (by simp) (by simpa using h₁) ?_ (Measurable.aestronglyMeasurable (by unfold potential; fun_prop))
    filter_upwards [(Set.countable_singleton (0:ℝ)).ae_notMem volume] with t ht
    change t ≠ 0 at ht
    rw [potential, rpow_radius, norm_mul, Real.norm_of_nonneg hc, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by unfold radius; positivity) _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr ht) (abs_second_le_radius _ _) (by linarith)) hc
  rw [intervalIntegrable_iff']
  exact hloc.integrableOn_isCompact isCompact_uIcc

/-- The primitive factorization in Lemma 3.3(c), with both orientations
of the interval included. -/
theorem cutoff_primitive (r : ℝ) {α c : ℝ} (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hd : 8 ≤ d) (hv : |v| ≤ 4) :
    IntervalIntegrable (cutoff ρ d α c r) volume 0 v ∧
      (∫ t in (0:ℝ)..v, cutoff ρ d α c r t) = ρ (r/d) * ∫ t in (0:ℝ)..v, potential α c r t := by
  have he : EqOn (cutoff ρ d α c r) (fun t => ρ (r/d) * potential α c r t) (uIcc 0 v) :=
    fun _ ht => cutoff_eq α c r hρ hd (abs_le.mpr
      (uIcc_subset_Icc (by norm_num : (0 : ℝ) ∈ Icc (-4 : ℝ) 4) (abs_le.mp hv) ht))
  refine ⟨((potential_integrable r 0 v h₀ h₁ hc).const_mul (ρ (r/d))).congr (he.symm.mono uIoc_subset_uIcc), ?_⟩
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul]

/-- Every vertical derivative is differentiable off the singularity. -/
theorem potential_iterated_differentiable (α c : ℝ) (n : ℕ) (hne : (r,v) ≠ (0,0)) :
    DifferentiableAt ℝ (iteratedDeriv n (potential α c r)) v := by
  obtain ⟨U,hop,hmem,hdiff⟩ := holomorphic α c hne
  have hr := radius_pos hne
  have ha := hdiff.analyticAt (hop.mem_nhds (hmem (mem_closedBall_self (by positivity))))
  have hd : AnalyticAt ℂ (iteratedDeriv n (extension α c r)) (v:ℂ) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have he : potential α c r = fun t : ℝ => (extension α c r t).re := by
    funext t; rw [extension_restrict, Complex.ofReal_re]
  rw [he]
  apply hd.differentiableAt.hasDerivAt.real_of_complex.differentiableAt.congr_of_eventuallyEq
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually ha.eventually_analyticAt]
    with t ht using iteratedDeriv_re n ht

/-- Joint measurability of the vertical derivatives. Take limits of
measurable difference quotients off the origin and preserve the chosen
point value there. -/
theorem derivative_measurable (α c : ℝ) (n : ℕ) :
    Measurable (fun z : ℝ × ℝ => iteratedDeriv n (potential α c z.1) z.2) := by
  classical
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero, potential]
    fun_prop
  | succ n ih =>
    let F (h : ℝ) (z : ℝ × ℝ) :=
      if z = 0 then iteratedDeriv (n+1) (potential α c 0) 0
      else h⁻¹ • (iteratedDeriv n (potential α c z.1) (z.2 + h) -
        iteratedDeriv n (potential α c z.1) z.2)
    refine measurable_of_tendsto_metrizable' (f := F) (𝓝[≠] (0 : ℝ)) ?_ ?_
    · intro h
      have ht := ih.comp (f := fun z : ℝ × ℝ => (z.1, z.2 + h)) (by fun_prop)
      exact Measurable.ite (measurableSet_singleton _) measurable_const
        ((measurable_const (a := h⁻¹)).smul (ht.sub ih))
    · apply tendsto_pi_nhds.mpr
      intro z
      by_cases hz : z = 0
      · subst z
        simpa only [F, ite_true, Prod.fst_zero, Prod.snd_zero] using
          (tendsto_const_nhds (x := iteratedDeriv (n+1) (potential α c 0) 0)
            (f := 𝓝[≠] (0 : ℝ)))
      · simpa only [F, ite_eq_right hz, iteratedDeriv_succ] using
          (potential_iterated_differentiable α c n (r := z.1) (v := z.2) hz).hasDerivAt.tendsto_slope_zero

/-- In (3.19) use `χ r = ρ (r/d)` for the finite cutoff, or `χ r = 1`
for the full kernel. The derivative index is `m = n-1`. -/
def coefficient (m : ℕ) (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ)
    (y : ℝ) (z : ℝ × ℝ) : ℂ :=
  if z = 0 then 0 else
    -(q (y-z.2) * (↑(χ z.1 * iteratedDeriv m (potential α c z.1) z.2) : ℂ)) /
      ((m+1).factorial : ℂ)

theorem coefficient_continuous {q : ℝ → ℂ} (m : ℕ) (α c : ℝ) (χ : ℝ → ℝ)
    (hq : Continuous q) (z : ℝ × ℝ) :
    Continuous (fun y => coefficient m α c χ q y z) := by
  by_cases hz : z = 0
  · simp only [coefficient, ite_eq_left hz]; exact continuous_const
  · simp only [coefficient, ite_eq_right hz]
    fun_prop

theorem coefficient_measurable {q : ℝ → ℂ} (m : ℕ) (α c y : ℝ) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hq : Continuous q) :
    Measurable (coefficient m α c χ q y) := by
  have hd := derivative_measurable α c m
  have hm : Measurable (fun z : ℝ × ℝ =>
      χ z.1 * iteratedDeriv m (potential α c z.1) z.2) :=
    (hχ.comp measurable_fst).mul hd
  unfold coefficient
  apply Measurable.ite (measurableSet_singleton _) measurable_const
  exact ((hq.measurable.comp (f := fun z : ℝ × ℝ => y-z.2) (by fun_prop)).mul
    (Complex.measurable_ofReal.comp hm)).neg.div_const _

theorem norm_le_radius (z : ℝ × ℝ) : ‖z‖ ≤ radius z.1 z.2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_first_le_radius ..) (abs_second_le_radius ..)

/-- Discharge the kernel assumptions of the Fubini theorem from 3.3(a).
There is no residual dependence of `C = c Q` on the order or cutoff. -/
theorem coefficient_bound {q : ℝ → ℂ} (m : ℕ) {α c Q : ℝ} (y : ℝ)
    {χ : ℝ → ℝ} {E : Set ℝ} (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0) :
    Multilinear.KernelBound (m+1) α (c*Q) y E (coefficient m α c χ q y) := by
  have hQ := (norm_nonneg _).trans (hqb 0)
  refine ⟨mul_nonneg hc hQ, coefficient_measurable m α c y hχ hq, ?_, ?_⟩
  · intro z hn
    by_contra h
    exact hn (by simp [coefficient, hs _ h])
  · intro z
    by_cases hz : z = 0
    · simp only [coefficient, ite_eq_left hz, norm_zero]
      positivity
    simp only [coefficient, ite_eq_right hz]
    apply Multilinear.normalized_kernel hc (hqb _)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_right (hχb z.1) (abs_nonneg _)).trans ?_
    rw [one_mul]
    refine (vertical_bound m h₀ h₁ hc (r := z.1) (v := z.2) hz).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz) (norm_le_radius z)
      (by linarith [Nat.cast_nonneg (α := ℝ) m])

/-- On the slab of integration the finite version of the normalized
coefficient really uses the vertical derivative of the product cutoff. -/
theorem coefficient_cutoff_eq (m : ℕ) (α c y : ℝ) (q : ℝ → ℂ)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hd : 8 ≤ d) {z : ℝ × ℝ}
    (hv : |z.2| ≤ 3) (hz : z ≠ 0) :
    coefficient m α c (fun r => ρ (r/d)) q y z =
      -(q (y-z.2) * (↑(iteratedDeriv m (cutoff ρ d α c z.1) z.2) : ℂ)) /
        ((m+1).factorial : ℂ) := by
  rw [coefficient, ite_eq_right hz, cutoff_deriv_eq m α c z.1 hρ hd (by linarith : |z.2| < 4)]

/-- The height derivative hits only the profile coefficient after the
change to `v=y-y'`. -/
theorem coefficient_hasDerivAt {q q' : ℝ → ℂ} (m : ℕ) (α c y : ℝ) (χ : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (q' t) t) (z : ℝ × ℝ) :
    HasDerivAt (fun u => coefficient m α c χ q u z) (coefficient m α c χ q' y z) y := by
  by_cases hz : z = 0
  · simp only [coefficient, ite_eq_left hz]
    exact hasDerivAt_const _ _
  · simp only [coefficient, ite_eq_right hz]
    have h := (hq (y-z.2)).scomp y ((hasDerivAt_id' y).sub_const z.2)
    simp only [Function.comp_def,one_smul] at h
    exact (h.mul_const _).neg.div_const _

open Multilinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Set ℝ} {s : Finset ι} {lambda α c Q : ℝ}
    {χ : ℝ → ℝ} {q : ℝ → ℂ} {μ : Measure ℝ} [SigmaFinite μ]
    {a : ι → ℝ → ℝ → ℂ} {B : ι → ℝ → ℝ}

omit [Fintype ι] [SigmaFinite μ] [DecidableEq ι] in
/-- The support diameters used both in Lemma 3.3(c) and in the inversion
formula. -/
theorem profile_diameter {ε : ℝ} (he : ε ≤ 1/10)
    (hE : E = Icc (1-ε) (1+ε) ∪ Icc (-1-ε) (-1+ε))
    {y t : ℝ} (hy : y ∈ E) (ht : t ∈ E) : |y-t| ≤ 3 := by
  rw [hE] at hy ht
  rcases hy with ⟨hyl,hyr⟩|⟨hyl,hyr⟩ <;>
    rcases ht with ⟨htl,htr⟩|⟨htl,htr⟩ <;> apply abs_le.mpr <;> constructor <;> linarith

omit [DecidableEq ι] [SigmaFinite μ] in
/-- Supply the kernel hypothesis for the finite or infinite strip, using
the cardinality forced by the choice of precisely two free indices. -/
theorem coefficient_bound_card {y : ℝ} (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0)
    (ha : Inputs μ s lambda y E a B) :
    KernelBound (Fintype.card ι) α (c*Q) y E
      (coefficient (Fintype.card ι - 1) α c χ q y) := by
  have hn : Fintype.card ι - 1 + 1 = Fintype.card ι := by rw [← ha.two_free]; omega
  have h := coefficient_bound (Fintype.card ι - 1) y h₀ h₁ hc hχ hχb hq hqb hs
  rw [hn] at h
  exact h

/-- The inversion and absolute convergence statement of §3 for the
actual normalized kernel, for every σ-finite frequency measure. The two
free factors need only the integrability of their unweighted envelopes. -/
theorem kernel_inversion [CompactSpace E] [Nonempty E] (x : ℝ)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0)
    (hE : ∀ y ∈ E, ∀ t ∈ E, |y-t| ≤ 3)
    (ha : ∀ y ∈ E, Inputs μ s lambda y E a B)
    (hac : ∀ i k, ContinuousOn (a i k) E) :
    let L := coefficient (Fintype.card ι - 1) α c χ q
    (∀ y ∈ E, Integrable (raw L lambda x a y) (joint ι μ)) ∧
    ∃ f : (ι → ℝ) → C(E, ℂ), (∀ k y, f k y = spectral (L y) lambda y a x k) ∧
      Integrable f (frequencies ι μ) ∧ ∀ y : E,
        (∫ k, f k ∂frequencies ι μ) y =
          ∫ r : ℝ, ∫ t in E, L y (r, (y:ℝ)-t) * ∏ i,
            (Multilinear.inverse μ (a i) x y - Multilinear.inverse μ (a i) (x-lambda*r) t) := by
  let L := coefficient (Fintype.card ι - 1) α c χ q
  have hL : ∀ y ∈ E, KernelBound (Fintype.card ι) α (c*Q) y E (L y) :=
    fun y hy => coefficient_bound_card h₀ h₁ hc hχ hχb hq hqb hs (ha y hy)
  have hLc : ∀ z, ContinuousOn (fun y => L y z) E :=
    fun z => (coefficient_continuous _ α c χ hq z).continuousOn
  obtain ⟨f,hf,hi,_⟩ := continuous_inversion x h₀ h₁ ha hL hac hLc
  refine ⟨fun y hy => (integrand_integrable x h₀ h₁ (ha y hy) (hL y hy)).1, f, hf, hi, ?_⟩
  intro y
  rw [ContinuousMap.integral_apply hi]
  simp_rw [hf]
  exact inversion_original x h₀ h₁ (ha y y.property) (hL y y.property) (hE y y.property)

omit [DecidableEq ι] [SigmaFinite μ] in
/-- Convert the profile norms on the disjoint convex components into
the pointwise hypotheses for inversion. Only the `n−2` indicated inputs
pay one vertical derivative and the horizontal frequency weight. -/
theorem inputs_of_components {Jp Jm : Set ℝ} (hE : E = Jp ∪ Jm)
    (hp : Convex ℝ Jp) (hm : Convex ℝ Jm) (hsep : ∀ u ∈ Jp, ∀ v ∈ Jm, 1 ≤ |u-v|)
    (hn : s.card + 2 = Fintype.card ι) (hl : 0 ≤ lambda)
    (hmbl : ∀ i, Measurable (Function.uncurry (a i)))
    (hb : ∀ i k, ∀ u ∈ E, ‖a i k u‖ ≤ B i k)
    (hd : ∀ i ∈ s, ∀ k, ∀ J ∈ ({Jp,Jm} : Set (Set ℝ)), DifferentiableOn ℝ (a i k) J ∧
      ∀ u ∈ J, ‖derivWithin (a i k) J u‖ ≤ B i k)
    (hf : ∀ i ∉ s, Integrable (B i) μ)
    (hw : ∀ i ∈ s, Integrable (fun k => (1 + lambda * |k|) * B i k) μ) :
    ∀ y ∈ E, Inputs μ s lambda y E a B := by
  subst E
  intro y hy
  exact ⟨hn, hl, hy, hmbl, hb, fun i hi k u hu =>
    profile_difference hp hm hsep (hb i k) (hd i hi k) hy hu, hf, hw⟩

/-- The single-tuple estimate (3.6, `nl:Msup`). No integrability in
frequency is needed for this theorem. Take the two amplitude bounds
in C⁰ and all others in C¹. -/
theorem mode_sup {Jp Jm : Set ℝ} (hE : E = Jp ∪ Jm)
    (hp : Convex ℝ Jp) (hm : Convex ℝ Jm) (hsep : ∀ u ∈ Jp, ∀ v ∈ Jm, 1 ≤ |u-v|)
    (k : ι → ℝ) (g : ι → ℝ → ℂ) (b : ι → ℝ)
    (hn : s.card + 2 = Fintype.card ι) (hl : 0 ≤ lambda)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0)
    (hmbl : ∀ i, Measurable (g i)) (hcont : ∀ i, ContinuousOn (g i) E)
    (hb : ∀ i, ∀ u ∈ E, ‖g i u‖ ≤ b i)
    (hd : ∀ i ∈ s, ∀ J ∈ ({Jp,Jm} : Set (Set ℝ)), DifferentiableOn ℝ (g i) J ∧
      ∀ u ∈ J, ‖derivWithin (g i) J u‖ ≤ b i) :
    let L := coefficient (Fintype.card ι - 1) α c χ q
    let M := fun y => mode (L y) lambda y (fun i _ => g i) k
    ContinuousOn M E ∧ ∀ y ∈ E,
      ‖M y‖ ≤ (∏ i, if i ∈ s then (1 + lambda * |k i|) * b i else b i) *
        (c * Q * 8 ^ Fintype.card ι * ∫ z, majorant α z ∂strip) := by
  let L := coefficient (Fintype.card ι - 1) α c χ q
  have ha : ∀ y ∈ E, Inputs (Measure.dirac 0) s lambda y E
      (fun i _ => g i) (fun i _ => b i) :=
    inputs_of_components hE hp hm hsep hn hl (fun i => (hmbl i).comp measurable_snd)
      (fun i _ => hb i) (fun i hi _ => hd i hi) (fun _ _ => integrable_dirac (by simp))
      (fun _ _ => integrable_dirac (by simp))
  have hL : ∀ y ∈ E, KernelBound (Fintype.card ι) α (c*Q) y E (L y) :=
    fun y hy => coefficient_bound_card h₀ h₁ hc hχ hχb hq hqb hs (ha y hy)
  have hLc : ∀ z, ContinuousOn (fun y => L y z) E :=
    fun z => (coefficient_continuous _ α c χ hq z).continuousOn
  refine ⟨?_, fun y hy => (mode_estimate 0 h₀ h₁ (ha y hy) (hL y hy) k).2⟩
  simpa [spectral, phase] using spectral_continuousOn 0 k h₀ h₁ ha hL (fun i _ => hcont i) hLc

end Gsqg.CauchyKernel
