module

public import Gsqg.CauchyKernel
public import Gsqg.GraphIncrement
public import Gsqg.KernelFubini
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# The Taylor expansion in the level-set displacement

Proposition 3.9 (nl:N0). We first sum the Taylor series for the vertical
potential on a genuine complex ball. A uniform real-derivative estimate
then gives the series for its primitive on both sides of the base point.
All statements involving integration over the physical strip use the
same normalized coefficients as Lemma 3.6.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace Gsqg.KernelTaylor
open CauchyKernel Multilinear

variable {α c r v t : ℝ}

/-- The vertical potential integrated from zero in the second variable. -/
def primitive (α c r v : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..v, potential α c r u

/-- The term of order n in the potential expansion. -/
def differentialTerm (α c r v : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  iteratedDeriv n (potential α c r) v * t^n / (n.factorial : ℝ)

/-- A primitive of the term, normalized to vanish at displacement zero. -/
def primitiveTerm (α c r v : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  iteratedDeriv n (potential α c r) v * t^(n+1) / ((n+1).factorial : ℝ)

theorem potential_series (α c : ℝ) (hne : (r,v) ≠ (0,0))
    (ht : |t| < radius r v / 4) :
    ∑' n, differentialTerm α c r v n t = potential α c r (v+t) := by
  obtain ⟨U, hop, hmem, hdiff⟩ := holomorphic α c hne
  have hr := radius_pos hne
  have ha := hdiff.analyticAt (hop.mem_nhds (hmem (mem_closedBall_self (by positivity))))
  have ht' : ((v+t : ℝ) : ℂ) ∈ ball (v:ℂ) (radius r v / 4) := by
    simpa only [mem_ball_iff_norm, Complex.ofReal_add, add_sub_cancel_left,
      Complex.norm_real, Real.norm_eq_abs] using ht
  have h := Complex.hasSum_taylorSeries_on_ball
    (hdiff.mono (ball_subset_closedBall.trans hmem)) ht'
  have he : potential α c r = fun x : ℝ => (extension α c r x).re := by
    funext x
    rw [extension_restrict, Complex.ofReal_re]
  have hsum := congrArg Complex.re h.tsum_eq
  rw [Complex.re_tsum h.summable, extension_restrict, Complex.ofReal_re] at hsum
  refine Eq.trans (tsum_congr fun n => ?_) hsum
  rw [differentialTerm, he, iteratedDeriv_re n ha, Complex.ofReal_add,
    add_sub_cancel_left, smul_eq_mul, smul_eq_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Cauchy control makes differentiation of the primitive series uniform
on the smaller ball, independently of the Taylor order. -/
theorem differential_bound (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hne : (r,v) ≠ (0,0)) (n : ℕ) (ht : |t| ≤ radius r v / 8) :
    ‖differentialTerm α c r v n t‖ ≤
      (2*c*radius r v ^ (-α)) * (1/2 : ℝ)^n := by
  have hr := radius_pos hne
  rw [differentialTerm, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg n.factorial : (0:ℝ) ≤ ↑n.factorial)]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (vertical_bound n h₀ h₁ hc hne) (pow_le_pow_left₀ (abs_nonneg _) ht n)
    (by positivity) (by positivity)) (by positivity : 0 ≤ (n.factorial : ℝ))).trans ?_
  rw [Real.rpow_sub hr, Real.rpow_natCast, div_pow, div_pow]
  have hn : 0 < (n.factorial : ℝ) := by positivity
  rw [show (8:ℝ)^n = 4^n * 2^n by rw [← mul_pow]; norm_num]
  field_simp
  simp

theorem primitiveTerm_derivative (α c r v : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (primitiveTerm α c r v n) (differentialTerm α c r v n t) t := by
  unfold primitiveTerm differentialTerm
  convert (((hasDerivAt_pow (n+1) t).const_mul
    (iteratedDeriv n (potential α c r) v)).div_const ((n+1).factorial : ℝ)) using 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
  field_simp

theorem primitiveSeries_derivative (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hne : (r,v) ≠ (0,0)) (ht : |t| < radius r v / 8) :
    HasDerivAt (fun u => ∑' n, primitiveTerm α c r v n u) (potential α c r (v+t)) t := by
  have hr := radius_pos hne
  rw [← potential_series α c hne (by linarith : |t| < radius r v / 4)]
  apply hasDerivAt_tsum_of_isPreconnected (g := primitiveTerm α c r v)
    (g' := differentialTerm α c r v) (y₀ := 0)
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left
      (2*c*radius r v ^ (-α))) isOpen_ball (convex_ball (0:ℝ) (radius r v / 8)).isPreconnected
  · exact fun n u _ => primitiveTerm_derivative α c r v n u
  · intro n u hu
    exact differential_bound h₀ h₁ hc hne n (le_of_lt (by simpa [Real.norm_eq_abs] using hu))
  · exact mem_ball_self (by positivity)
  · simp [primitiveTerm]
  · simpa [Real.norm_eq_abs] using ht

theorem primitive_series (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hne : (r,v) ≠ (0,0)) (ht : |t| ≤ radius r v / 16) :
    primitive α c r (v+t) = primitive α c r v + ∑' n, primitiveTerm α c r v n t := by
  have hr := radius_pos hne
  have hI := potential_integrable r v (v+t) h₀ h₁ hc
  have hi : IntervalIntegrable (fun u => potential α c r (v+u)) volume 0 t := by
    simpa using hI.comp_add_left v
  have hn (u : ℝ) (hu : u ∈ uIcc 0 t) : |u| < radius r v / 8 := by
    have hmem : u ∈ Icc (-(radius r v / 16)) (radius r v / 16) :=
      uIcc_subset_Icc (by constructor <;> linarith) (abs_le.mp ht) hu
    exact lt_of_le_of_lt (abs_le.mpr hmem) (by linarith)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => primitiveSeries_derivative h₀ h₁ hc hne (hn u hu)) hi
  rw [intervalIntegral.integral_comp_add_left, add_zero,
    show (∑' n, primitiveTerm α c r v n 0) = 0 by simp [primitiveTerm], sub_zero] at h
  rw [primitive, primitive, ← h, intervalIntegral.integral_add_adjacent_intervals
    (potential_integrable r 0 v h₀ h₁ hc) hI]

theorem primitiveTerm_summable (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hne : (r,v) ≠ (0,0)) (ht : |t| ≤ radius r v / 16) :
    Summable (fun n => primitiveTerm α c r v n t) := by
  have hr := radius_pos hne
  apply summable_of_summable_hasDerivAt_of_isPreconnected (g := primitiveTerm α c r v)
    (g' := differentialTerm α c r v) (y₀ := 0)
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left
      (2*c*radius r v ^ (-α))) isOpen_ball (convex_ball (0:ℝ) (radius r v / 8)).isPreconnected
  · exact fun n u _ => primitiveTerm_derivative α c r v n u
  · intro n u hu
    exact differential_bound h₀ h₁ hc hne n (le_of_lt (by simpa [Real.norm_eq_abs] using hu))
  · exact mem_ball_self (by positivity)
  · simp [primitiveTerm]
  · simpa [Real.norm_eq_abs] using (by linarith : |t| < radius r v / 8)

/-- The part of the primitive after subtracting orders zero and one. -/
def remainder (α c r v t : ℝ) :=
  primitive α c r (v+t) - primitive α c r v - potential α c r v * t

/-- The nonlinear terms are unchanged when Γ is replaced by the regularized
primitive Γ(r,v) - v G(r,0) in the infinite-cutoff problem. -/
theorem regularized_remainder (α c r v t : ℝ) :
    (primitive α c r (v+t) - (v+t)*potential α c r 0) -
    (primitive α c r v - v*potential α c r 0) -
    (potential α c r v - potential α c r 0) * t = remainder α c r v t := by
  unfold remainder
  ring

theorem remainder_hasSum (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hne : (r,v) ≠ (0,0)) (ht : |t| ≤ radius r v / 16) :
    HasSum (fun j : ℕ => primitiveTerm α c r v (j+1) t) (remainder α c r v t) := by
  have hs := (primitiveTerm_summable h₀ h₁ hc hne ht).hasSum
  have htail := (hasSum_nat_add_iff' 1).mpr hs
  rw [remainder, primitive_series h₀ h₁ hc hne ht, add_sub_cancel_left]
  simpa [primitiveTerm] using htail

/-- Finite-cutoff version of the Taylor identity on the actual slab. -/
theorem cutoff_series {d : ℝ} {ρ : ℝ → ℝ} (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hρ : ∀ u, |u| ≤ 1/2 → ρ u = 1) (hd : 8 ≤ d)
    (hne : (r,v) ≠ (0,0)) (ht : |t| ≤ radius r v / 16) (hv : |v+t| ≤ 3) :
    (∫ s in (0:ℝ)..(v+t), cutoff ρ d α c r s) =
      ρ (r/d) * (primitive α c r v + potential α c r v * t +
        ∑' j : ℕ, primitiveTerm α c r v (j+1) t) := by
  rw [(cutoff_primitive r h₀ h₁ hc hρ hd (hv.trans (by norm_num : (3:ℝ) ≤ 4))).2,
    (remainder_hasSum h₀ h₁ hc hne ht).tsum_eq]
  change _ * primitive α c r (v+t) = _
  rw [remainder]
  ring


variable {y Q : ℝ} {χ : ℝ → ℝ} {q : ℝ → ℂ} {E : Set ℝ} {Δ : ℝ × ℝ → ℝ}

/-- The two bounds on the displacement are only used where q may be nonzero. -/
structure Small (E : Set ℝ) (y : ℝ) (Δ : ℝ × ℝ → ℝ) : Prop where
  bound : ∀ z, y-z.2 ∈ E → |Δ z| ≤ 1/16
  linear : ∀ z, y-z.2 ∈ E → |Δ z| ≤ ‖z‖/16

/-- The term of order j+2 with the profile and the normalization of (3.19). -/
def term (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ) (y : ℝ) (Δ : ℝ × ℝ → ℝ)
    (j : ℕ) (z : ℝ × ℝ) : ℂ :=
  coefficient (j+1) α c χ q y z * (Δ z : ℂ) ^ (j+2)

/-- Nonlinear part of the integrand. In the infinite case χ is identically one. -/
def residual (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ) (y : ℝ) (Δ : ℝ × ℝ → ℝ)
    (z : ℝ × ℝ) : ℂ :=
  -(q (y-z.2) * (χ z.1 : ℂ)) * (remainder α c z.1 z.2 (Δ z) : ℂ)

theorem term_hasSum (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hs : ∀ t ∉ E, q t = 0) (h : Small E y Δ) (χ : ℝ → ℝ) (z : ℝ × ℝ) :
    HasSum (fun j => term α c χ q y Δ j z) (residual α c χ q y Δ z) := by
  by_cases he : y-z.2 ∈ E
  · by_cases hz : z = 0
    · have hδ := h.linear z he
      rw [hz, norm_zero, zero_div, abs_nonpos_iff] at hδ
      simp [term, residual, coefficient, hz, hδ, remainder]
    have ht := (h.linear z he).trans (div_le_div_of_nonneg_right (norm_le_radius z) (by norm_num))
    have ha := remainder_hasSum h₀ h₁ hc (r := z.1) (v := z.2) hz ht
    convert (Complex.ofRealCLM.hasSum ha).mul_left (-(q (y-z.2) * (χ z.1 : ℂ))) using 1
    funext j
    simp only [term, coefficient, ite_eq_right hz, primitiveTerm,
      Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    ring
    rfl
  · simp [term, residual, coefficient, hs _ he]

/-- After two free factors, the remaining powers cancel the higher
singularity. The geometric ratio and the strip majorant are uniform
in both j and the cutoff. -/
theorem term_bound (h₀ : 0 < α) (h : Small E y Δ) (j : ℕ)
    (hK : KernelBound (j+2) α (c*Q) y E (coefficient (j+1) α c χ q y)) (z : ℝ × ℝ) :
    ‖term α c χ q y Δ j z‖ ≤ 16*(c*Q)*(1/4:ℝ)^j * majorant α z := by
  have hC := hK.nonneg
  by_cases hzero : coefficient (j+1) α c χ q y z = 0
  · rw [term, hzero, zero_mul, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (by positivity)) (majorant_nonneg ..)
  have he := hK.support z hzero
  have hΔ : |Δ z|^(j+2) ≤ (‖z‖/16)^j := by
    rw [pow_add]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (h.linear z he) j)
      (pow_le_one₀ (abs_nonneg _) ((h.bound z he).trans (by norm_num)) (n := 2))
      (by positivity) (by positivity)).trans_eq (mul_one _)
  rw [term, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul (hK.bound z) hΔ (by positivity) ((norm_nonneg _).trans (hK.bound z))).trans ?_
  rw [← cancel_powers (n := j+2) (m := j) rfl h₀ z, pow_add, div_eq_mul_inv ‖z‖,
    mul_pow, show (1/4 : ℝ)^j = 4^j*(16⁻¹:ℝ)^j by rw [← mul_pow]; norm_num]
  exact le_of_eq (by ring)

theorem term_measurable (α c y : ℝ) (hχ : Measurable χ)
    (hq : Continuous q) (hΔ : Measurable Δ) (j : ℕ) :
    Measurable (term α c χ q y Δ j) :=
  (coefficient_measurable (j+1) α c y hχ hq).mul
    ((Complex.measurable_ofReal.comp hΔ).pow_const (j+2))

/-- The integrated Taylor remainder in Proposition 3.9. All convergence
statements refer to genuine integrals on the unbounded physical strip. -/
theorem nonlinear_expansion (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0)
    (hΔ : Measurable Δ) (h : Small E y Δ) :
    (∀ j, Integrable (term α c χ q y Δ j) strip) ∧
    Summable (fun j => ∫ z, ‖term α c χ q y Δ j z‖ ∂strip) ∧
    Integrable (residual α c χ q y Δ) strip ∧
    HasSum (fun j => ∫ z, term α c χ q y Δ j z ∂strip)
      (∫ z, residual α c χ q y Δ z ∂strip) := by
  have hb (j : ℕ) := term_bound h₀ h j (coefficient_bound (j+1) y h₀ h₁ hc hχ hχb hq hqb hs)
  have hm := majorant_integrable h₀ h₁
  have hg := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)).mul_left
    (16*(c*Q))
  have ht := term_measurable α c y hχ hq hΔ
  have hi (j : ℕ) : Integrable (term α c χ q y Δ j) strip :=
    (hm.const_mul (16*(c*Q)*(1/4:ℝ)^j)).mono' (ht j).aestronglyMeasurable (ae_of_all _ (hb j))
  have hsum : Summable (fun j => ∫ z, ‖term α c χ q y Δ j z‖ ∂strip) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) ?_
      (hg.summable.mul_right (∫ z, majorant α z ∂strip))
    intro j
    rw [← integral_const_mul]
    exact integral_mono (hi j).norm (hm.const_mul _) (hb j)
  have ha := term_hasSum h₀ h₁ hc hs h χ
  have he : residual α c χ q y Δ = fun z => ∑' j, term α c χ q y Δ j z :=
    funext fun z => (ha z).tsum_eq.symm
  refine ⟨hi, hsum, ?_, ?_⟩
  · have hmeas : Measurable (residual α c χ q y Δ) := by rw [he]; exact Measurable.tsum ht
    exact (hm.const_mul _).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun z => (ha z).norm_le_of_bounded (hg.mul_right (majorant α z)) (fun j => hb j z))
  · rw [he]
    exact hasSum_integral_of_summable_integral_norm hi hsum


section Graph

open Compactness VerticalJet AnalyticGraph GraphIncrement

variable {ε L : ℝ} {μ : Measure ℝ} {f : ℝ → Jet (domain ε) 1}

/-- The real part of the displacement on the integration strip. For
real graphs the difference of the two synthesized profiles is real. -/
def displacement (μ : Measure ℝ) (L : ℝ) (f : ℝ → Jet (domain ε) 1)
    (x y : ℝ) (z : ℝ × ℝ) : ℝ :=
  (GraphIncrement.delta μ L f x z.1 y (y-z.2)).re

theorem displacement_small (he : ε ≤ 1/10) (hf : IsGraph μ 1 0 L f) (hL : 0 ≤ L)
    (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32))
    (hy : y ∈ domain ε) (x : ℝ) :
    Small (domain ε) y (displacement μ L f x y) := by
  constructor
  · intro z hz
    exact (nl_N0_real he hf hL hsmall hy hz x z.1).1
  · intro z hz
    simpa only [sub_sub_cancel, displacement] using
      (nl_N0_real he hf hL hsmall hy hz x z.1).2.1

/-- Both types of slots in Lemma 3.6 are integrable for the actual
graph. This argument does not shrink the analytic radius. -/
theorem graph_inputs {g : ℝ → Jet (domain ε) 1}
    (he : ε ≤ 1/10) (hf : IsGraph μ 1 0 L f) (hL : 0 ≤ L)
    (hg : StronglyMeasurable g) (hfg : f =ᵐ[μ] g) (hy : y ∈ domain ε)
    (j : ℕ) :
    Inputs μ (Finset.univ.map (Fin.castLEEmb (Nat.le_add_right j 2)))
      L y (domain ε) (fun (_ : Fin (j+2)) k => profile (g k))
      (fun _ k => ‖g k‖) := by
  have hi := hf.integrable le_rfl
  refine ⟨by simp, hL, hy, ?_, fun _ k _ hu => norm_profile (g k) hu,
    fun _ _ k _ hu => GraphIncrement.profile_difference he (g k) hy hu,
    fun _ _ => (hi.congr hfg).norm, ?_⟩
  · exact fun _ => KernelFubini.rep_uncurry
      ((coord (domain ε) 1 0).continuous.comp_stronglyMeasurable hg)
  · intro i _
    refine (hi.norm.add ((hf.dx hL).1.integrable le_rfl).norm).congr ?_
    filter_upwards [hfg] with k hk
    simp only [Pi.add_apply, norm_dX hL, add_mul, one_mul, hk]

/-- The spectral integrand of the nonlinear coefficient of order j+2,
on the original product measure, including all its atoms. -/
def modeTerm (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ) (L x y : ℝ)
    (f : ℝ → Jet (domain ε) 1) (j : ℕ) (k : Fin (j+2) → ℝ) : ℂ :=
  spectral (coefficient (j+1) α c χ q y) L y (fun _ k => profile (f k)) x k

variable [SigmaFinite μ]

/-- Transfer the term to the product of frequency spaces. A strongly
measurable representative is used internally, then eliminated using
quasi-measure preservation of each coordinate projection. -/
theorem graph_inversion (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ domain ε, q t = 0)
    (he : ε ≤ 1/10) (hf : IsGraph μ 1 0 L f) (hL : 0 ≤ L)
    (hr : RealGraph μ f) (hy : y ∈ domain ε) (x : ℝ) (j : ℕ) :
    Integrable (modeTerm α c χ q L x y f j) (frequencies (Fin (j+2)) μ) ∧
    (∫ k, modeTerm α c χ q L x y f j k ∂frequencies (Fin (j+2)) μ) =
      ∫ z, term α c χ q y (displacement μ L f x y) j z ∂strip := by
  let g := hf.measurable.mk f
  have hfg : f =ᵐ[μ] g := hf.measurable.ae_eq_mk
  have hi := graph_inputs (g := g) he hf hL hf.measurable.stronglyMeasurable_mk hfg hy j
  have hk := coefficient_bound (j+1) y h₀ h₁ hc hχ hχb hq hqb hs
  have hK : KernelBound (Fintype.card (Fin (j+2))) α (c*Q) y (domain ε)
      (coefficient (j+1) α c χ q y) := by rw [Fintype.card_fin]; exact hk
  obtain ⟨hI, _, hInv⟩ := inversion x h₀ h₁ hi hK
  have hae : ∀ᵐ k ∂frequencies (Fin (j+2)) μ, ∀ i, f (k i) = g (k i) :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (j+2) => μ) i).ae hfg
  have hcongr : modeTerm α c χ q L x y f j =ᵐ[frequencies (Fin (j+2)) μ]
      modeTerm α c χ q L x y g j := by
    filter_upwards [hae] with k hk'
    simp only [modeTerm, spectral, mode, hk']
  have hinv (u v : ℝ) (hv : v ∈ domain ε) :
      Multilinear.inverse μ (fun k => profile (g k)) u v =
        profile (StarProduct.synth μ f u) v := by
    rw [← inverse_profile (hf.integrable le_rfl) hv]
    apply integral_congr_ae
    filter_upwards [hfg] with k hk'
    simp only [hk']
  refine ⟨hI.congr hcongr.symm, (integral_congr_ae hcongr).trans (hInv.trans ?_)⟩
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  by_cases hz : y-z.2 ∈ domain ε
  · simp only [term, displacement, hr.delta_real hy hz, hinv x y hy, hinv (x-L*z.1) (y-z.2) hz,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  · simp [term, coefficient, hs _ hz]

/-- Proposition 3.9, nonlinear part of (nl:exp), for real graphs in
the specified (1,1) norm. The series of physical integrals converges
absolutely, and its terms are exactly the multilinear Fourier forms. -/
theorem nl_N0_nonlinear (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ domain ε, q t = 0)
    (he : ε ≤ 1/10) (hf : IsGraph μ 1 0 L f) (hL : 0 ≤ L)
    (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32))
    (hr : RealGraph μ f) (hy : y ∈ domain ε) (x : ℝ) :
    let D := displacement μ L f x y
    let F := fun j => ∫ k, modeTerm α c χ q L x y f j k ∂frequencies (Fin (j+2)) μ
    (∀ j, Integrable (modeTerm α c χ q L x y f j) (frequencies (Fin (j+2)) μ)) ∧
      Integrable (residual α c χ q y D) strip ∧ Summable (fun j => ‖F j‖) ∧
      HasSum F (∫ z, residual α c χ q y D z ∂strip) := by
  intro D F
  have hD : Measurable D := measurable_delta (hf.integrable le_rfl) L x y
  obtain ⟨_, ha, hi, hsum⟩ := nonlinear_expansion h₀ h₁ hc hχ hχb hq hqb hs hD
    (displacement_small he hf hL hsmall hy x)
  have hInv := graph_inversion h₀ h₁ hc hχ hχb hq hqb hs he hf hL hr hy x
  have hF : F = fun j => ∫ z, term α c χ q y D j z ∂strip := funext fun j => (hInv j).2
  rw [hF]
  exact ⟨fun j => (hInv j).1, hi, Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => norm_integral_le_integral_norm _) ha, hsum⟩

end Graph

end Gsqg.KernelTaylor
