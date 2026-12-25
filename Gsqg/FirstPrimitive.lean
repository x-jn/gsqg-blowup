module

public import Gsqg.FirstNonlinearImage
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Vertical primitive of the periodic correction, Proposition 5.13

A vertical Taylor bound on the **real** correction kernel suffices. We prove
the Taylor expansion on the full admissible segment, integrate it and identify
the nonlinear image by an absolutely summable majorant on the period cell.
-/

noncomputable section
namespace Gsqg.FirstPrimitive
open Set Filter MeasureTheory
open scoped ContDiff Topology Gsqg.GraphFront
open Weighted (Front both)
open VerticalJet (coord coordCLM)
open FirstIntegral (R J)
open FirstPolynomial (height Y)
open FirstNonlinearImage (weights Bounds term Image)
open StarProduct (synth)
open Mixed (first)

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 70000

structure Data (P α A C : ℝ) (E : ℝ → ℝ → ℝ) : Prop where
  smooth : ∀ r ∈ R P, ContDiffOn ℝ ∞ (E r) (Ioo (-4) 4)
  even : ∀ r ∈ R P, ∀ v ∈ Ioo (-4) 4, E r (-v) = E r v
  traces : ∀ q : ℕ, ContinuousOn (fun r => iteratedDeriv q (E r) 0) (R P)
  bound : ∀ r ∈ R P, ∀ q : ℕ, ∀ v : ℝ, |v| ≤ 3 →
    |iteratedDeriv q (E r) v| ≤ A * C^q * (q.factorial:ℝ) * P ^ (-α-(q:ℝ))

structure Regime (P A C : ℝ) : Prop where
  large : 6*C ≤ P
  pos : 0 < P
  amp : 0 ≤ A
  rate : 0 ≤ C

variable {P α A C : ℝ} {E : ℝ → ℝ → ℝ} {v : ℝ}

def Data.trace (h : Data P α A C E) (q : ℕ) : C(R P,ℂ) :=
  ⟨fun r => ↑(iteratedDeriv q (E r) 0),
    Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp (h.traces q))⟩

theorem Data.bounds (h : Data P α A C E) (b : Regime P A C) :
    Bounds P α ((1+A)*C) (weights h.trace) := by
  have ⟨_,hP,hA,hC⟩ := b
  intro q
  let n := 2*q+2
  have hb : ‖h.trace n‖ ≤ ((1+A)*C)^n * (n.factorial:ℝ) * P ^ (-α-(n:ℝ)) := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun r => ?_
    change ‖((iteratedDeriv n (E r) 0 : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, mul_pow]
    refine (h.bound r r.prop n 0 (by norm_num)).trans ?_
    have he : A ≤ (1+A)^n :=
      (show A ≤ 1+A by linarith).trans
        (le_self_pow₀ (by linarith) (show n ≠ 0 by unfold n; omega))
    gcongr
  rw [weights,norm_smul,norm_neg,norm_inv,Complex.norm_natCast]
  change ((n+1).factorial:ℝ)⁻¹ * ‖h.trace n‖ ≤ ((1+A)*C)^n * P ^ (-α-(n:ℝ))
  rw [inv_mul_eq_div, div_le_iff₀ (by positivity), mul_right_comm]
  refine hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
  exact_mod_cast Nat.factorial_le (Nat.le_succ n)

theorem Data.odd (h : Data P α A C E) (r : R P) (q : ℕ) :
    iteratedDeriv (2*q+1) (E r) 0 = 0 := by
  have he : (fun v => E r (-v)) =ᶠ[𝓝 0] E r := by
    filter_upwards [Ioo_mem_nhds (show (-4:ℝ) < 0 by norm_num) (show (0:ℝ) < 4 by norm_num)]
      with v hv using h.even r r.prop v hv
  have ho := he.iteratedDeriv_eq (2*q+1)
  rw [iteratedDeriv_comp_neg, smul_eq_mul, neg_zero, pow_succ, pow_mul,
    show (-1:ℝ)^2 = 1 by norm_num, one_pow] at ho
  linarith

private def geom (P α A : ℝ) (n : ℕ) := A * P^(-α) * (1/2:ℝ)^n

private theorem geom_summable (P α A : ℝ) : Summable (geom P α A) :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left _

private theorem geom_even (P α A : ℝ) : Summable (fun q : ℕ => geom P α A (2*q+2)) :=
  (geom_summable P α A).comp_injective (show Function.Injective (fun q : ℕ => 2*q+2)
    from fun a b h => by dsimp at h; omega)

private theorem estimate (h : Data P α A C E) (b : Regime P A C)
    (r : R P) {t : ℝ} (ht : |t| ≤ 3) (hv : |v| ≤ 3) (n : ℕ) :
    |iteratedDeriv n (E r) t * v^n / n.factorial| ≤ geom P α A n := by
  have ⟨hl,hP,hA,hC⟩ := b
  have hs : C * |v| / P ≤ 1/2 := by
    rw [div_le_iff₀ hP]
    nlinarith
  rw [abs_div,abs_mul,abs_pow,Nat.abs_cast]
  calc
    _ ≤ A*C^n*n.factorial*P^(-α-(n:ℝ)) * |v|^n / n.factorial :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (h.bound r r.prop n t ht) (by positivity)) (by positivity)
    _ = A*P^(-α)*(C*|v|/P)^n := by
      rw [Real.rpow_sub hP, Real.rpow_natCast, div_pow, mul_pow]
      field_simp
    _ ≤ geom P α A n := by unfold geom; gcongr

private theorem segment (hv : |v| ≤ 3) : uIcc 0 v ⊆ Icc (-3) 3 :=
  uIcc_subset_Icc (by norm_num) (abs_le.mp hv)

private theorem interior (hv : |v| ≤ 3) : uIcc 0 v ⊆ Ioo (-4) 4 :=
  (segment hv).trans (Icc_subset_Ioo (by norm_num) (by norm_num))

private def coef (f : ℝ → ℝ) (n : ℕ) (v : ℝ) :=
  iteratedDeriv n f 0 * v^n / n.factorial

private theorem expand (h : Data P α A C E) (b : Regime P A C)
    (r : R P) (hv : |v| ≤ 3) :
    HasSum (fun n => coef (E r) n v) (E r v) := by
  by_cases hz : 0 = v
  · subst v
    convert hasSum_single 0 (f := fun n => coef (E r) n 0) (by
      intro n hn
      simp [coef, zero_pow hn]) using 1
    simp [coef]
  have hu := uniqueDiffOn_uIcc hz
  have hf := h.smooth r r.prop
  have hs : Summable (fun n => coef (E r) n v) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by
        rw [Real.norm_eq_abs]
        exact estimate h b r (v := v) (t := 0) (by norm_num) hv n)
      (geom_summable P α A))
  have he (n : ℕ) : ∑ i ∈ Finset.range (n+1), coef (E r) i v =
      taylorWithinEval (E r) n (uIcc 0 v) 0 v := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro q _
    have hc : ContDiffAt ℝ q (E r) 0 :=
      (hf.of_le (by simp)).contDiffAt (Ioo_mem_nhds (by norm_num) (by norm_num))
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hc left_mem_uIcc,smul_eq_mul,sub_zero,coef]
    ring
  refine (show (∑' n, coef (E r) n v) = E r v from
    tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ?_) ▸ hs.hasSum
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    ((tendsto_add_atTop_iff_nat 1).mpr (geom_summable P α A).tendsto_atTop_zero)
  obtain ⟨t,ht,ht'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n)
    hz ((hf.mono (interior hv)).of_le (by simp))
  rw [norm_sub_rev,he,Real.norm_eq_abs,ht',sub_zero]
  exact estimate h b r (abs_le.mpr (segment hv (Ioo_subset_Icc_self ht))) hv _

private theorem even_tail (h : Data P α A C E) (b : Regime P A C)
    (r : R P) (hv : |v| ≤ 3) :
    HasSum (fun q => coef (E r) (2*q+2) v) (E r v - E r 0) := by
  let f (n : ℕ) := coef (E r) n v
  have hf : HasSum f (E r v) := expand h b r hv
  have he : Summable (fun q => f (2*q)) :=
    hf.summable.comp_injective (show Function.Injective (fun q : ℕ => 2*q)
      from fun a b he => by dsimp at he; omega)
  have ho : HasSum (fun q => f (2*q+1)) 0 := by
    simp only [f,coef,h.odd,zero_mul,zero_div]
    exact hasSum_zero
  have hx := hf.unique (HasSum.even_add_odd he.hasSum ho)
  rw [add_zero] at hx
  have hh := he.hasSum
  rw [← hx, ← hasSum_nat_add_iff' 1] at hh
  simpa [mul_add, f, coef] using hh

/-- Subtract the linear term before taking the negative of the primitive. -/
def residual (f : ℝ → ℝ) (v : ℝ) := f 0*v - ∫ t in 0..v, f t

private theorem integrated (h : Data P α A C E) (b : Regime P A C)
    (r : R P) (hv : |v| ≤ 3) :
    HasSum (fun q => ∫ t in 0..v, coef (E r) (2*q+2) t)
      (∫ t in 0..v, (E r t - E r 0)) := by
  have hseg : ∀ t ∈ uIoc 0 v, |t| ≤ 3 :=
    fun _ ht => abs_le.mpr (segment hv (uIoc_subset_uIcc ht))
  exact intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun q _ => geom P α A (2*q+2))
    (fun q => (show Continuous (coef (E r) (2*q+2)) by unfold coef; fun_prop).aestronglyMeasurable)
    (fun q => ae_of_all _ fun t ht => by
      rw [Real.norm_eq_abs]
      exact estimate h b r (t := 0) (by norm_num) (hseg t ht) (2*q+2))
    (ae_of_all _ fun _ _ => geom_even P α A)
    intervalIntegrable_const
    (ae_of_all _ fun t ht => even_tail h b r (hseg t ht))

private theorem integral_coef (f : ℝ → ℝ) (n : ℕ) (v : ℝ) :
    (∫ t in 0..v, coef f n t) = iteratedDeriv n f 0 * v^(n+1) / (n+1).factorial := by
  simp only [coef,intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
    integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.factorial_succ]
  push_cast
  field_simp

theorem Data.primitive (h : Data P α A C E) (b : Regime P A C)
    (r : R P) (hv : |v| ≤ 3) :
    HasSum (fun q => weights h.trace q r * (v:ℂ)^(2*q+2+1))
      (residual (E r) v : ℂ) := by
  have hi : IntervalIntegrable (E r) volume 0 v :=
    ((h.smooth r r.prop).continuousOn.mono (interior hv)).intervalIntegrable
  have ht := (integrated h b r hv).neg
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,neg_sub,mul_comm v] at ht
  convert Complex.ofRealCLM.hasSum ht using 1
  · funext q
    change (-(↑(Nat.factorial (2*q+3)) : ℂ)⁻¹) * ↑(iteratedDeriv (2*q+2) (E r) 0) *
      (v:ℂ)^(2*q+2+1) = ((-(∫ t in 0..v, coef (E r) (2*q+2) t) : ℝ) : ℂ)
    rw [integral_coef]
    push_cast
    ring
  · rfl

private theorem norm_weight (h : Data P α A C E) (b : Regime P A C)
    (r : R P) (hv : |v| ≤ 3) (q : ℕ) :
    ‖weights h.trace q r * (v:ℂ)^(2*q+2+1)‖ ≤ geom P α A (2*q+2) * 3 := by
  let n := 2*q+2
  have he : weights h.trace q r * (v:ℂ)^(2*q+2+1) =
      ((-(coef (E r) n v * v) / (n+1:ℝ) : ℝ) : ℂ) := by
    change (-(↑(Nat.factorial (n+1)) : ℂ)⁻¹) * ↑(iteratedDeriv n (E r) 0) *
      (v:ℂ)^(n+1) = _
    rw [coef,Nat.factorial_succ,pow_succ]
    push_cast
    rw [mul_inv]
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_mul]
  refine (div_le_self (by positivity) ?_).trans
    (mul_le_mul (estimate h b r (t := 0) (by norm_num) hv n) hv
      (abs_nonneg _) ((abs_nonneg _).trans (estimate h b r (t := 0) (by norm_num) hv n)))
  exact le_trans (by simp) (le_abs_self _)

attribute [local instance] Measure.Subtype.measureSpace
attribute [local instance] FirstIntegral.finiteFaces FirstIntegral.finitePeriod

variable {F : Front} {N : ℕ} {hN : 0 < N} {U V G : ℝ → J F} {l : ℝ}

def level (hN : 0 < N) (U : ℝ → J F) (x : ℝ) (y : both F) : ℂ :=
  coordCLM (both F) 1 0 y (synth (first N hN) U x)

structure Admissible (hN : 0 < N) (U : ℝ → J F) : Prop where
  integrable : Integrable U (first N hN)
  real : ∀ x y, (level hN U x y).im = 0
  small : ∀ x y, ‖level hN U x y‖ ≤ 1/4

theorem Admissible.zero (hN : 0 < N) (F : Front) : Admissible hN (0 : ℝ → J F) := by
  refine ⟨integrable_zero _ _ _,?_,?_⟩ <;> intro x y <;> simp [level,synth]

theorem Admissible.continuous_height (hu : Admissible hN U)
    (P l x : ℝ) (y : both F) :
    Continuous (fun z : Y F P => height (first N hN) U l x z y) := by
  simp_rw [← FirstPolynomial.synth_graph hN hu.integrable]
  exact (coordCLM (both F) 1 0 y).continuous.comp
    (synth (first N hN) (FirstPolynomial.graph P l U) x).continuous

def sep (hN : 0 < N) (U : ℝ → J F) (l x : ℝ) (z : Y F P) (y : both F) : ℝ :=
  (height (first N hN) U l x z y).re

theorem Admissible.height_real (hu : Admissible hN U)
    (l x : ℝ) (z : Y F P) (y : both F) :
    (sep hN U l x z y : ℂ) = height (first N hN) U l x z y := by
  have hr := hu.real
  simp only [level,VerticalJet.coordCLM_apply] at hr
  apply Complex.ext <;> simp [sep,height,hr]

theorem Admissible.sep_bound (hu : Admissible hN U)
    (l x : ℝ) (z : Y F P) (y : both F) :
    |sep hN U l x z y| ≤ 3 := by
  have hs x y := (Complex.abs_re_le_norm _).trans (hu.small x y)
  simp only [level] at hs
  simp only [sep,height,Complex.add_re,Complex.sub_re,Complex.ofReal_re]
  have hy := abs_le.mp (FirstPolynomial.small y)
  have ht := abs_le.mp (FirstPolynomial.small z.2)
  have ha := abs_le.mp (hs x y)
  have hb := abs_le.mp (hs (x-l*z.1) z.2)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Data.residual_continuous (h : Data P α A C E) (b : Regime P A C)
    (hu : Admissible hN U) (l x : ℝ) (y : both F) :
    Continuous (fun z : Y F P => (residual (E z.1) (sep hN U l x z y) : ℂ)) := by
  let f (q : ℕ) (z : Y F P) :=
    weights h.trace q z.1 * height (first N hN) U l x z y ^ (2*q+2+1)
  have he (z : Y F P) :
      (residual (E z.1) (sep hN U l x z y) : ℂ) = ∑' q, f q z := by
    have he := h.primitive b z.1 (hu.sep_bound l x z y)
    simp_rw [hu.height_real] at he
    exact he.tsum_eq.symm
  simp_rw [he]
  refine continuous_tsum (fun q => ((weights h.trace q).continuous.comp continuous_fst).mul
    ((hu.continuous_height P l x y).pow _)) ((geom_even P α A).mul_right 3) ?_
  intro q z
  have hm := norm_weight h b z.1 (hu.sep_bound l x z y) q
  rw [hu.height_real] at hm
  exact hm

theorem Data.primitive_continuous (h : Data P α A C E) (b : Regime P A C)
    (hu : Admissible hN U) (l x : ℝ) (y : both F) :
    Continuous (fun z : Y F P => ∫ t in 0..sep hN U l x z y, E z.1 t) := by
  have hc : Continuous (fun z : Y F P => E z.1 0) := by
    have hi := continuousOn_iff_continuous_domRestrict.mp (h.traces 0)
    simp only [iteratedDeriv_zero] at hi
    exact hi.comp (continuous_fst (Y := ↥(both F)))
  have he := (hc.mul ((hu.continuous_height P l x y).re)).sub
    ((h.residual_continuous b hu l x y).re)
  change Continuous (fun z : Y F P => E z.1 0 * sep hN U l x z y -
    (residual (E z.1) (sep hN U l x z y) : ℂ).re) at he
  simpa [residual] using he

/-- Difference of the physical E¹ terms. Here the linear term has been
removed pointwise, before integration against the signed front. -/
def nonlinear (hN : 0 < N) (P l : ℝ) (E : ℝ → ℝ → ℝ) (U V : ℝ → J F)
    (x : ℝ) (y : both F) :=
  ∫ z : Y F P, GraphFront.signed F z.2 *
    ((residual (E z.1) (sep hN U l x z y) : ℂ) - (residual (E z.1) (sep hN V l x z y) : ℂ))

theorem Data.integrated_series (h : Data P α A C E) (b : Regime P A C)
    (hu : Admissible hN U) (hv : Admissible hN V) (l x : ℝ) (y : both F) :
    HasSum (fun q => term hN l U V (weights h.trace) q x y)
      (nonlinear hN P l E U V x y) := by
  let σ : C(both F, ℂ) :=
    ⟨fun t => GraphFront.signed F t, (GraphFront.smooth_signed F).continuous.comp
      continuous_subtypeVal⟩
  let f (q : ℕ) (z : Y F P) :=
    (σ z.2 * weights h.trace q z.1) *
      (height (first N hN) U l x z y ^ (2*q+2+1) -
       height (first N hN) V l x z y ^ (2*q+2+1))
  have hc (q : ℕ) : Continuous (f q) :=
    ((σ.continuous.comp continuous_snd).mul
      ((weights h.trace q).continuous.comp continuous_fst)).mul
      (((hu.continuous_height P l x y).pow _).sub ((hv.continuous_height P l x y).pow _))
  have he (q : ℕ) : term hN l U V (weights h.trace) q x y = ∫ z, f q z := by
    have hi := (hc q).integrable_of_hasCompactSupport (μ := volume)
      (HasCompactSupport.of_compactSpace _)
    rw [Measure.volume_eq_prod] at hi ⊢
    exact (integral_prod _ hi).symm
  simp_rw [he]
  let a (q : ℕ) := geom P α A (2*q+2)*3
  have ha : Summable a := (geom_even P α A).mul_right 3
  have hσ : Summable (fun q => ‖σ‖ * (a q + a q)) := (ha.add ha).mul_left _
  apply MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun q _ => ‖σ‖ * (a q + a q)) (fun q => (hc q).aestronglyMeasurable)
    _ (ae_of_all _ fun _ => hσ) (integrable_const _)
  · refine ae_of_all _ fun z => ?_
    have hs := ((h.primitive b z.1 (hu.sep_bound l x z y)).sub
      (h.primitive b z.1 (hv.sep_bound l x z y))).mul_left (σ z.2)
    simp_rw [hu.height_real,hv.height_real,← mul_sub,← mul_assoc] at hs
    exact hs
  · intro q
    refine ae_of_all _ fun z => ?_
    have h₁ := norm_weight h b z.1 (hu.sep_bound l x z y) q
    have h₂ := norm_weight h b z.1 (hv.sep_bound l x z y) q
    rw [hu.height_real] at h₁
    rw [hv.height_real] at h₂
    unfold f
    rw [mul_assoc,norm_mul,mul_sub]
    exact mul_le_mul (σ.norm_coe_le_norm z.2) ((norm_sub_le _ _).trans
      (add_le_add h₁ h₂)) (norm_nonneg _) (norm_nonneg _)

theorem Data.physical (h : Data P α A C E) (b : Regime P A C)
    (hu : Admissible hN U) (hv : Admissible hN V)
    (hg : Image hN l U V (weights h.trace) G) (x : ℝ) (y : both F) :
    level hN G x y = nonlinear hN P l E U V x y :=
  (hg.formula x y).unique (h.integrated_series b hu hv l x y)

end Gsqg.FirstPrimitive
