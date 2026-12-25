module

public import Gsqg.StripWaveTail
public import Gsqg.WaveSummation
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-!
# Physical equation of the nonlinear tail of Lemma 5.6

The first-order jet used in the summed equation is the restriction
of the estimated second jet. The equation keeps the full nonlinear
source at zero until multiplication by the horizontal derivative.
-/

noncomputable section
open Set Filter Real
open scoped Topology Gsqg.GraphFront ComplexConjugate
namespace Gsqg.StripWaveEquation

open StripWave StripWaveTail
open Weighted (Front both)
open WaveResolvent (Space Bounds)
open WaveHigh (Series)
open WaveRadius (radius)

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

section Equation

variable {α f L H C T D : ℝ} {ha : 0 < α} {h1 : α < 1}
  {F : Front} {he : F.ε ≤ 1/10} {hl : 0 ≤ f} {e : Space F 0}
  {M : ℕ → ℝ} (s : Series F he ha h1 f (mu L) hl e)

def trace (t : ℝ) (k : ℤ) : Space F 1 :=
  GraphFront.lower F (show 1 ≤ 2 by omega) (tail (amplitude L f t) (coeff s) k)

def input (t : ℝ) (k : ℤ) :=
  amplitude L f t • s.Z 0 1 k + trace s t k

def nonlinear (t : ℝ) (k : ℤ) :=
  ∑' i, WaveSummation.expansion (WaveKernel.matrix F he ha h1 f hl 1 le_rfl) (input s t) k i

theorem first_linear (k : ℤ) :
    WaveResolvent.linear F ha h1 1 (f*k) (s.Z 0 1 k) =
      FirstScale.growth f L • s.Z 0 1 k := by
  by_cases hk : k = 0
  · subst k
    rw [(s.formal 0).mean,map_zero,smul_zero]
  have h := (s.formal 0).equation 1 le_rfl k hk
  have heq : Finset.Icc 2 (1:ℕ) = ∅ := by simp
  rw [WaveCoefficients.Q_eq,heq,Finset.sum_empty,smul_zero] at h
  simp only [WaveSpectrum.family,Nat.cast_one,one_mul] at h
  change (f * mu L) • s.Z 0 1 k - WaveResolvent.linear F ha h1 1 (f*k) (s.Z 0 1 k) = 0 at h
  rw [sub_eq_zero] at h
  rw [FirstScale.growth,div_eq_mul_inv]
  exact h.symm

theorem trace_series (b : Bounds F ha h1 f (mu L) C M) (est : Estimate L f T (coeff s))
    (t : ℝ) (ht : t ≤ 0) :
    WaveSummation.series (s.Z 0) (amplitude L f t) = input s t := by
  funext k
  have hc := (est.absolute t ht k).of_norm
  have hc' : Summable (fun n : ℕ => amplitude L f t ^ (n+2) • s.Z 0 (n+2) k) := by
    have hlow := ((GraphFront.lower F (show 1 ≤ 2 by omega)).restrictScalars ℝ).summable hc
    apply hlow.congr
    intro n
    change ((GraphFront.lower F (show 1 ≤ 2 by omega)).restrictScalars ℝ)
      (amplitude L f t ^ (n+2) • coeff s n k) = _
    rw [map_smul]
    exact congrArg (amplitude L f t ^ (n+2) • ·)
      (WaveKernel.lower_solution F he ha h1 f hl (show 1 ≤ 2 by omega) le_rfl (show 1 ≤ 2 by omega) b (s.lift 1) (s.lift 0)
        (s.formal 1) (s.formal 0) (n+2) k)
  have hu : Summable (fun n : ℕ => amplitude L f t ^ n • s.Z 0 n k) :=
    (summable_nat_add_iff 2).mp hc'
  rw [WaveSummation.series,← hu.sum_add_tsum_nat_add 2,Finset.sum_range_succ,
    Finset.sum_range_one,(s.formal 0).start,Pi.zero_apply,smul_zero,zero_add (_ • _),pow_one,input,trace]
  apply congrArg (amplitude L f t • s.Z 0 1 k + ·)
  rw [tail,(GraphFront.lower F (show 1 ≤ 2 by omega)).map_tsum hc]
  apply tsum_congr
  intro n
  rw [ContinuousLinearMap.map_smul_of_tower]
  exact congrArg (amplitude L f t ^ (n+2) • ·)
    (WaveKernel.lower_solution F he ha h1 f hl (show 1 ≤ 2 by omega) le_rfl (show 1 ≤ 2 by omega) b (s.lift 1) (s.lift 0)
      (s.formal 1) (s.formal 0) (n+2) k).symm

/-- The tail equation at each signed mode, with the true nonlinear
input r Z₁ + ζ₂ and its unprojected nonlinear output. -/
theorem equation (b : Bounds F ha h1 f (mu L) C M) (hs : WavePhase.Symmetric F e)
    (est : Estimate L f T (coeff s)) (hp : 0 < f) (hh : f ≤ H) (hL : 1 ≤ L)
    (hd : WaveTame.threshold F ha h1 H M ≤ D)
    (hr : 2 * exp (f/16) * terminal L ≤ radius D * mu L)
    (t : ℝ) (ht : t ≤ 0) (k : ℤ) :
    HasDerivWithinAt (fun u => trace s u k)
      (WaveResolvent.linear F ha h1 1 (f*k) (trace s t k) +
        WaveCoefficients.factor f k • nonlinear s t k) (Iic 0) t := by
  have hL' := zero_lt_one.trans_le hL
  have hμ : mu L ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold mu; positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hL)⟩
  have hrt : 0 ≤ terminal L := by unfold terminal; positivity
  have htop : terminal L ≤ radius D * mu L :=
    (le_mul_of_one_le_left hrt (by linarith [one_le_exp (show 0 ≤ f/16 by positivity)] : 1 ≤ 2 * exp (f/16))).trans hr
  have hx (u : ℝ) (hu : u ≤ 0) : amplitude L f u ≤ radius D * mu L :=
    (amplitude_le hL' hp hu).trans htop
  have heq : amplitude L f = fun u => terminal L * exp (f * mu L * u) := by
    funext u
    rw [amplitude,FirstScale.growth,div_eq_mul_inv,mu]
  have hsol := WaveSummation.solves (s.first hs) b hh hd hμ hp
  have htime : HasDerivWithinAt (fun u => WaveSummation.series (s.Z 0) (amplitude L f u) k)
      (WaveSummation.field F he ha h1 f hl (WaveSummation.series (s.Z 0) (amplitude L f t)) k)
      (Iic 0) t := by
    rw [heq]
    exact (hsol.time k (terminal L) t hrt (by simpa only [heq] using hx t ht)).mono
      (fun u hu => by simpa only [heq,mem_ofPred_eq] using hx u hu)
  rw [trace_series s b est t ht] at htime
  apply tail_deriv (WaveResolvent.linear F ha h1 1 (f*k)).toLinearMap
    (WaveCoefficients.factor f k • nonlinear s t k) _ _ (first_linear s k)
  exact htime.congr (fun u hu => congrFun (trace_series s b est u hu).symm k)
    (congrFun (trace_series s b est t ht).symm k)

/-- The same equation on the mixed measure. Off the integer atoms
both densities vanish. -/
theorem mixed (b : Bounds F ha h1 f (mu L) C M) (hs : WavePhase.Symmetric F e)
    (est : Estimate L f T (coeff s)) (hp : 0 < f) (hh : f ≤ H) (hL : 1 ≤ L)
    (hd : WaveTame.threshold F ha h1 H M ≤ D)
    (hr : 2 * exp (f/16) * terminal L ≤ radius D * mu L)
    (t : ℝ) (ht : t ≤ 0) (k : ℝ) :
    let v := fun u => GraphFront.lower F (Nat.le_succ 1)
      (waveMode (coeff s) (amplitude L f u) k)
    HasDerivWithinAt v
      (WaveResolvent.linear F ha h1 1 (f*k) (v t) +
        (Complex.I * ((f*k:ℝ):ℂ)) • Mixed.assemble 0 (nonlinear s t) k) (Iic 0) t := by
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hk
    simp only [Mixed.integers_apply,waveMode,Mixed.assemble_int]
    exact equation s b hs est hp hh hL hd hr t ht j
  · simp only [waveMode,Mixed.assemble,dite_eq_right hk,Pi.zero_apply,map_zero,smul_zero,add_zero]
    exact (hasDerivAt_const t (0 : Space F 1)).hasDerivWithinAt

end Equation

section Synthesis
open WaveEndpoint (Fourier)

variable {F : Front}

def exponential (k : ℤ) (x : ℝ) := Complex.exp (((k:ℝ)*x:ℝ) * Complex.I)

theorem unit (k : ℤ) (x : ℝ) : ‖exponential k x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem exponential_deriv (k : ℤ) (x : ℝ) :
    HasDerivAt (exponential k) (exponential k x * (k * Complex.I)) x := by
  have h := ((((hasDerivAt_id' x).const_mul (k:ℝ)).ofReal_comp).mul_const Complex.I).cexp
  simp only [mul_one,Complex.ofReal_intCast] at h
  exact h

/-- A vertical evaluation of an absolutely summable Fourier series. -/
theorem fourier_norm (a : Fourier F) :
    Summable (fun k => ‖a k‖) ∧ (∑' k, ‖a k‖) = ‖a‖ := by
  refine ⟨by simpa only [ENNReal.toReal_one,Real.rpow_one] using a.memℓp.summable (by simp),?_⟩
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp only [ENNReal.toReal_one,Real.rpow_one,div_one]

def term (x y : ℝ) (a : Fourier F) (k : ℤ) :=
  exponential k x * evalJet F 1 y (a k)

theorem term_le (x y : ℝ) (a : Fourier F) (k : ℤ) :
    ‖term x y a k‖ ≤ ‖evalJet F 1 y‖ * ‖a k‖ := by
  rw [term,norm_mul,unit,one_mul]
  exact (evalJet F 1 y).le_opNorm _

theorem term_sum (x y : ℝ) (a : Fourier F) :
    Summable (fun k => ‖term x y a k‖) :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (term_le x y a)
    ((fourier_norm a).1.mul_left _)

def evaluation (F : Front) (x y : ℝ) : Fourier F →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => ∑' k, term x y a k
      map_add' := by
        intro a b
        rw [← (term_sum x y a).of_norm.tsum_add (term_sum x y b).of_norm]
        apply tsum_congr
        intro k
        change exponential k x * evalJet F 1 y (a k + b k) = _
        rw [map_add,mul_add]
        rfl
      map_smul' := by
        intro c a
        change _ = c • ∑' k, term x y a k
        rw [← (term_sum x y a).of_norm.tsum_const_smul]
        apply tsum_congr
        intro k
        change exponential k x * evalJet F 1 y (c • a k) = c • term x y a k
        rw [map_smul,mul_smul_comm]
        rfl }
    ‖evalJet F 1 y‖ (by
      intro a
      refine (norm_tsum_le_tsum_norm (term_sum x y a)).trans ?_
      refine ((term_sum x y a).tsum_le_tsum (term_le x y a)
        ((fourier_norm a).1.mul_left _)).trans_eq ?_
      rw [tsum_mul_left,(fourier_norm a).2])

/-- If the derivative coefficients are summable, then all nonconstant
coefficients are summable as well. Treat the constant separately. -/
theorem summable_of_derivative {w : ℤ → ℂ}
    (h : Summable (fun k : ℤ => ‖(k:ℂ) * w k‖)) :
    Summable (fun k => ‖w k‖) := by
  have hz : Summable (fun k : ℤ => if k = 0 then ‖w 0‖ else (0:ℝ)) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk => ite_eq_right (by simpa using hk)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (h.add hz)
  intro k
  by_cases hk : k = 0
  · subst k
    rw [ite_eq_left (rfl : (0:ℤ) = 0)]
    exact le_add_of_nonneg_left (norm_nonneg _)
  rw [ite_eq_right hk,add_zero,norm_mul]
  have hn : 1 ≤ |k| := by have := abs_pos.mpr hk; omega
  apply le_mul_of_one_le_left (norm_nonneg _)
  rw [Complex.norm_intCast]
  exact_mod_cast hn

def synth (w : ℤ → ℂ) (x : ℝ) := ∑' k, exponential k x * w k

theorem synth_deriv {w : ℤ → ℂ}
    (h : Summable (fun k : ℤ => ‖(k:ℂ) * w k‖)) (x : ℝ) :
    HasDerivAt (synth w) (∑' k : ℤ, exponential k x * (k * Complex.I) * w k) x := by
  refine hasDerivAt_tsum (g := fun k y => exponential k y * w k)
    (g' := fun k y => exponential k y * (k * Complex.I) * w k)
    h (fun k y => (exponential_deriv k y).mul_const (w k)) ?_ (y₀ := 0) ?_ x
  · intro k y
    simp only [norm_mul,unit,Complex.norm_I,one_mul,mul_one,le_refl]
  · exact Summable.of_norm_bounded (summable_of_derivative h)
      (fun k => by rw [norm_mul,unit,one_mul])

theorem horizontal (x y : ℝ) (a : Fourier F) (w : ℤ → ℂ)
    {f : ℝ} (hf : 0 < f)
    (h : ∀ k : ℤ, evalJet F 1 y (a k) = Complex.I * ((f*k:ℝ):ℂ) * w k) :
    Summable (fun k => ‖w k‖) ∧ DifferentiableAt ℝ (synth w) x ∧
      evaluation F x y a = (f:ℂ) * deriv (synth w) x := by
  have hd : Summable (fun k : ℤ => ‖(k:ℂ) * w k‖) := by
    apply ((term_sum x y a).mul_left f⁻¹).congr
    intro k
    simp only [term,norm_mul,unit,one_mul,h,Complex.norm_I,Complex.ofReal_mul,
      Complex.norm_real,Real.norm_of_nonneg hf.le,Complex.ofReal_intCast]
    field_simp
  have hx := synth_deriv hd x
  refine ⟨summable_of_derivative hd,hx.differentiableAt,?_⟩
  change (∑' k, term x y a k) = _
  rw [hx.deriv,← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [term,h,Complex.ofReal_mul,Complex.ofReal_intCast]
  ring

end Synthesis

section Physical
open WaveEndpoint (Fourier row)

variable {α f L H C T D : ℝ} {ha : 0 < α} {h1 : α < 1}
  {F : Front} {he : F.ε ≤ 1/10} {hl : 0 ≤ f} {e : Space F 0}
  {M : ℕ → ℝ} (s : Series F he ha h1 f (mu L) hl e)

def potential (t y : ℝ) (k : ℤ) : ℂ :=
  linearSymbol F α |f*k| 0 (trace s t k) y + evalJet F 1 y (nonlinear s t k)

theorem linear_eval (u : Space F 1) {y : ℝ} (hy : y ∈ both F) (κ : ℝ) :
    evalJet F 1 y (WaveResolvent.linear F ha h1 1 κ u) =
      Complex.I * (κ:ℂ) * linearSymbol F α |κ| 0 u y := by
  unfold WaveResolvent.linear
  by_cases hκ : 0 < κ
  · rw [ite_eq_left hκ,abs_of_pos hκ,symbol_eval ha h1 hκ.le 0 u hy]
  have hn := not_lt.mp hκ
  rw [ite_eq_right hκ,abs_of_nonpos hn]
  change evalJet F 1 y (-(GraphFront.graphOperator F ha h1 1 (-κ) 0 u)) = _
  rw [map_neg,
    symbol_eval ha h1 (neg_nonneg.mpr hn) 0 u hy,Complex.ofReal_neg]
  ring

theorem potential_eval (t : ℝ) {y : ℝ} (hy : y ∈ both F) (k : ℤ) :
    evalJet F 1 y (WaveResolvent.linear F ha h1 1 (f*k) (trace s t k) +
      WaveCoefficients.factor f k • nonlinear s t k) =
      Complex.I * ((f*k:ℝ):ℂ) * potential s t y k := by
  have hm (a : ℂ) (u : Space F 1) : evalJet F 1 y (a • u) = a * evalJet F 1 y u := by
    rw [evalJet_apply,evalJet_apply,GraphEnergy.toFun,GraphEnergy.toFun,
      Compactness.rep_of_mem _ hy,Compactness.rep_of_mem _ hy,map_smul]
    rfl
  rw [map_add,linear_eval (ha := ha) (h1 := h1) _ hy,hm,potential,mul_add]
  rfl

/-- The differentiated sequence lies in the full ℓ¹ space. The estimate
for each individual mode alone would not suffice for the next step. -/
theorem time_derivative (b : Bounds F ha h1 f (mu L) C M) (hs : WavePhase.Symmetric F e)
    (est : Estimate L f T (coeff s)) (hp : 0 < f) (hh : f ≤ H) (hL : 1 ≤ L)
    (hd : WaveTame.threshold F ha h1 H M ≤ D)
    (hr : 2 * exp (f/16) * terminal L ≤ radius D * mu L)
    (t : ℝ) (ht : t ≤ 0) :
    ∃ V : Fourier F,
      (∀ k, V k = WaveResolvent.linear F ha h1 1 (f*k) (trace s t k) +
        WaveCoefficients.factor f k • nonlinear s t k) ∧
      ∀ x y, HasDerivWithinAt (fun u => zeta s L u x y)
        (evaluation F x y V) (Iic 0) t := by
  have hL' := zero_lt_one.trans_le hL
  have hμ : mu L ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold mu; positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hL)⟩
  have hrt : 0 < terminal L := by unfold terminal; positivity
  have htop : terminal L ∈ Ioc 0 (radius D * mu L) :=
    ⟨hrt,(le_mul_of_one_le_left hrt.le (by linarith [one_le_exp (show 0 ≤ f/16 by positivity)] : 1 ≤ 2 * exp (f/16))).trans hr⟩
  have heq (u : ℝ) : terminal L * exp (f * mu L * u) = amplitude L f u := by
    rw [amplitude,FirstScale.growth,div_eq_mul_inv,mu]
  obtain ⟨a,hdiff,ha'⟩ := WaveSummation.evolution (s.first hs) b hh hd hμ htop hp
    (terminal L) t hrt.le (by rw [heq]; exact amplitude_le hL' hp ht)
  simp only [heq] at hdiff ha'
  let R := row (s.first hs) b
  let m := FirstScale.growth f L * amplitude L f t
  have hder := (hdiff.mono (show Iic 0 ⊆ {u | amplitude L f u ≤ terminal L}
    from fun u hu => amplitude_le hL' hp hu)).sub
    ((amplitude_deriv L f t).smul_const (R 1)).hasDerivWithinAt
  refine ⟨a - m • R 1,?_,?_⟩
  · intro k
    change a k - m • s.Z 0 1 k = _
    rw [ha' k,trace_series s b est t ht,WaveSummation.field]
    change WaveResolvent.linear F ha h1 1 (f*k) (amplitude L f t • s.Z 0 1 k + trace s t k)
      + WaveCoefficients.factor f k • nonlinear s t k - m • s.Z 0 1 k = _
    rw [map_add,map_smul,first_linear,smul_smul,mul_comm (amplitude L f t)]
    unfold m
    abel
  intro x y
  have hv := (evaluation F x y).hasFDerivAt.comp_hasDerivWithinAt t hder
  have he (u : ℝ) (hu : u ≤ 0) :
      zeta s L u x y = evaluation F x y
        ((∑' n : ℕ, amplitude L f u ^ n • R n) - amplitude L f u • R 1) := by
    apply tsum_congr
    intro k
    change exponential k x * evalJet F 2 y (tail (amplitude L f u) (coeff s) k) =
      exponential k x * evalJet F 1 y (((∑' n : ℕ, amplitude L f u ^ n • row (s.first hs) b n) k)
        - amplitude L f u • s.Z 0 1 k)
    have hu' : amplitude L f u ∈ Icc 0 (terminal L) :=
      ⟨(amplitude_pos hL' f u).le,amplitude_le hL' hp hu⟩
    have eq := WaveEndpoint.fourier_apply (s.first hs) b hh hd hμ htop hp _ hu' k
    rw [eq]
    have eq' := congrFun (trace_series s b est u hu) k
    rw [WaveSummation.series,input] at eq'
    rw [eq',add_sub_cancel_left,trace,evalJet_apply,evalJet_apply]
    rfl
  exact hv.congr (fun u hu => he u hu) (he t ht)

/-- Pointwise physical-space equation and absolute convergence of the
potential at all times, including the endpoint and every y on either face. -/
theorem physical (b : Bounds F ha h1 f (mu L) C M) (hs : WavePhase.Symmetric F e)
    (est : Estimate L f T (coeff s)) (hp : 0 < f) (hh : f ≤ H) (hL : 1 ≤ L)
    (hd : WaveTame.threshold F ha h1 H M ≤ D)
    (hr : 2 * exp (f/16) * terminal L ≤ radius D * mu L)
    (t : ℝ) (ht : t ≤ 0) (x : ℝ) {y : ℝ} (hy : y ∈ both F) :
    Summable (fun k => ‖potential s t y k‖) ∧ DifferentiableAt ℝ (synth (potential s t y)) x ∧
      HasDerivWithinAt (fun u => zeta s L u x y)
        ((f:ℂ) * deriv (synth (potential s t y)) x) (Iic 0) t := by
  obtain ⟨a,ha',hdiff⟩ := time_derivative s b hs est hp hh hL hd hr t ht
  obtain ⟨hu,hx,he⟩ := horizontal x y a (potential s t y) hp
    (fun k => by rw [ha' k,potential_eval s t hy])
  exact ⟨hu,hx,(hdiff x y).congr_deriv he⟩

end Physical
end Gsqg.StripWaveEquation
