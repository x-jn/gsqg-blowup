module

public import Gsqg.KernelLinearCutoff
public import Gsqg.FirstScale
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Fourier multiplier of the linear periodic correction in Proposition 5.13

The phase on the strip of period P is exp(−iκr) with κ = λ_f n/N.
The coefficient e_κ is an integral, with no division by P. Repeated
integration by parts uses the actual period at every derivative order.
The first variation needs one derivative at every nonzero lattice mode.
The wave itself uses two derivatives only on the integer sublattice.
-/

noncomputable section

namespace Gsqg.FirstMultiplier

open MeasureTheory Set
open scoped ContDiff Real

variable {P κ l α c k : ℝ} {f : ℝ → ℝ}

def phase (κ x : ℝ) := Complex.exp (-Complex.I * (κ:ℂ) * x)

def coeff (P κ : ℝ) (f : ℝ → ℝ) :=
  ∫ x in Icc (-(P/2)) (P/2), (f x : ℂ) * phase κ x

theorem phase_continuous (κ : ℝ) : Continuous (phase κ) := by
  unfold phase
  fun_prop

theorem phase_norm (κ x : ℝ) : ‖phase κ x‖ = 1 := by
  rw [phase,show -Complex.I * (κ:ℂ) * x = (↑(-(κ*x)) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem phase_periodic {n : ℤ} (he : κ*P = (n:ℝ)*(2*π)) :
    Function.Periodic (phase κ) P := by
  intro x
  unfold phase
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  have h := congrArg Complex.ofReal he
  push_cast at h
  refine ⟨-n,?_⟩
  push_cast
  linear_combination -Complex.I * h

theorem lattice {N : ℕ} (hN : 0 < N) (hl : 0 < l) (n : ℤ) :
    Function.Periodic (phase (l*((n:ℝ)/N))) (2*π / (l/(N:ℝ))) := by
  apply phase_periodic (n := n)
  have hp : 0 < (N:ℝ) := by positivity
  field_simp

theorem phase_deriv (κ x : ℝ) :
    HasDerivAt (phase κ) (phase κ x * (-Complex.I * κ)) x := by
  have h : HasDerivAt (fun t : ℝ => -Complex.I * (κ:ℂ) * t)
      (-Complex.I * κ) x := by
    simpa only [mul_one, id_eq] using
      ((hasDerivAt_id (x : ℂ)).const_mul (-Complex.I * κ)).comp_ofReal
  exact h.cexp

private theorem parts {g : ℝ → ℝ} (hP : 0 < P) (hp : Function.Periodic f P)
    (hk : Function.Periodic (phase κ) P) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (g x) x) :
    coeff P κ g = Complex.I * κ * coeff P κ f := by
  let F := fun x => (f x : ℂ) * phase κ x
  let G := fun x => (g x : ℂ) * phase κ x
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hF : Continuous F := (Complex.continuous_ofReal.comp hf).mul (phase_continuous κ)
  have hG : Continuous G := (Complex.continuous_ofReal.comp hg).mul (phase_continuous κ)
  have hend : F (P/2) = F (-(P/2)) := by
    have he := hp (-(P/2))
    have hv := hk (-(P/2))
    rw [show -(P/2) + P = P/2 by ring] at he hv
    simp only [F, he, hv]
  have hD (x : ℝ) : HasDerivAt F (G x - Complex.I * κ * F x) x := by
    have h := (hd x).ofReal_comp.mul (phase_deriv κ x)
    convert h using 1
    unfold F G
    ring
  have hi : (∫ x in Icc (-(P/2)) (P/2), G x - Complex.I * κ * F x) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      (neg_le_self (by positivity : 0 ≤ P/2)), intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hD x) ((hG.sub (continuous_const.mul hF)).intervalIntegrable _ _),
      hend, sub_self]
  have hgF : IntegrableOn (fun x => Complex.I * κ * F x) (Icc (-(P/2)) (P/2)) :=
    ((continuous_const (y := Complex.I * κ)).mul hF).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_sub (hG.continuousOn.integrableOn_compact isCompact_Icc)
    hgF, integral_const_mul, sub_eq_zero] at hi
  exact hi

theorem iterated (hP : 0 < P) (hp : Function.Periodic f P)
    (hk : Function.Periodic (phase κ) P) (hf : ContDiff ℝ ∞ f) (i : ℕ) :
    coeff P κ (iteratedDeriv i f) = (Complex.I * κ)^i * coeff P κ f := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hp' : Function.Periodic (iteratedDeriv i f) P := by
      have he := iteratedDeriv_comp_add_const i f P
      rw [show (fun x => f (x+P)) = f from funext hp] at he
      exact fun x => (congrFun he x).symm
    have hd (x : ℝ) : HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i+1) f x) x := by
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv i (by simp) x).hasDerivAt
    rw [parts hP hp' hk (hf.continuous_iteratedDeriv (i+1) (by simp)) hd,
      ih, pow_succ']
    ring

/-- The horizontal hypotheses of (st:Eper) restricted to v=0. The constants
K are indexed by horizontal order, independently of P. -/
structure Trace (P α : ℝ) (f : ℝ → ℝ) (K : ℕ → ℝ) : Prop where
  periodic : Function.Periodic f P
  smooth : ContDiff ℝ ∞ f
  estimate : ∀ i : ℕ, ∀ x ∈ Icc (-(P/2)) (P/2),
    |iteratedDeriv i f x| ≤ K i * P ^ (-α-(i:ℝ))

variable {K : ℕ → ℝ}

theorem Trace.bound (h : Trace P α f K) (hP : 0 < P)
    (hk : Function.Periodic (phase κ) P) (i : ℕ) :
    |κ|^i * ‖coeff P κ f‖ ≤ K i * P ^ (1-α-(i:ℝ)) := by
  have hnorm : ‖coeff P κ (iteratedDeriv i f)‖ = |κ|^i * ‖coeff P κ f‖ := by
    rw [iterated hP h.periodic hk h.smooth, norm_mul, norm_pow, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [← hnorm, coeff]
  refine (norm_setIntegral_le_of_norm_le_const (C := K i * P ^ (-α-(i:ℝ)))
    measure_Icc_lt_top ?_).trans_eq ?_
  · intro x hx
    rw [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact h.estimate i x hx
  rw [Real.volume_real_Icc_of_le (by linarith), show P/2 - -(P/2) = P by ring,
    mul_assoc, ← Real.rpow_add_one hP.ne', show -α-(i:ℝ)+1 = 1-α-(i:ℝ) by ring]

theorem Trace.low (h : Trace P α f K) (hP : 0 < P) (hc : 0 < c) (hl : c ≤ l)
    (hk : Function.Periodic (phase (l*k)) P) :
    min 1 |k| * ‖coeff P (l*k) f‖ ≤ K 1 / c * P ^ (-α) := by
  have hv := h.bound hP hk 1
  rw [pow_one, Nat.cast_one, show 1-α-1 = -α by ring, abs_mul,
    abs_of_pos (hc.trans_le hl)] at hv
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul hl (min_le_right 1 |k|) (by positivity) (hc.trans_le hl).le)
    (norm_nonneg _)).trans hv

theorem Trace.high (h : Trace P α f K) (hP : 0 < P) (hc : 0 < c) (hl : c ≤ l)
    (hk : Function.Periodic (phase (l*k)) P) (hh : 1 ≤ |k|) :
    ‖coeff P (l*k) f‖ ≤ K 2 / c^2 * P ^ (-1-α) := by
  have hv := h.bound hP hk 2
  have he : c ≤ |l*k| := by
    rw [abs_mul, abs_of_pos (hc.trans_le hl)]
    exact hl.trans (le_mul_of_one_le_right (hc.trans_le hl).le hh)
  rw [show 1-α-(↑(2:ℕ):ℝ) = -1-α by push_cast; ring] at hv
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (c^2)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le he 2) (norm_nonneg _)).trans hv

open Gsqg.KernelLinearCutoff (scalar)
open Gsqg.TruncatedDrift (Window)

variable {ρ : ℝ → ℝ}

/-- Suppress the zero output before using the singular symbol. -/
def difference (ρ : ℝ → ℝ) (α P l k : ℝ) (f : ℝ → ℝ) : ℂ :=
  if k = 0 then 0 else (scalar ρ α (P/8) (l*k) : ℂ) + coeff P (l*k) f

@[simp] theorem difference_zero (ρ : ℝ → ℝ) (α P l : ℝ) (f : ℝ → ℝ) :
    difference ρ α P l 0 f = 0 := ite_eq_left rfl

theorem Trace.nonneg (h : Trace P α f K) (hP : 0 < P) (i : ℕ) : 0 ≤ K i :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans
    (h.estimate i 0 ⟨by linarith,by positivity⟩)) (by positivity)

private theorem scale (hP : 0 < P) (C β : ℝ) :
    C * (P/8)^β = C / 8^β * P^β := by
  rw [Real.div_rpow hP.le (by norm_num : (0:ℝ) ≤ 8)]
  ring

/-- Weighted scalar difference for all frequencies of the remainder.
In particular 0 < |k| < 1 uses only the factor |k| at the same mode. -/
theorem low_difference (hw : Window ρ) (hs : ContDiff ℝ ∞ ρ)
    (he : ∀ x, ρ (-x) = ρ x) (hα : 0 < α) (h₁ : α < 1) (hc : 0 < c) (K : ℕ → ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ P l k f, 64 ≤ P → c ≤ l → Trace P α f K →
      Function.Periodic (phase (l*k)) P →
      min 1 |k| * ‖difference ρ α P l k f‖ ≤ A * P ^ (-α) := by
  obtain ⟨C,hC,h⟩ := KernelLinearCutoff.dx_scalar hw hs he hα h₁
  refine ⟨(C / 8 ^ (-α) + |K 1|) / c, by positivity, ?_⟩
  intro P l k f hP hl hf hk
  have hp : 0 < P := by linarith
  by_cases hz : k = 0
  · rw [hz, difference_zero, norm_zero, mul_zero]
    positivity
  have hu := (h (P/8) (l*k) (by linarith)).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
  rw [scale hp C (-α),abs_mul,abs_of_pos (hc.trans_le hl)] at hu
  have hv : min 1 |k| * |scalar ρ α (P/8) (l*k)| ≤
      C / 8 ^ (-α) / c * P ^ (-α) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hl (min_le_right 1 |k|) (by positivity) (hc.trans_le hl).le)
      (abs_nonneg _)).trans hu
  rw [difference,ite_eq_right hz]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,mul_add,add_div,add_mul]
  exact add_le_add hv ((hf.low hp hc hl hk).trans
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_abs_self _) hc.le) (by positivity)))

theorem high_cutoff (hc : 0 < c) (hl : c ≤ l) (hp : 0 < P) (hP : 8 / c^2 ≤ P)
    (hh : 1 ≤ |k|) : Real.sqrt (P/8) ≤ |l*k| * (P/8) := by
  have he : c ≤ |l*k| := by
    rw [abs_mul, abs_of_pos (hc.trans_le hl)]
    exact hl.trans (le_mul_of_one_le_right (hc.trans_le hl).le hh)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ P/8))
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hd : 1 ≤ c^2 * (P/8) := by
    rw [div_le_iff₀ (by positivity)] at hP
    linarith
  rw [mul_pow,pow_two (P/8),← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hd

/-- The first wave has only integer frequencies and its zero coefficient
vanishes. Hence two integrations by parts are available here. -/
theorem high_difference (hw : Window ρ) (hs : ContDiff ℝ ∞ ρ)
    (he : ∀ x, ρ (-x) = ρ x) (hα : 0 < α) (h₁ : α < 1) (hc : 0 < c) (K : ℕ → ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ P l k f, 64 ≤ P → 8 / c^2 ≤ P → c ≤ l → Trace P α f K →
      Function.Periodic (phase (l*k)) P → 1 ≤ |k| →
      ‖difference ρ α P l k f‖ ≤ A * P ^ (-1-α) := by
  obtain ⟨C,hC,h⟩ := KernelLinearCutoff.high_scalar hw hs he hα h₁
  refine ⟨C / 8 ^ (-1-α) + |K 2| / c^2, by positivity, ?_⟩
  intro P l k f hP hd hl hf hk hh
  have hp : 0 < P := by linarith
  have hz : k ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hh)
  have hu := h (P/8) (l*k) (by linarith) (high_cutoff hc hl hp hd hh)
  rw [scale hp C (-1-α)] at hu
  rw [difference,ite_eq_right hz,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact hu
  exact (hf.high hp hc hl hk hh).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _)) (by positivity))

/-- Both size conditions on P follow from the original rounded wave count.
The bound on the physical frequency used here is its upper bound. -/
theorem period_large (hα : 0 < α) (h₁ : α < 1) (c A : ℝ) :
    ∀ᶠ L : ℝ in Filter.atTop, ∀ l ∈ Ioc 0 A,
      let P := 2*π / (l/(FirstScale.waveCount α L:ℝ))
      64 ≤ P ∧ 8/c^2 ≤ P := by
  filter_upwards [Filter.eventually_ge_atTop (2:ℝ),
    Filter.eventually_ge_atTop (max 64 (8/c^2)*A)] with L hL hA
  intro l hl P
  have hN := (FirstScale.waveCount_bounds hα h₁ hL).2.1
  have hp : 0 < (FirstScale.waveCount α L:ℝ) := by linarith
  rw [← max_le_iff]
  unfold P
  rw [div_div_eq_mul_div,le_div_iff₀ hl.1]
  exact (mul_le_mul_of_nonneg_left hl.2 (by positivity)).trans
    (hA.trans (hN.trans (le_mul_of_one_le_left hp.le (by linarith [Real.pi_gt_three]))))

section Output

open VerticalJet (domain Jet)
open KernelDomain (Data height moment)
open KernelInfinity (pairing)
open StarProduct (synth)

variable {μ : Measure ℝ} [SigmaFinite μ] {ε Q y : ℝ} {m : ℕ}
    {q : ℝ → ℂ} {Z : ℝ → Jet (domain ε) m}

private theorem on_period (P : ℝ) (f : ℝ → ℝ) (a : ℝ → ℂ) :
    (fun r => (↑((Icc (-(P/2)) (P/2)).indicator f r) : ℂ) * a r) =
    (Icc (-(P/2)) (P/2)).indicator (fun r => (f r : ℂ) * a r) := by
  funext r
  by_cases hr : r ∈ Icc (-(P/2)) (P/2) <;> simp [hr]

/-- The q=0 term of the level integral. The first summand is constant
in x and y. The second has precisely the rank-one coefficient in Step 2.
The frequency measure may in particular be the first lattice. -/
theorem linear_formula (hf : Continuous f)
    (h : Data μ α l y q Q Z) (hzero : (∫ t in domain ε, q t) = 0) (P x : ℝ) :
    let V := fun k => Multilinear.phase (k*x) * coeff P (l*k) f * pairing q (Z k)
    Integrable V μ ∧
      (∫ r in Icc (-(P/2)) (P/2), (f r : ℂ) *
          ∫ t in domain ε, -q t * ↑(height μ l x y Z (r,t))) =
        (∫ r in Icc (-(P/2)) (P/2), (f r : ℂ)) * moment ε q + ∫ k, V k ∂μ := by
  intro V
  let S := Icc (-(P/2)) (P/2)
  let F := S.indicator f
  have hi : Integrable F :=
    hf.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have ha : Integrable (fun k => pairing q (Z k)) μ :=
    (KernelDomain.pairingCLM ε m h.continuous h.bound).integrable_comp
      (h.graph.integrable le_rfl)
  have hphase (k : ℝ) :
      (∫ r, Multilinear.phase (-(l*k*r)) * ↑(F r)) = coeff P (l*k) f := by
    rw [coeff, ← integral_indicator measurableSet_Icc, ← on_period]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    dsimp only [F,S,Multilinear.phase,phase]
    rw [mul_comm]
    push_cast
    congr 2
    ring
  have hs := KernelDomain.scalar_inversion hi ha l x
  have hz (r : ℝ) := KernelDomain.pairing_synthesis h.continuous h.bound
    (h.graph.integrable le_rfl) (x-l*r)
  simp_rw [← hz, hphase] at hs
  refine ⟨hs.2.1, ?_⟩
  have ht : IntegrableOn (fun r => (f r : ℂ) * pairing q (synth μ Z (x-l*r))) S := by
    rw [← integrable_indicator_iff measurableSet_Icc]
    rw [← on_period]
    exact hs.1
  have hu : IntegrableOn (fun r => (f r : ℂ) * moment ε q) S :=
    (hf.integrableOn_Icc.integrable.ofReal (𝕜 := ℂ)).mul_const _
  simp_rw [h.vertical_identity hzero x,mul_add]
  rw [integral_add hu ht, integral_mul_const, ← hs.2.2]
  rw [← integral_indicator (f := fun r =>
    (f r : ℂ) * pairing q (synth μ Z (x-l*r))) measurableSet_Icc, ← on_period]

end Output

/-- Horizontal slice of P⁻ᵅ E₁(r/P,v/P) at v=0. -/
def dilate (f : ℝ → ℝ) (P α x : ℝ) := P^(-α) * f (P⁻¹*x)

/-- The constants controlling the traces are independent of the period. -/
theorem trace_scaled (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1) (α : ℝ) :
    ∃ K, ∀ P > 0, Trace P α (dilate f P α) K := by
  choose K hK using fun i : ℕ =>
    (isCompact_Icc (a := -(1/2:ℝ)) (b := 1/2)).exists_bound_of_continuousOn
      (hf.continuous_iteratedDeriv i (by simp)).continuousOn
  refine ⟨K, fun P hP => ⟨?_,?_,?_⟩⟩
  · intro x
    rw [dilate,dilate,mul_add,inv_mul_cancel₀ hP.ne',hp (P⁻¹*x)]
  · exact contDiff_const.mul (hf.comp (show ContDiff ℝ ∞ (fun t => P⁻¹*t) by fun_prop))
  intro i x hx
  have hx' : P⁻¹*x ∈ Icc (-(1/2:ℝ)) (1/2) := by
    rw [inv_mul_eq_div,mem_Icc,le_div_iff₀ hP,div_le_iff₀ hP]
    constructor <;> linarith [hx.1,hx.2]
  have hh := hK i _ hx'
  rw [Real.norm_eq_abs] at hh
  have he : P^(-α-(i:ℝ)) = P^(-α)*(P⁻¹)^i := by
    rw [Real.rpow_sub hP, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  unfold dilate
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul (n := i) (hf.of_le (by simp)),
    he,abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hP _),
    abs_of_pos (pow_pos (inv_pos.mpr hP) _), ← mul_assoc,mul_comm (K i)]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

open Filter in
/-- Both estimates at the same threshold and for the same physical
coefficients. The low bound covers fractional modes of either sign. -/
theorem physical (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1)
    (hw : Window ρ) (hs : ContDiff ℝ ∞ ρ) (he : ∀ x, ρ (-x) = ρ x)
    (hα : 0 < α) (h₁ : α < 1) (hc : 0 < c) (A : ℝ) :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧
    ∀ᶠ L : ℝ in atTop, ∀ l ∈ Icc c A, ∀ n : ℤ,
      let N := FirstScale.waveCount α L
      let k := (n:ℝ)/N
      let P := 2*π / (l/(N:ℝ))
      let e := difference ρ α P l k (dilate f P α)
      min 1 |k| * ‖e‖ ≤ B * P ^ (-α) ∧
      (1 ≤ |k| → ‖e‖ ≤ D * P ^ (-1-α)) := by
  obtain ⟨K, hK⟩ := trace_scaled hf hp α
  obtain ⟨B,hB,hb⟩ := low_difference hw hs he hα h₁ hc K
  obtain ⟨D,hD,hd⟩ := high_difference hw hs he hα h₁ hc K
  refine ⟨B,D,hB,hD,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),period_large hα h₁ c A] with L hL hP
  intro l hl n N k P e
  have hu := hc.trans_le hl.1
  have hN : 0 < N := (FirstScale.first_amplitude_pos hα h₁ hL hu).1
  have hv : 64 ≤ P ∧ 8/c^2 ≤ P := hP l ⟨hu,hl.2⟩
  have ht := hK P (by linarith [hv.1])
  have hh := lattice hN hu n
  exact ⟨hb P l k _ hv.1 hl.1 ht hh, hd P l k _ hv.1 hv.2 hl.1 ht hh⟩

end Gsqg.FirstMultiplier
