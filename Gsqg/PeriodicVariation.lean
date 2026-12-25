module

public import Gsqg.GraphAC
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

/-!
# Operator-norm variation of the period map after Lemma 4.1

Solve the fundamental matrix equation on the operator space. For a
continuous modulation V and generator A + δV, the difference quotient
at δ = 0 has an exact integral formula. Its error is bounded by a
constant times |δ| on a fixed period. We retain the order of all factors.
-/

noncomputable section
open Set Filter MeasureTheory NormedSpace
open scoped Topology Interval

namespace Gsqg.PeriodicVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

open GraphAC (Propagator propagator_exists)

omit [CompleteSpace E] in
theorem restrict {V : ℝ → Op E} {Φ : ℝ → ℝ → Op E} {a b c d : ℝ}
    (h : Propagator V a b Φ) (hs : Icc c d ⊆ Icc a b) : Propagator V c d Φ :=
  ⟨h.continuous.mono hs,fun u hu => h.initial u (hs hu),
    fun u hu t ht => (h.deriv u (hs hu) t (hs ht)).mono hs⟩

/-- Consistency on overlapping symmetric intervals gives a two-sided
fundamental solution with a strong operator-norm derivative for all t. -/
theorem global_solution {V : ℝ → Op E} (hV : Continuous V) :
    ∃ X : ℝ → Op E, X 0 = 1 ∧ ∀ t, HasDerivAt X (V t * X t) t := by
  choose Φ hΦ using fun R : ℝ =>
    propagator_exists (hV.continuousOn (s := Icc (-R) R))
  let X := fun t : ℝ => Φ (|t|+1) t 0
  have hloc (t R : ℝ) (ht : |t| ≤ R) : X t = Φ R t 0 := by
    have ha : Icc (-|t|) |t| ⊆ Icc (-R) R := Icc_subset_Icc (neg_le_neg ht) ht
    have hb : Icc (-|t|) |t| ⊆ Icc (-(|t|+1)) (|t|+1) :=
      Icc_subset_Icc (neg_le_neg (by linarith)) (by linarith)
    exact (restrict (hΦ R) ha).unique (restrict (hΦ _) hb)
      ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩ ⟨neg_abs_le _,le_abs_self _⟩
  refine ⟨X,(hΦ _).initial _ (by simp),?_⟩
  intro t
  let R := |t|+1
  have ht : |t| < R := lt_add_one _
  have hm : Icc (-R) R ∈ 𝓝 t := Icc_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2
  have h0 : 0 ∈ Icc (-R) R := by have := (abs_nonneg t).trans ht.le; exact ⟨by linarith,this⟩
  have hd := ((hΦ R).deriv 0 h0 t (mem_of_mem_nhds hm)).hasDerivAt hm
  rw [hloc t R ht.le]
  exact hd.congr_of_eventuallyEq (by
    filter_upwards [hm] with u hu
    exact hloc u R (abs_le.mpr hu))

variable {A : Op E} {V : ℝ → Op E} {M : ℝ → ℝ → Op E} {T : ℝ}

structure Evolution (A : Op E) (V : ℝ → Op E) (M : ℝ → ℝ → Op E) : Prop where
  modulation : Continuous V
  initial : ∀ δ, M δ 0 = 1
  equation : ∀ δ t, HasDerivAt (M δ) ((A + δ • V t) * M δ t) t

theorem exists_evolution (A : Op E) (hV : Continuous V) : ∃ M, Evolution A V M := by
  choose M h₀ hd using fun δ : ℝ => global_solution (V := fun t => A + δ • V t)
    (by fun_prop)
  exact ⟨M,hV,h₀,hd⟩

namespace Evolution

variable (h : Evolution A V M)

include h

omit [CompleteSpace E] in
theorem continuous (δ : ℝ) : Continuous (M δ) :=
  continuous_iff_continuousAt.mpr fun t => (h.equation δ t).continuousAt

theorem differentiated (δ T t : ℝ) :
    HasDerivAt (fun s => exp ((T-s) • A) * M δ s)
      (δ • (exp ((T-t) • A) * V t * M δ t)) t := by
  have he := (hasDerivAt_exp_smul_const A (T-t)).scomp t ((hasDerivAt_id' t).const_sub T)
  refine (he.mul (h.equation δ t)).congr_deriv ?_
  simp only [Function.comp_apply,neg_smul,one_smul,neg_mul,add_mul,mul_add,
    smul_mul_assoc,mul_smul_comm,mul_assoc,neg_add_cancel_left]

theorem duhamel (δ T : ℝ) :
    M δ T - exp (T • A) = δ • ∫ t in (0:ℝ)..T, exp ((T-t) • A) * V t * M δ t := by
  have he : Continuous (fun t : ℝ => exp ((T-t) • A)) := by
    have hg : Continuous (fun r : ℝ => exp (r • A)) :=
      continuous_iff_continuousAt.mpr fun r => (hasDerivAt_exp_smul_const A r).continuousAt
    exact hg.comp (continuous_const.sub continuous_id')
  have hi := (continuous_const (y := δ)).smul ((he.mul h.modulation).mul (h.continuous δ))
  have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h.differentiated δ T t) (hi.intervalIntegrable (0:ℝ) T (μ := volume))
  simpa only [sub_zero,sub_self,h.initial,zero_smul,exp_zero,one_mul,mul_one,
    intervalIntegral.integral_smul] using hs.symm

theorem zero (t : ℝ) : M 0 t = exp (t • A) := by
  exact sub_eq_zero.mp (by rw [h.duhamel,zero_smul])

def kernel (M : ℝ → ℝ → Op E) (V : ℝ → Op E) (T δ t : ℝ) :=
  M 0 (T-t) * V t * M δ t

theorem identity (δ T : ℝ) :
    M δ T - M 0 T = δ • ∫ t in (0:ℝ)..T, kernel M V T δ t := by
  simp only [kernel,h.zero]
  exact h.duhamel δ T

omit [CompleteSpace E] in
theorem kernel_continuous (T δ : ℝ) : Continuous (kernel M V T δ) :=
  (((h.continuous 0).comp (continuous_const.sub continuous_id')).mul h.modulation).mul
    (h.continuous δ)

omit [CompleteSpace E] in
/-- Uniform control on one period, including both signs of δ. -/
theorem bounded (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ t ∈ Icc 0 T, ‖V t‖ ≤ C) ∧
      ∀ δ : ℝ, |δ| ≤ 1 → ∀ t ∈ Icc 0 T, ‖M δ t‖ ≤ C := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.modulation.continuousOn (s := Icc 0 T))
  have hd := (norm_nonneg _).trans (hD 0 (left_mem_Icc.mpr hT))
  let K := ‖A‖+D
  have hk : 0 ≤ K := add_nonneg (norm_nonneg _) hd
  refine ⟨max D (‖(1:Op E)‖ * Real.exp (K*T)),le_max_of_le_left hd,
    fun t ht => le_max_of_le_left (hD t ht),?_⟩
  intro δ hδ t ht
  have hb (u : ℝ) (hu : u ∈ Ico 0 T) :
      ‖(A + δ • V u) * M δ u‖ ≤ K * ‖M δ u‖ + 0 := by
    rw [add_zero]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add (le_refl _)
      ((mul_le_of_le_one_left (norm_nonneg _) hδ).trans (hD u (Ico_subset_Icc_self hu)))
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (h.continuous δ).continuousOn
    (fun u _ => (h.equation δ u).hasDerivWithinAt)
    (le_of_eq (congrArg norm (h.initial δ))) hb t ht
  rw [gronwallBound_ε0,sub_zero] at hg
  exact le_max_of_le_right (hg.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hk)) (norm_nonneg _)))

variable {C : ℝ}

omit h [CompleteSpace E] in
theorem kernel_bound (hC : 0 ≤ C) (hv : ∀ t ∈ Icc 0 T, ‖V t‖ ≤ C)
    (hm : ∀ δ : ℝ, |δ| ≤ 1 → ∀ t ∈ Icc 0 T, ‖M δ t‖ ≤ C)
    {r : ℝ} (hr : r ∈ Icc 0 T) {t : ℝ} (ht : t ∈ Icc 0 r) :
    ‖M 0 (r-t) * V t‖ ≤ C*C :=
  (norm_mul_le _ _).trans (mul_le_mul
    (hm 0 (by norm_num) _ ⟨sub_nonneg.mpr ht.2,(sub_le_self _ ht.1).trans hr.2⟩)
    (hv _ ⟨ht.1,ht.2.trans hr.2⟩) (norm_nonneg _) hC)

theorem linear_bound (hC : 0 ≤ C) (hv : ∀ t ∈ Icc 0 T, ‖V t‖ ≤ C)
    (hm : ∀ δ : ℝ, |δ| ≤ 1 → ∀ t ∈ Icc 0 T, ‖M δ t‖ ≤ C)
    {δ : ℝ} (hδ : |δ| ≤ 1) {r : ℝ} (hr : r ∈ Icc 0 T) :
    ‖M δ r - M 0 r‖ ≤ |δ| * (C*C*C*T) := by
  rw [h.identity,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C*C*C) ?_).trans ?_
  swap
  · rw [sub_zero,abs_of_nonneg hr.1]
    exact mul_le_mul_of_nonneg_left hr.2 (by positivity)
  intro t ht
  rw [uIoc_of_le hr.1] at ht
  exact (norm_mul_le _ _).trans (mul_le_mul (kernel_bound hC hv hm hr (Ioc_subset_Icc_self ht))
    (hm δ hδ t ⟨ht.1.le,ht.2.trans hr.2⟩) (norm_nonneg _) (by positivity))

/-- Estimate the difference of the integrals before dividing by δ.
In particular, the resulting remainder in the original propagator
is quadratic in operator norm. -/
theorem first_order (hT : 0 ≤ T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ δ : ℝ, |δ| ≤ 1 →
      ‖(∫ t in (0:ℝ)..T, kernel M V T δ t) -
        (∫ t in (0:ℝ)..T, kernel M V T 0 t)‖ ≤ |δ| * L := by
  obtain ⟨C,hC,hv,hm⟩ := h.bounded hT
  refine ⟨C*C*(C*C*C*T)*T,by positivity,?_⟩
  intro δ hδ
  rw [← intervalIntegral.integral_sub
    ((h.kernel_continuous T δ).intervalIntegrable _ _)
    ((h.kernel_continuous T 0).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := C*C*(|δ| * (C*C*C*T))) ?_).trans ?_
  swap
  · rw [sub_zero,abs_of_nonneg hT]
    exact le_of_eq (by ring)
  intro t ht
  rw [uIoc_of_le hT] at ht
  rw [kernel,kernel,← mul_sub]
  have ht' : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
  exact (norm_mul_le _ _).trans (mul_le_mul
    (kernel_bound hC hv hm (right_mem_Icc.mpr hT) ht')
    (h.linear_bound hC hv hm hδ ht') (norm_nonneg _) (by positivity))

theorem quadratic (hT : 0 ≤ T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ δ : ℝ, |δ| ≤ 1 →
      ‖M δ T - M 0 T - δ • (∫ t in (0:ℝ)..T, kernel M V T 0 t)‖ ≤ |δ|^2 * L := by
  obtain ⟨L,hL,hb⟩ := h.first_order hT
  refine ⟨L,hL,fun δ hδ => ?_⟩
  rw [h.identity,← smul_sub,norm_smul,Real.norm_eq_abs,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb δ hδ) (abs_nonneg _)

/-- First variation with an arbitrary continuous operator coefficient,
so the cosine case needs no separate small-parameter argument. -/
theorem variation (hT : 0 ≤ T) :
    HasDerivAt (fun δ => M δ T) (∫ t in (0:ℝ)..T, M 0 (T-t) * V t * M 0 t) 0 := by
  obtain ⟨L,hL,hb⟩ := h.first_order hT
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun δ : ℝ => |δ| * L) (𝓝[≠] 0) (𝓝 0) := by
    have ht : Continuous (fun δ : ℝ => |δ| * L) := by fun_prop
    simpa using (ht.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[≠] 0, |δ| < 1 :=
    ((continuous_abs.tendsto (0:ℝ)).eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hsmall,self_mem_nhdsWithin] with δ hδ hne
  rw [zero_add,h.identity,inv_smul_smul₀ (show δ ≠ 0 from hne)]
  exact hb δ hδ.le

end Evolution

/-- Cosine modulation at twice the natural frequency. The resulting
period map and its variation use the same global fundamental solution. -/
theorem resonance (A B : Op E) {ω : ℝ} (hω : 0 < ω) :
    let T := Real.pi / ω
    ∃ M : ℝ → ℝ → Op E, (∀ δ, M δ 0 = 1) ∧
      (∀ δ t, HasDerivAt (M δ) ((A + (δ * Real.cos (2*ω*t)) • B) * M δ t) t) ∧
      (∀ t, M 0 t = exp (t • A)) ∧
      HasDerivAt (fun δ => M δ T)
        (∫ t in (0:ℝ)..T, Real.cos (2*ω*t) • (M 0 (T-t) * B * M 0 t)) 0 := by
  intro T
  let V := fun t : ℝ => Real.cos (2*ω*t) • B
  have hc : Continuous V := by unfold V; fun_prop
  obtain ⟨M,h⟩ := exists_evolution A hc
  refine ⟨M,h.initial,fun δ t => ?_,h.zero,?_⟩
  · rw [mul_smul]
    exact h.equation δ t
  simpa only [V,mul_smul_comm,smul_mul_assoc] using
    h.variation (show 0 ≤ T from (div_pos Real.pi_pos hω).le)

section Floquet

variable {X Y : ℝ → Op E} {B : Op E} {ω δ ξ : ℝ} {v : E}

theorem unique (hV : Continuous V)
    (hx : ∀ t, HasDerivAt X (V t * X t) t)
    (hy : ∀ t, HasDerivAt Y (V t * Y t) t)
    (h₀ : X 0 = Y 0) (t : ℝ) : X t = Y t := by
  obtain ⟨Φ,hΦ⟩ := propagator_exists (hV.continuousOn (s := Icc (-|t|) |t|))
  have h0 : 0 ∈ Icc (-|t|) |t| := ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  have ht : t ∈ Icc (-|t|) |t| := ⟨neg_abs_le _,le_abs_self _⟩
  have hrep (Z : ℝ → Op E) (hz : ∀ t, HasDerivAt Z (V t * Z t) t) (x : E) :
      Z t x = Φ t 0 (Z 0 x) := by
    apply hΦ.represent (X := fun u => Z u x) h0 _ ht
    intro u _
    have hu := (hz u).clm_apply (hasDerivAt_const (𝕜 := ℝ) u x)
    rw [map_zero,add_zero] at hu
    exact hu.hasDerivWithinAt
  ext x
  rw [hrep X hx,hrep Y hy,h₀]

variable (hω : 0 < ω) (h₀ : X 0 = 1)
    (hd : ∀ t, HasDerivAt X ((A + (δ * Real.cos (2*ω*t)) • B) * X t) t)

include hω h₀ hd

theorem step (t : ℝ) : X (t + Real.pi/ω) = X t * X (Real.pi/ω) := by
  let T := Real.pi/ω
  let V := fun u : ℝ => A + (δ * Real.cos (2*ω*u)) • B
  have hc : Continuous V := by unfold V; fun_prop
  refine unique (X := fun u => X (u+T)) (Y := fun u => X u * X T)
    hc (fun u => ?_) (fun u => ?_) (by simp [h₀]) t
  · have hp : 2*ω*(u+T) = 2*ω*u + 2*Real.pi := by
      unfold T
      field_simp
    have h := (hd (u+T)).scomp u ((hasDerivAt_id' u).add_const T)
    rw [one_smul,hp,Real.cos_add_two_pi] at h
    exact h
  · have h := (hd u).mul_const (X T)
    rw [mul_assoc] at h
    exact h

theorem iterate (t : ℝ) (n : ℕ) :
    X (t + (n:ℝ)*(Real.pi/ω)) = X t * X (Real.pi/ω)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,step hω h₀ hd,ih,
      mul_assoc,pow_succ]

variable (hξ : 1 < |ξ|) (hv : v ≠ 0) (he : X (Real.pi/ω) v = ξ • v)

include he in
theorem vector (t : ℝ) (n : ℕ) :
    X (t + (n:ℝ)*(Real.pi/ω)) v = ξ^n • X t v := by
  have hp (k : ℕ) : (X (Real.pi/ω)^k) v = ξ^k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,mul_apply_eq_comp,he,map_smul,ih,
        ← mul_smul,pow_succ']
  rw [iterate hω h₀ hd,mul_apply_eq_comp,hp,map_smul]

include hξ he in
theorem growth :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ, ‖X ((n:ℝ)*(Real.pi/ω)) v‖ =
      Real.exp (γ * ((n:ℝ)*(Real.pi/ω))) * ‖v‖ := by
  let T := Real.pi/ω
  have hT := div_pos Real.pi_pos hω
  refine ⟨Real.log |ξ| / T,div_pos (Real.log_pos hξ) hT,fun n => ?_⟩
  have hu := vector hω h₀ hd he 0 n
  rw [zero_add,h₀,one_apply_eq_self] at hu
  rw [hu,norm_smul,norm_pow,Real.norm_eq_abs,
    show Real.log |ξ| / T * ((n:ℝ)*(Real.pi/ω)) = n * Real.log |ξ| by
      unfold T
      rw [mul_left_comm,div_mul_cancel₀ _ hT.ne'],
    Real.exp_natCast_mul,Real.exp_log (zero_lt_one.trans hξ)]

include hξ hv he in
/-- The lower and upper exponential bounds hold at every positive
time, including between consecutive discrete returns. -/
theorem all_times :
    ∃ γ a b : ℝ, 0 < γ ∧ 0 < a ∧ 0 < b ∧ ∀ t : ℝ, 0 ≤ t →
      a * Real.exp (γ*t) ≤ ‖X t v‖ ∧ ‖X t v‖ ≤ b * Real.exp (γ*t) := by
  let T := Real.pi/ω
  have hT : 0 < T := div_pos Real.pi_pos hω
  let γ := Real.log |ξ| / T
  have hγ : 0 < γ := div_pos (Real.log_pos hξ) hT
  let f (t : ℝ) := ‖X t v‖ / Real.exp (γ*t)
  have hnv (r : ℝ) (hr : r ∈ Icc 0 T) : v ≠ 0 → X r v ≠ 0 := by
    let V := fun u : ℝ => A + (δ * Real.cos (2*ω*u)) • B
    have hc : Continuous V := by unfold V; fun_prop
    obtain ⟨Φ,hΦ⟩ := propagator_exists (hc.continuousOn (s := Icc 0 T))
    have hx : Indefinite.Curve (fun t => V t) 0 T (fun u => X u v) := by
      intro u _
      have hu := (hd u).clm_apply (hasDerivAt_const (𝕜 := ℝ) u v)
      rw [map_zero,add_zero] at hu
      exact hu.hasDerivWithinAt
    have hb := hΦ.represent hr hx (left_mem_Icc.mpr hT.le)
    intro hne hz
    simp only [h₀,one_apply_eq_self,hz,map_zero] at hb
    exact hne hb
  have hp (r : ℝ) (hr : r ∈ Icc 0 T) : 0 < f r :=
    div_pos (norm_pos_iff.mpr (hnv r hr hv)) (Real.exp_pos _)
  have hx : Continuous X := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hc : Continuous f := by
    unfold f
    exact (hx.clm_apply (continuous_const (y := v))).norm.div
      ((continuous_const (y := γ)).mul continuous_id').rexp (fun _ => (Real.exp_pos _).ne')
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hc.continuousOn
  obtain ⟨w,hw,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hc.continuousOn
  refine ⟨γ,f u,f w,hγ,hp u hu,hp w hw,fun t ht => ?_⟩
  let n := ⌊t/T⌋₊
  let r := t - n*T
  have hr : r ∈ Icc 0 T := by
    have hlow : (n:ℝ)*T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
    have hupp : t < ((n:ℝ)+1)*T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)
    constructor <;> unfold r <;> linarith
  have hh : f t = f r := by
    have hh : t = r + n*T := by unfold r; ring
    have hpow : Real.exp (γ * (n*T)) = |ξ|^n := by
      rw [show γ * (n*T) = n * Real.log |ξ| by unfold γ; rw [mul_left_comm,div_mul_cancel₀ _ hT.ne'],
        Real.exp_natCast_mul,Real.exp_log (zero_lt_one.trans hξ)]
    unfold f
    rw [hh,show X (r + n*T) v = ξ^n • X r v from vector hω h₀ hd he r n,
      norm_smul,norm_pow,Real.norm_eq_abs,mul_add,Real.exp_add,hpow]
    have hlam := pow_pos (zero_lt_one.trans hξ) n
    rw [mul_comm (Real.exp _),mul_div_mul_left _ _ hlam.ne']
  have hb : f u ≤ f t ∧ f t ≤ f w := by
    rw [hh]
    exact ⟨hmin hr,hmax hr⟩
  exact ⟨(le_div_iff₀ (Real.exp_pos _)).mp hb.1,(div_le_iff₀ (Real.exp_pos _)).mp hb.2⟩

end Floquet

end Gsqg.PeriodicVariation
