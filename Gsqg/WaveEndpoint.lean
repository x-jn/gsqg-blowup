module

public import Gsqg.WaveTame
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-!
# Endpoint differentiation of the actual wave (Proposition 3.18(c))

The signed horizontal generator is bounded by the first horizontal
weight, uniformly in the input frequency above any positive floor.
This permits termwise differentiation up to the closed radius, using
the recurrence instead of shrinking the radius.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Gsqg.GraphFront
namespace Gsqg.WaveEndpoint

open Weighted (Front both)
open GraphExistence GraphFront VerticalJet
open WaveResolvent (Space Bounds linear pencil)
open WaveBootstrap (weight)

section Linear

variable (F : Front) {α : ℝ} (ha : 0 < α) (h1 : α < 1) (m : ℕ)
    {L κ l μ : ℝ} {k : ℤ}

/-- Sup norm control on a fixed difference window at all larger frequencies. -/
theorem kernel_le (hL : 0 < L) (hk : L ≤ κ) :
    ‖(kernel ha h1 κ).restrict Window‖ ≤ ‖(kernel ha h1 L).restrict Window‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro v
  refine le_trans ?_ (((kernel ha h1 L).restrict Window).norm_coe_le_norm v)
  change ‖kernel ha h1 κ v‖ ≤ ‖kernel ha h1 L v‖
  have hκ := hL.trans_le hk
  rw [kernel_apply ha h1 hκ.le, kernel_apply ha h1 hL.le,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (FrozenKernel.G_pos h1 hκ _), abs_of_pos (FrozenKernel.G_pos h1 hL _)]
  exact (FrozenKernel.G_frequency_strictAntiOn h1 v).antitoneOn hL hκ hk

/-- This cost uses the lower bound L on positive frequencies. It is
independent of the actual mode, the power-series degree and μ. -/
def cost (L : ℝ) : ℝ :=
  volume.real (both F) * ‖prodCLM (both F) m (profile F m)‖ *
    ‖(kernel ha h1 L).restrict Window‖ + ‖prodCLM (both F) m (field F m ha h1 0)‖

theorem cost_nonneg (L : ℝ) : 0 ≤ cost F ha h1 m L := by
  unfold cost
  positivity

theorem graph_bound (hL : 0 < L) (hk : L ≤ κ) (u : Space F m) :
    ‖graphOperator F ha h1 m κ 0 u‖ ≤ cost F ha h1 m L * (κ * ‖u‖) := by
  let P := prodCLM (both F) m (profile F m)
  let D := prodCLM (both F) m (field F m ha h1 0)
  let K := (kernel ha h1 κ).restrict Window
  let A := convolveJetCLM (both_local F) P (flat_prod (profile_flat F m))
  have hc : ‖A K u‖ ≤ volume.real (both F) * ‖P‖ *
      ‖(kernel ha h1 L).restrict Window‖ * ‖u‖ := by
    refine (norm_convolveJet (both_local F) P (flat_prod (profile_flat F m)) K u).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (kernel_le ha h1 hL hk) (by positivity)) (norm_nonneg _)
  have hκ := hL.le.trans hk
  rw [graphOperator, generator_apply, norm_smul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hκ]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le (A K u) (D u)).trans
    (add_le_add hc (D.le_opNorm u))) hκ).trans_eq ?_
  unfold cost P D
  ring

theorem signed_bound (hL : 0 < L) (hk : L ≤ |κ|) (u : Space F m) :
    ‖linear F ha h1 m κ u‖ ≤ cost F ha h1 m L * (|κ| * ‖u‖) := by
  rcases le_or_gt κ 0 with h|h
  · rw [linear, ite_eq_right (not_lt.mpr h), show
      (-graphOperator F ha h1 m (-κ) 0) u = -graphOperator F ha h1 m (-κ) 0 u from rfl, norm_neg,
      abs_of_nonpos h]
    rw [abs_of_nonpos h] at hk
    exact graph_bound F ha h1 m hL hk u
  · rw [linear, ite_eq_left h, abs_of_pos h]
    rw [abs_of_pos h] at hk
    exact graph_bound F ha h1 m hL hk u

theorem linear_bound (hL : 0 < L) (hl : L ≤ l) (hk : k ≠ 0) (u : Space F m) :
    ‖linear F ha h1 m (l*k) u‖ ≤ cost F ha h1 m L * (weight l k * ‖u‖) := by
  have hp := hL.trans_le hl
  refine (signed_bound F ha h1 m hL (hl.trans (WaveSpectrum.freq_lower hp hk)) u).trans ?_
  rw [abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
    (cost_nonneg F ha h1 m L)

/-- Cancellation of the scalar part of the actual resolvent pencil
for both signs. This is the hypothesis of the endpoint summation lemma. -/
theorem hlin (hL : 0 < L) (hl : L ≤ l) (n : ℕ) (k : ℤ) (hk : k ≠ 0) (u : Space F m) :
    ‖((n:ℝ) * (l*μ)) • u - WaveSpectrum.family F ha h1 m l μ n k u‖ ≤
      cost F ha h1 m L * (weight l k * ‖u‖) := by
  rw [WaveSpectrum.family, WaveResolvent.pencil_apply, Complex.coe_smul, sub_sub_cancel]
  exact linear_bound F ha h1 m hL hl hk u

end Linear

section Projection

open WaveTame (Solution threshold)
open WaveRadius (radius)
open WaveCoefficients (Coeff)

variable {α l μ C D H r : ℝ} {ha : 0 < α} {h1 : α < 1}
  {F : Front} {he : F.ε ≤ 1/10} {hl : 0 ≤ l} {M : ℕ → ℝ}
  {v : Space F 1} {Z : Coeff (Space F 1)}

/-- The full unweighted derivative majorant in the C¹ jet norm. -/
theorem projected_derivative (h : Solution F he ha h1 l μ hl v Z)
    (hb : Bounds F ha h1 l μ C M) (hh : l ≤ H) (hd : threshold F ha h1 H M ≤ D)
    (hμ : μ ∈ Ioc (0:ℝ) 1) {r : ℝ} (hr : r ∈ Ioc 0 (radius D * μ)) (hp : 0 < l) :
    Summable (fun n : ℕ => (n+1:ℝ) * r^n * ∑' k : ℤ, ‖Z (n+1) k‖) :=
  WaveBootstrap.projected_derivative h.formal (WaveSpectrum.invertible_tail F ha h1 hb 1)
    (WaveSpectrum.estimate_tail F ha h1 hb 1) (WaveKernel.adds F he ha h1 l hl 1 le_rfl)
    (WaveTame.tame F he ha h1 l hl) (WaveTame.constant_nonneg F α) (hb.pos_m 1).le
    ⟨hl,hh⟩ h.norm ((GraphNegative.jet_norm _ _ v).trans_le h.norm.2) hd hμ hr
    (mul_pos hp hμ.1) (fun n _ => hlin F ha h1 1 hp le_rfl n)

end Projection

section ClosedRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r x : ℝ} {b : ℕ → E}

def majorant (b : ℕ → E) (r : ℝ) (n : ℕ) := (n+1:ℝ) * r^n * ‖b (n+1)‖

omit [CompleteSpace E] in
theorem derivative_bound (b : ℕ → E) (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 r) :
    ‖((n+1:ℝ)*x^n) • b (n+1)‖ ≤ majorant b r n := by
  have := hx.1
  rw [norm_smul, Real.norm_of_nonneg (by positivity), majorant]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 _) (by positivity)) (norm_nonneg _)

omit [CompleteSpace E] in
theorem power_bound (b : ℕ → E) (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 r) :
    ‖x^(n+1) • b (n+1)‖ ≤ r * majorant b r n := by
  have hx' := hx.1
  have hr := hx.1.trans hx.2
  rw [norm_smul, Real.norm_of_nonneg (by positivity), majorant, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hx.1 hx.2 _).trans ?_) (norm_nonneg _)
  rw [pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (pow_nonneg hr _)
    (le_add_of_nonneg_left (Nat.cast_nonneg _))) hr

theorem uniform (hs : Summable (majorant b r)) :
    TendstoUniformlyOn (fun N : ℕ => fun x : ℝ =>
      ∑ n ∈ Finset.range N, ((n+1:ℝ)*x^n) • b (n+1))
      (fun x : ℝ => ∑' n : ℕ, ((n+1:ℝ)*x^n) • b (n+1)) atTop (Icc 0 r) :=
  tendstoUniformlyOn_tsum_nat hs (derivative_bound b)

theorem summable (hs : Summable (majorant b r)) (hx : x ∈ Icc 0 r) :
    Summable (fun n : ℕ => x^n • b n) :=
  (summable_nat_add_iff 1).mp <|
    Summable.of_norm_bounded (hs.mul_left r) fun n => power_bound b n x hx

theorem continuous_derivative (hs : Summable (majorant b r)) :
    ContinuousOn (fun x : ℝ => ∑' n : ℕ, ((n+1:ℝ)*x^n) • b (n+1)) (Icc 0 r) :=
  continuousOn_tsum (fun _ => by fun_prop) hs (derivative_bound b)

omit [CompleteSpace E] in
theorem extend_derivative {f g : ℝ → E} (hr : 0 < r)
    (hf : ContinuousOn f (Icc 0 r)) (hg : ContinuousOn g (Icc 0 r))
    (hd : ∀ y ∈ Ioo 0 r, HasDerivAt f (g y) y) (hx : x ∈ Icc 0 r) :
    HasDerivWithinAt f (g x) (Icc 0 r) x := by
  have hsub : Ioo 0 r ⊆ Icc 0 r := Ioo_subset_Icc_self
  have hl : Tendsto (fun t => deriv f t) (𝓝[Ioo 0 r] x) (𝓝 (g x)) := by
    apply ((hg x hx).mono hsub).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hd t ht).deriv.symm
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← closure_Ioo hr.ne]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (convex_Ioo ..) isOpen_Ioo ?_ ?_
  · rw [closure_Ioo hr.ne]
    exact fun y hy => (hf y hy).mono hsub
  · simp only [toSpanSingleton_deriv.symm]
    exact ((StrongDual.smulRightL ℝ ℝ E 1).continuous.tendsto (g x)).comp hl

/-- Closed-radius differentiation in the vertical Banach space. The
majorant applies at r itself, so continuity extends both the sum and
the derivative to both ends of the interval. -/
theorem derivative_closed (hr : 0 < r) (hs : Summable (majorant b r)) (hx : x ∈ Icc 0 r) :
    HasDerivWithinAt (fun y : ℝ => ∑' n : ℕ, y^n • b n)
      (∑' n : ℕ, ((n+1:ℝ)*x^n) • b (n+1)) (Icc 0 r) x := by
  let f := fun y : ℝ => ∑' n : ℕ, y^(n+1) • b (n+1)
  let g := fun y : ℝ => ∑' n : ℕ, ((n+1:ℝ)*y^n) • b (n+1)
  have hf : ContinuousOn f (Icc 0 r) :=
    continuousOn_tsum (fun _ => by fun_prop) (hs.mul_left r) (power_bound b)
  have hg : ContinuousOn g (Icc 0 r) := continuous_derivative hs
  have hd (y : ℝ) (hy : y ∈ Ioo 0 r) : HasDerivAt f (g y) y := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n t => t^(n+1) • b (n+1)) (g' := fun n t => ((n+1:ℝ)*t^n) • b (n+1))
      hs isOpen_Ioo (convex_Ioo 0 r).isPreconnected ?_ ?_ hy ?_ hy
    · intro n t _
      simpa using ((hasDerivAt_pow (n+1) t).smul_const (b (n+1)))
    · exact fun n t ht => derivative_bound b n t (Ioo_subset_Icc_self ht)
    · exact (summable_nat_add_iff 1).mpr (summable hs (Ioo_subset_Icc_self hy))
  have he (y : ℝ) (hy : y ∈ Icc 0 r) :
      (∑' n : ℕ, y^n • b n) = b 0 + f y := by
    rw [(summable hs hy).tsum_eq_zero_add, pow_zero, one_smul]
  exact ((extend_derivative hr hf hg hd hx).const_add (b 0)).congr he (he _ hx)

end ClosedRadius

section Physical

open WaveTame (Solution threshold)
open WaveRadius (radius)
open WaveCoefficients (Coeff)

variable {α l μ C D H : ℝ} {ha : 0 < α} {h1 : α < 1}
  {F : Front} {he : F.ε ≤ 1/10} {hl : 0 ≤ l} {M : ℕ → ℝ}
  {v : Space F 1} {Z : Coeff (Space F 1)}
  (h : Solution F he ha h1 l μ hl v Z)
  (hb : Bounds F ha h1 l μ C M) (hh : l ≤ H) (hd : threshold F ha h1 H M ≤ D)
  (hμ : μ ∈ Ioc (0:ℝ) 1) {r : ℝ} (hr : r ∈ Ioc 0 (radius D * μ)) (hp : 0 < l)

include h hb hh hd hμ hr hp

theorem majorant_summable (k : ℤ) :
    Summable (majorant (fun n => Z n k) r) := by
  have hs := projected_derivative h hb hh hd hμ hr hp
  have hr' := hr.1
  refine Summable.of_nonneg_of_le (fun n => by unfold majorant; positivity) ?_ hs
  intro n
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hf := h.formal.support (WaveSpectrum.invertible_tail F ha h1 hb 1)
    (WaveKernel.adds F he ha h1 l hl 1 le_rfl) (n+1)
  have hrow : Summable (fun j => ‖Z (n+1) j‖) := by
    apply summable_of_ne_finset_zero (s := hf.toFinset)
    intro j hj
    have hz : Z (n+1) j = 0 := by
      by_contra hn
      exact hj (hf.mem_toFinset.mpr hn)
    rw [hz,norm_zero]
  exact hrow.le_tsum k (fun _ _ => norm_nonneg _)

theorem uniform_derivative (k : ℤ) :
    TendstoUniformlyOn (fun N : ℕ => fun x : ℝ =>
      ∑ n ∈ Finset.range N, ((n+1:ℝ)*x^n) • Z (n+1) k)
      (fun x : ℝ => ∑' n : ℕ, ((n+1:ℝ)*x^n) • Z (n+1) k) atTop (Icc 0 r) :=
  uniform (b := fun n => Z n k) (majorant_summable h hb hh hd hμ hr hp k)

theorem summable_series (k : ℤ) (x : ℝ) (hx : x ∈ Icc 0 r) :
    Summable (fun n : ℕ => x^n • Z n k) :=
  summable (majorant_summable h hb hh hd hμ hr hp k) hx

theorem summable_derivative (k : ℤ) (x : ℝ) (hx : x ∈ Icc 0 r) :
    Summable (fun n : ℕ => ((n+1:ℝ)*x^n) • Z (n+1) k) :=
  Summable.of_norm_bounded (majorant_summable h hb hh hd hμ hr hp k)
    (fun n => derivative_bound (fun j => Z j k) n x hx)

/-- One-sided derivatives at 0 and at r and the two-sided derivative
between them, in the same C¹ jet norm as the wave itself. -/
theorem hasDerivWithinAt (k : ℤ) (x : ℝ) (hx : x ∈ Icc 0 r) :
    HasDerivWithinAt (fun y : ℝ => ∑' n : ℕ, y^n • Z n k)
      (∑' n : ℕ, ((n+1:ℝ)*x^n) • Z (n+1) k) (Icc 0 r) x :=
  derivative_closed (b := fun n => Z n k) hr.1 (majorant_summable h hb hh hd hμ hr hp k) hx

end Physical

section Fourier

open WaveTame (Solution threshold)
open WaveRadius (radius)
open WaveCoefficients (Coeff)

variable {α l μ C D H : ℝ} {ha : 0 < α} {h1 : α < 1}
  {F : Front} {he : F.ε ≤ 1/10} {hl : 0 ≤ l} {M : ℕ → ℝ}
  {v : Space F 1} {Z : Coeff (Space F 1)}
  (h : Solution F he ha h1 l μ hl v Z)
  (hb : Bounds F ha h1 l μ C M)

/-- The unweighted Fourier norm with one vertical derivative,
i.e. the target norm of the differentiated equation. -/
abbrev Fourier (F : Front) := lp (fun _ : ℤ => Space F 1) 1

def row (n : ℕ) : Fourier F := by
  have hf := h.formal.support (WaveSpectrum.invertible_tail F ha h1 hb 1)
    (WaveKernel.adds F he ha h1 l hl 1 le_rfl) n
  refine ⟨Z n,memℓp_gen ?_⟩
  simp only [ENNReal.toReal_one,Real.rpow_one]
  apply summable_of_ne_finset_zero (s := hf.toFinset)
  intro j hj
  have hz : Z n j = 0 := by
    by_contra hn
    exact hj (hf.mem_toFinset.mpr hn)
  rw [hz,norm_zero]

theorem row_apply (n : ℕ) (k : ℤ) : row h hb n k = Z n k := rfl

theorem row_norm (n : ℕ) : ‖row h hb n‖ = ∑' k : ℤ, ‖Z n k‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one, row_apply]

variable (hh : l ≤ H) (hd : threshold F ha h1 H M ≤ D)
  (hμ : μ ∈ Ioc (0:ℝ) 1) {r : ℝ} (hr : r ∈ Ioc 0 (radius D * μ)) (hp : 0 < l)

include hh hd hμ hr hp

theorem row_majorant : Summable (majorant (row h hb) r) := by
  apply (projected_derivative h hb hh hd hμ hr hp).congr
  intro n
  rw [majorant, row_norm]

/-- Uniform differentiation simultaneously in all modes in the
unweighted Fourier norm, including the original upper endpoint. -/
theorem uniform_fourier :
    TendstoUniformlyOn (fun N : ℕ => fun x : ℝ =>
      ∑ n ∈ Finset.range N, ((n+1:ℝ)*x^n) • row h hb (n+1))
      (fun x : ℝ => ∑' n : ℕ, ((n+1:ℝ)*x^n) • row h hb (n+1)) atTop (Icc 0 r) :=
  uniform (b := row h hb) (row_majorant h hb hh hd hμ hr hp)

theorem fourier_derivative (x : ℝ) (hx : x ∈ Icc 0 r) :
    HasDerivWithinAt (fun y : ℝ => ∑' n : ℕ, y^n • row h hb n)
      (∑' n : ℕ, ((n+1:ℝ)*x^n) • row h hb (n+1)) (Icc 0 r) x :=
  derivative_closed (b := row h hb) hr.1 (row_majorant h hb hh hd hμ hr hp) hx

theorem fourier_apply (x : ℝ) (hx : x ∈ Icc 0 r) (k : ℤ) :
    (∑' n : ℕ, x^n • row h hb n) k = ∑' n : ℕ, x^n • Z n k := by
  let ev := lp.evalCLM ℝ (fun _ : ℤ => Space F 1) 1 k
  have hs := summable (row_majorant h hb hh hd hμ hr hp) hx
  change ev _ = _
  rw [ev.map_tsum hs]
  simp only [map_smul]
  rfl

theorem fourier_derivative_apply (x : ℝ) (hx : x ∈ Icc 0 r) (k : ℤ) :
    (∑' n : ℕ, ((n+1:ℝ)*x^n) • row h hb (n+1)) k =
      ∑' n : ℕ, ((n+1:ℝ)*x^n) • Z (n+1) k := by
  let ev := lp.evalCLM ℝ (fun _ : ℤ => Space F 1) 1 k
  have hs : Summable (fun n : ℕ => ((n+1:ℝ)*x^n) • row h hb (n+1)) :=
    Summable.of_norm_bounded (row_majorant h hb hh hd hμ hr hp)
      (fun n => derivative_bound (row h hb) n x hx)
  change ev _ = _
  rw [ev.map_tsum hs]
  simp only [map_smul]
  rfl

end Fourier

end Gsqg.WaveEndpoint
