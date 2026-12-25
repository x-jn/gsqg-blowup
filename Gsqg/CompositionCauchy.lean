module

public import Gsqg.ExteriorJets
public import Gsqg.ModeLeibniz
public import Gsqg.Compactness
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

/-!
# Exterior fields on the two closed complex discs (nl:N4, nl:cau)

The radius 3/20 can meet the boundary of the exterior domain. We use
continuity on the closed discs and holomorphy only on their interior.
Frequency integration below is with respect to an arbitrary measure, so
the same statements apply to mixed spectra and to the discrete strip.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology

namespace Gsqg.CompositionCauchy

open ExteriorJets (discs)
open ModeLeibniz (profile)
open Compactness (rep rep_of_mem)

scoped instance compact_discs : CompactSpace discs :=
  isCompact_iff_compactSpace.mp ((isCompact_closedBall _ _).union (isCompact_closedBall _ _))

scoped instance compact_profile (ε : ℝ) : CompactSpace (profile ε) :=
  isCompact_iff_compactSpace.mp (ModeLeibniz.compact ε)

/-- The coefficient field of Proposition 3.14. The estimates apply to
complex data as well. Values off the discs are irrelevant. -/
structure Field where
  data : ℝ → C(discs,ℂ)
  measurable : StronglyMeasurable data
  holo : ∀ k, DifferentiableOn ℂ (rep (data k)) (interior discs)

variable {ε : ℝ} {μ : Measure ℝ} {z t : ℂ} {R : ℝ}

theorem disc_inclusion (he : ε ≤ 1/10) {y : ℝ} (hy : y ∈ profile ε) :
    closedBall (y:ℂ) (3/20) ⊆ discs := by
  intro w hw
  rcases hy with h|h
  · left
    have hdist : dist (y:ℂ) 1 ≤ 1/10 := by
      rw [← Complex.ofReal_one, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr (by constructor <;> linarith [h.1,h.2])
    exact mem_closedBall.mpr (by linarith [dist_triangle w (y:ℂ) 1, mem_closedBall.mp hw])
  · right
    have hdist : dist (y:ℂ) (-1) ≤ 1/10 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_neg, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr (by constructor <;> linarith [h.1,h.2])
    exact mem_closedBall.mpr (by linarith [dist_triangle w (y:ℂ) (-1), mem_closedBall.mp hw])

theorem ball_inside (h : closedBall z R ⊆ discs) :
    ball z R ⊆ interior discs :=
  interior_maximal (ball_subset_closedBall.trans h) isOpen_ball

theorem profile_inside (he : ε ≤ 1/10) {y : ℝ} (hy : y ∈ profile ε) :
    (y:ℂ) ∈ interior discs :=
  ball_inside (disc_inclusion he hy) (mem_ball_self (by norm_num))

namespace Field
variable (P : Field)

def hat (k : ℝ) := rep (P.data k)
def ψ (k : ℝ) := ‖P.data k‖

theorem ψ_nonneg (k : ℝ) : 0 ≤ P.ψ k := norm_nonneg _
theorem ψ_measurable : StronglyMeasurable P.ψ := P.measurable.norm

theorem hat_continuous (k : ℝ) : ContinuousOn (P.hat k) discs := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : discs.domRestrict (P.hat k) = P.data k := by
    funext w
    exact rep_of_mem _ w.property
  rw [he]
  exact (P.data k).continuous

theorem hat_bound (k : ℝ) (hz : z ∈ discs) : ‖P.hat k z‖ ≤ P.ψ k := by
  rw [hat, rep_of_mem _ hz]
  exact (P.data k).norm_coe_le_norm _

theorem hat_measurable (hz : z ∈ discs) : Measurable (fun k => P.hat k z) := by
  simp only [hat, rep_of_mem _ hz]
  exact (continuous_eval_const (⟨z,hz⟩ : discs)).measurable.comp P.measurable.measurable

theorem analytic (k : ℝ) (hz : z ∈ interior discs) (q : ℕ) :
    AnalyticAt ℂ (iteratedDeriv q (P.hat k)) z := by
  induction q with
  | zero =>
    rw [iteratedDeriv_zero]
    exact (P.holo k).analyticAt (isOpen_interior.mem_nhds hz)
  | succ q ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

theorem derivative (k : ℝ) (hz : z ∈ interior discs) (q : ℕ) :
    HasDerivAt (iteratedDeriv q (P.hat k)) (iteratedDeriv (q+1) (P.hat k) z) z := by
  rw [iteratedDeriv_succ]
  exact (P.analytic k hz q).differentiableAt.hasDerivAt

/-- The difference quotients use only points of the holomorphy domain. -/
theorem derivative_measurable (hz : z ∈ interior discs) (q : ℕ) :
    Measurable (fun k => iteratedDeriv q (P.hat k) z) := by
  classical
  induction q generalizing z with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact P.hat_measurable (interior_subset hz)
  | succ q ih =>
    let D (h : ℂ) (k : ℝ) := if z+h ∈ interior discs then
      h⁻¹ • (iteratedDeriv q (P.hat k) (z+h) - iteratedDeriv q (P.hat k) z)
      else 0
    refine measurable_of_tendsto_metrizable' (f := D) (𝓝[≠] (0:ℂ)) ?_ ?_
    · intro h
      by_cases hh : z+h ∈ interior discs
      · simp only [D, ite_eq_left hh]
        exact (measurable_const (a := h⁻¹)).smul ((ih hh).sub (ih hz))
      · simp only [D, ite_eq_right hh]
        exact measurable_const
    · apply tendsto_pi_nhds.mpr
      intro k
      have ht : Tendsto (fun h : ℂ => z+h) (𝓝[≠] 0) (𝓝 z) := by
        simpa using (tendsto_const_nhds (x := z)).add
          (tendsto_nhdsWithin_of_tendsto_nhds (a := (0:ℂ)) (s := {(0:ℂ)}ᶜ) tendsto_id)
      refine (P.derivative k hz q).tendsto_slope_zero.congr' ?_
      filter_upwards [ht (isOpen_interior.mem_nhds hz)] with h hh
      simp only [D, ite_eq_left (show z+h ∈ interior discs from hh)]

theorem local_bound (k : ℝ) (q : ℕ) (hr : 0 < R) (hd : closedBall z R ⊆ discs) :
    ‖iteratedDeriv q (P.hat k) z‖ ≤ (q.factorial:ℝ) * P.ψ k / R ^ q := by
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le q hr
  · refine ⟨(P.holo k).mono (ball_inside hd), (P.hat_continuous k).mono ?_⟩
    exact closure_ball_subset_closedBall.trans hd
  · intro w hw
    exact P.hat_bound k (hd (sphere_subset_closedBall hw))

/-- Cauchy's bound at the sharp geometric radius of (nl:cau). -/
theorem cau (he : ε ≤ 1/10) (q : ℕ) (k : ℝ) (y : profile ε) :
    ‖iteratedDeriv q (P.hat k) (y:ℂ)‖ ≤ (q.factorial:ℝ) * (20/3:ℝ)^q * P.ψ k := by
  refine (P.local_bound k q (by norm_num) (disc_inclusion he y.property)).trans_eq ?_
  rw [div_eq_mul_inv, ← inv_pow, show (3/20 : ℝ)⁻¹ = 20/3 by norm_num]
  ring

/-- The qth coefficient already includes the factorial denominator. -/
def coeff (he : ε ≤ 1/10) (q : ℕ) (k : ℝ) : C(profile ε,ℂ) where
  toFun y := iteratedDeriv q (P.hat k) (y:ℂ) / (q.factorial:ℂ)
  continuous_toFun := by
    apply Continuous.div_const
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (P.analytic k (profile_inside he y.property) q).continuousAt.comp
      (f := fun a : profile ε => ((a:ℝ):ℂ)) (Complex.continuous_ofReal.comp continuous_subtypeVal).continuousAt

theorem coeff_apply (he : ε ≤ 1/10) (q : ℕ) (k : ℝ) (y : profile ε) :
    P.coeff he q k y = iteratedDeriv q (P.hat k) (y:ℂ) / (q.factorial:ℂ) := rfl

theorem coeff_measurable (he : ε ≤ 1/10) (q : ℕ) :
    StronglyMeasurable (P.coeff he q) := by
  apply Measurable.stronglyMeasurable
  refine ContinuousMap.measurable_iff_eval.mpr fun y => ?_
  exact (P.derivative_measurable (profile_inside he y.property) q).div_const _

theorem coeff_bound (he : ε ≤ 1/10) (q : ℕ) (k : ℝ) :
    ‖P.coeff he q k‖ ≤ (20/3:ℝ)^q * P.ψ k := by
  have hψ := P.ψ_nonneg k
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro y
  rw [coeff_apply, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  exact (P.cau he q k y).trans_eq (by ring)

theorem coeff_deriv (he : ε ≤ 1/10) (q : ℕ) (k : ℝ) (y : profile ε) :
    HasDerivWithinAt (rep (P.coeff he q k)) (((q:ℂ)+1) * P.coeff he (q+1) k y)
      (profile ε) (y:ℝ) := by
  have h := ((P.derivative k (profile_inside he y.property) q).comp_ofReal.div_const
    (q.factorial:ℂ)).hasDerivWithinAt (s := profile ε)
  have hh : ((q:ℂ)+1) * P.coeff he (q+1) k y =
      iteratedDeriv (q+1) (P.hat k) (y:ℂ) / (q.factorial:ℂ) := by
    rw [coeff_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      div_mul_eq_div_div_swap, mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero q)]
  rw [hh]
  exact h.congr_of_mem (fun x hx => rep_of_mem _ hx) y.property

/-- The actual inverse Fourier integral, including any integer atoms of μ. -/
def value (μ : Measure ℝ) (x : ℝ) (z : ℂ) :=
  ∫ k : ℝ, Complex.exp (↑(k*x) * Complex.I) * P.hat k z ∂μ

def term (x : ℝ) (q : ℕ) (z : ℂ) (k : ℝ) :=
  Complex.exp (↑(k*x) * Complex.I) * iteratedDeriv q (P.hat k) z

theorem value_integrable (h : Integrable P.ψ μ) (x : ℝ) (hz : z ∈ discs) :
    Integrable (fun k => Complex.exp (↑(k*x) * Complex.I) * P.hat k z) μ := by
  apply h.mono' ((Measurable.mul (by fun_prop) (P.hat_measurable hz)).aestronglyMeasurable)
  filter_upwards with k
  rw [Pi.mul_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact P.hat_bound k hz

theorem term_bound (x : ℝ) (q : ℕ) (k : ℝ) (hr : 0 < R) (hd : closedBall z R ⊆ discs) :
    ‖P.term x q z k‖ ≤ ((q.factorial:ℝ) / R^q) * P.ψ k := by
  rw [term, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, div_mul_eq_mul_div]
  exact P.local_bound k q hr hd

theorem term_integrable (h : Integrable P.ψ μ) (x : ℝ) (q : ℕ) (hz : z ∈ interior discs) :
    Integrable (P.term x q z) μ := by
  obtain ⟨r,hr,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have hm : Measurable (P.term x q z) :=
    (show Measurable (fun k : ℝ => Complex.exp (↑(k*x) * Complex.I)) by fun_prop).mul
      (P.derivative_measurable hz q)
  exact (h.const_mul _).mono' hm.aestronglyMeasurable (ae_of_all _ fun k => P.term_bound x q k hr hd)

theorem term_deriv (x k : ℝ) (q : ℕ) (hz : z ∈ interior discs) :
    HasDerivAt (fun w => P.term x q w k) (P.term x (q+1) z k) z := by
  simp only [term, iteratedDeriv_succ]
  exact (P.analytic k hz q).differentiableAt.hasDerivAt.const_mul _

theorem local_majorant (h : Integrable P.ψ μ) (x : ℝ) (q : ℕ) (hz : z ∈ interior discs) :
    ∃ S ∈ 𝓝 z, S ⊆ interior discs ∧ ∃ B : ℝ → ℝ, Integrable B μ ∧
      ∀ k : ℝ, ∀ w ∈ S, ‖P.term x q w k‖ ≤ B k := by
  obtain ⟨r,hr,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have hr' := half_pos hr
  have sub (w : ℂ) (hw : w ∈ ball z (r/2)) : closedBall w (r/2) ⊆ discs := by
    intro a ha
    apply hd
    rw [mem_closedBall]
    exact (dist_triangle a w z).trans ((add_le_add (mem_closedBall.mp ha)
      (mem_ball.mp hw).le).trans_eq (add_halves r))
  refine ⟨ball z (r/2), ball_mem_nhds z hr', ?_, _,
    h.const_mul ((q.factorial:ℝ) / (r/2)^q), ?_⟩
  · exact fun w hw => ball_inside (sub w hw) (mem_ball_self hr')
  · exact fun k w hw => P.term_bound x q k hr' (sub w hw)

/-- Local integrable domination, uniform in a neighbourhood of z,
justifies complex differentiation of the frequency integral at every order. -/
theorem integral_deriv (h : Integrable P.ψ μ) (x : ℝ) (q : ℕ) (hz : z ∈ interior discs) :
    HasDerivAt (fun w => ∫ k, P.term x q w k ∂μ) (∫ k, P.term x (q+1) z k ∂μ) z := by
  obtain ⟨s,hs,hsub,B,hB,hb⟩ := P.local_majorant h x (q+1) hz
  have hm : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (P.term x q w) μ :=
    Eventually.mono hs fun w hw => (P.term_integrable h x q (hsub hw)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := P.term x q) (F' := P.term x (q+1)) hs hm (P.term_integrable h x q hz)
    (P.term_integrable h x (q+1) hz).aestronglyMeasurable
    (ae_of_all _ hb) hB ?_).2
  exact ae_of_all _ fun k w hw => P.term_deriv x k q (hsub hw)

theorem value_deriv (h : Integrable P.ψ μ) (x : ℝ) (q : ℕ) (hz : z ∈ interior discs) :
    iteratedDeriv q (P.value μ x) z = ∫ k, P.term x q z k ∂μ := by
  induction q generalizing z with
  | zero => simp [value, term]
  | succ q ih =>
    have he : iteratedDeriv q (P.value μ x) =ᶠ[𝓝 z] fun w => ∫ k, P.term x q w k ∂μ :=
      Eventually.mono (isOpen_interior.mem_nhds hz) fun w hw => ih hw
    rw [iteratedDeriv_succ, he.deriv_eq, (P.integral_deriv h x q hz).deriv]

theorem value_holo (h : Integrable P.ψ μ) (x : ℝ) :
    DifferentiableOn ℂ (P.value μ x) (interior discs) := by
  intro z hz
  have hd := (P.integral_deriv h x 0 hz).differentiableAt
  unfold value
  simpa only [term, iteratedDeriv_zero] using! hd.differentiableWithinAt (s := interior discs)

/-- Exact identification of the vertical Taylor coefficients. -/
theorem integral_coeff (h : Integrable P.ψ μ) (he : ε ≤ 1/10)
    (x : ℝ) (q : ℕ) (y : profile ε) :
    (∫ k, Complex.exp (↑(k*x) * Complex.I) * P.coeff he q k y ∂μ) =
      iteratedDeriv q (P.value μ x) (y:ℂ) / (q.factorial:ℂ) := by
  rw [P.value_deriv h x q (profile_inside he y.property), ← integral_div]
  simp only [term, coeff_apply, mul_div_assoc]

theorem taylor (h : Integrable P.ψ μ) (he : ε ≤ 1/10) (x : ℝ)
    (y : profile ε) {t : ℂ} (ht : ‖t‖ < 3/20) :
    HasSum (fun q : ℕ =>
      (∫ k, Complex.exp (↑(k*x) * Complex.I) * P.coeff he q k y ∂μ) * t^q)
        (P.value μ x ((y:ℂ)+t)) := by
  have hm : (y:ℂ)+t ∈ ball (y:ℂ) (3/20) := by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact ht
  have hs := Complex.hasSum_taylorSeries_on_ball
    ((P.value_holo h x).mono (ball_inside (disc_inclusion he y.property))) hm
  convert! hs using 1
  funext q
  simp only [P.integral_coeff h, add_sub_cancel_left, smul_eq_mul, div_eq_mul_inv]
  ring

theorem coeff_integrable (h : Integrable P.ψ μ) (he : ε ≤ 1/10) (q : ℕ) :
    Integrable (P.coeff he q) μ :=
  (h.const_mul ((20/3:ℝ)^q)).mono' (P.coeff_measurable he q).aestronglyMeasurable
    (ae_of_all _ (P.coeff_bound he q))

/-- The per-frequency expansion precedes any multiplication of frequency
coefficients. It retains the input coefficient at the zero atom. -/
theorem hat_taylor (he : ε ≤ 1/10) (k : ℝ) (y : profile ε) {t : ℂ} (ht : ‖t‖ < 3/20) :
    HasSum (fun q => P.coeff he q k y * t^q) (P.hat k ((y:ℂ)+t)) := by
  have hm : (y:ℂ)+t ∈ ball (y:ℂ) (3/20) := by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact ht
  have hs := Complex.hasSum_taylorSeries_on_ball
    ((P.holo k).mono (ball_inside (disc_inclusion he y.property))) hm
  unfold hat
  convert! hs using 1
  funext q
  simp only [coeff_apply, hat, add_sub_cancel_left, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Absolute convergence in the integral of the coefficient norms.
A single majorant works at every height y and for all |t| ≤ R. -/
theorem absolute (h : Integrable P.ψ μ) (he : ε ≤ 1/10) (hR : 0 ≤ R) (hr : R < 3/20) :
    Summable (fun q : ℕ => ∫ k, ‖P.coeff he q k‖ * R^q ∂μ) := by
  have hq := summable_geometric_of_lt_one
    (show 0 ≤ (20/3:ℝ)*R by positivity) (by linarith)
  refine Summable.of_nonneg_of_le
    (fun q => integral_nonneg fun _ => by positivity) ?_ (hq.mul_right (∫ k, P.ψ k ∂μ))
  intro q
  rw [← integral_const_mul]
  refine integral_mono ((P.coeff_integrable h he q).norm.mul_const _) (h.const_mul _) ?_
  intro k
  dsimp only
  rw [mul_pow, mul_right_comm ((20/3:ℝ)^q)]
  exact mul_le_mul_of_nonneg_right (P.coeff_bound he q k) (by positivity)

theorem value_analytic (h : Integrable P.ψ μ) (x : ℝ) (hz : z ∈ interior discs) (i : ℕ) :
    AnalyticAt ℂ (iteratedDeriv i (P.value μ x)) z := by
  induction i with
  | zero =>
    rw [iteratedDeriv_zero]
    exact (P.value_holo h x).analyticAt (isOpen_interior.mem_nhds hz)
  | succ i ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

theorem value_jet (h : Integrable P.ψ μ) (x : ℝ) (hz : z ∈ interior discs) (i : ℕ) :
    HasDerivAt (iteratedDeriv i (P.value μ x)) (iteratedDeriv (i+1) (P.value μ x) z) z := by
  rw [iteratedDeriv_succ]
  exact (P.value_analytic h x hz i).differentiableAt.hasDerivAt

/-- Taylor expansion with an arbitrary derivative offset, as in (nl:Psii). -/
theorem taylor_jet (h : Integrable P.ψ μ) (he : ε ≤ 1/10) (x : ℝ)
    (y : profile ε) {t : ℂ} (ht : ‖t‖ < 3/20) (i : ℕ) :
    HasSum (fun q : ℕ => (((i+q).factorial:ℂ) / (q.factorial:ℂ)) *
      (∫ k, Complex.exp (↑(k*x) * Complex.I) * P.coeff he (i+q) k y ∂μ) * t^q)
        (iteratedDeriv i (P.value μ x) ((y:ℂ)+t)) := by
  have hd : DifferentiableOn ℂ (iteratedDeriv i (P.value μ x)) (interior discs) :=
    fun z hz => (P.value_analytic h x hz i).differentiableAt.differentiableWithinAt
  have hm : (y:ℂ)+t ∈ ball (y:ℂ) (3/20) := by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact ht
  have hs := Complex.hasSum_taylorSeries_on_ball
    (hd.mono (ball_inside (disc_inclusion he y.property))) hm
  have heq (q : ℕ) : iteratedDeriv q (iteratedDeriv i (P.value μ x)) =
      iteratedDeriv (i+q) (P.value μ x) := by
    induction q with
    | zero => simp
    | succ q ih => rw [iteratedDeriv_succ, ih, ← Nat.add_assoc, iteratedDeriv_succ]
  convert! hs using 1
  funext q
  have hj : ((i+q).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simp only [P.integral_coeff h, add_sub_cancel_left, smul_eq_mul, heq]
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hj]
  ring

/-- Ordinary coefficient functions with measurable evaluations suffice to
construct the Banach-valued field. This does not impose frequency continuity. -/
def ofFunction (a : ℝ → ℂ → ℂ) (hm : ∀ z ∈ discs, Measurable (fun k => a k z))
    (hc : ∀ k, ContinuousOn (a k) discs) (hd : ∀ k, DifferentiableOn ℂ (a k) (interior discs)) :
    Field where
  data k := ⟨fun z => a k z, continuousOn_iff_continuous_domRestrict.mp (hc k)⟩
  measurable := Measurable.stronglyMeasurable (ContinuousMap.measurable_iff_eval.mpr
    (fun z => hm z z.property))
  holo k := (hd k).congr fun _ hz => rep_of_mem _ (interior_subset hz)

theorem ofFunction_hat (a : ℝ → ℂ → ℂ) (hm : ∀ z ∈ discs, Measurable (fun k => a k z))
    (hc : ∀ k, ContinuousOn (a k) discs) (hd : ∀ k, DifferentiableOn ℂ (a k) (interior discs))
    (k : ℝ) (hz : z ∈ discs) :
    (ofFunction a hm hc hd).hat k z = a k z :=
  rep_of_mem _ hz

theorem ψ_eq (k : ℝ) : P.ψ k = ⨆ z : discs, ‖P.hat k z‖ := by
  simp only [hat, rep_of_mem _ (Subtype.property _), ψ, ContinuousMap.norm_eq_iSup_norm]

theorem weighted_coeff (he : ε ≤ 1/10) {b : ℝ → ℝ} (hb : Measurable b)
    (hn : ∀ k, 0 ≤ b k) (h : Integrable (fun k => b k * P.ψ k) μ) (q : ℕ) :
    Integrable (fun k => b k * ‖P.coeff he q k‖) μ ∧
      (∫ k, b k * ‖P.coeff he q k‖ ∂μ) ≤ (20/3:ℝ)^q * ∫ k, b k * P.ψ k ∂μ := by
  have hm : AEStronglyMeasurable (fun k => b k * ‖P.coeff he q k‖) μ :=
    hb.aestronglyMeasurable.mul (P.coeff_measurable he q).norm.aestronglyMeasurable
  have hle (k : ℝ) : b k * ‖P.coeff he q k‖ ≤ (20/3:ℝ)^q * (b k * P.ψ k) := by
    rw [mul_left_comm ((20/3:ℝ)^q)]
    exact mul_le_mul_of_nonneg_left (P.coeff_bound he q k) (hn k)
  have hi := h.const_mul ((20/3:ℝ)^q)
  have hw := hi.mono' hm (ae_of_all _ fun k => by
    rw [Real.norm_of_nonneg (mul_nonneg (hn k) (norm_nonneg _))]
    exact hle k)
  rw [← integral_const_mul]
  exact ⟨hw, integral_mono hw hi hle⟩

end Field
end Gsqg.CompositionCauchy
