module

public import Gsqg.RadiusRemark

@[expose] public section

/-! # What the printed numbers in Remark 3.19 establish

At μ = 0.005, Remark 3.19(ii) (`nl:N6rem`) lists the following data for
α = 1/4, 1/2, 3/4 in that order. The quotients b₅/b₃² are 0.999805,
0.999672, 0.999451 and the relative sup errors are 6.07%, 7.81%, 10.03%.
The shorter displays give 0.9998, 0.9997, 0.9995 and 6%, 8%, 10%.

`Report` records the errors in percentage points. The rounding tests
allow perturbations of at most 0.0000005 in the quotients and 0.005
percentage points in the errors. They certify arithmetic on the printed
data and give no error bound for the underlying PDE computation.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace Gsqg.ReportedRatios

/-- Exponent, scale, reported quotient and error, then the two short displays. -/
inductive Report : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop where
  | quarter : Report (1/4) (1/200) (999805/1000000) (607/100) (9998/10000) 6
  | half : Report (1/2) (1/200) (999672/1000000) (781/100) (9997/10000) 8
  | threeQuarters : Report (3/4) (1/200) (999451/1000000) (1003/100) (9995/10000) 10

variable {α μ q p u v : ℝ}

/-- Strict half-unit tests avoid any convention for breaking ties.
The reported sup error exceeds 100 times the relative shortfall of
the scalar quotient when both are measured in percentage points. -/
def Comparison (x y u v : ℝ) : Prop :=
  |x-u| < 1/20000 ∧ |y-v| < 1/2 ∧ 0 < 100*(1-x) ∧ 100*(100*(1-x)) < y

/-- Conditional stability under half a unit in the last *printed* place
of each longer decimal. The intervals here are decimal rounding cells. -/
theorem robust (h : Report α μ q p u v) {x y : ℝ}
    (hx : |x-q| ≤ 1/2000000) (hy : |y-p| ≤ 1/200) : Comparison x y u v := by
  cases h <;> simp only [Comparison, abs_lt, abs_le] at * <;>
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith

/-- Unconditional arithmetic of the six printed numbers. -/
theorem printed (h : Report α μ q p u v) : Comparison q p u v :=
  robust h (by norm_num) (by norm_num)

/-- Even nonnegative data at finitely many positive arguments can be
matched by a nonnegative polynomial with any nonnegative right limit. -/
theorem nonnegative_samples (S : Finset ℝ) (hs : ∀ t ∈ S, 0 < t)
    (sample : ℝ → ℝ) (hn : ∀ t ∈ S, 0 ≤ sample t) {a : ℝ} (ha : 0 ≤ a) :
    ∃ P : Polynomial ℝ, (∀ t, 0 ≤ P.eval t) ∧ (∀ t ∈ S, P.eval t = sample t) ∧
      Tendsto (fun x : ℝ => P.eval x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨P,hP,hlim⟩ :=
    RadiusRemark.finite_samples S hs (fun t => Real.sqrt (sample t)) (Real.sqrt a)
  refine ⟨P^2,fun t => ?_,fun t ht => ?_,?_⟩
  · rw [Polynomial.eval_pow]
    exact sq_nonneg _
  · rw [Polynomial.eval_pow,hP t ht,Real.sq_sqrt (hn t ht)]
  · simpa only [Polynomial.eval_pow,Real.sq_sqrt ha] using hlim.pow 2

/-- A simultaneous example for the two positive numbers at the reported
scale. Either right limit can be freely chosen among nonnegative reals. -/
theorem report_limits (h : Report α μ q p u v) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ P Q : Polynomial ℝ, (∀ t, 0 ≤ P.eval t ∧ 0 ≤ Q.eval t) ∧
      P.eval μ = q ∧ Q.eval μ = p ∧
      Tendsto (fun t : ℝ => P.eval t) (𝓝[>] 0) (𝓝 a) ∧
      Tendsto (fun t : ℝ => Q.eval t) (𝓝[>] 0) (𝓝 b) := by
  have hp : 0 < μ ∧ 0 ≤ q ∧ 0 ≤ p := by cases h <;> norm_num
  have hs : ∀ t ∈ ({μ} : Finset ℝ), 0 < t := by simpa using hp.1
  obtain ⟨P,hP,hq,hl⟩ :=
    nonnegative_samples _ hs (fun _ => q) (fun _ _ => hp.2.1) ha
  obtain ⟨Q,hQ,he,hr⟩ :=
    nonnegative_samples _ hs (fun _ => p) (fun _ _ => hp.2.2) hb
  exact ⟨P,Q,fun t => ⟨hP t,hQ t⟩,hq μ (by simp),he μ (by simp),hl,hr⟩

/-- Coefficients of an odd scalar series with a prescribed finite prefix. -/
def extend (initial : ℕ → ℝ) (N : ℕ) (R : ℝ) (n : ℕ) : ℝ :=
  if n ≤ N then initial n else (1/R^2)^n

def Converges (f : ℕ → ℝ) (r : ℝ) : Prop :=
  Summable (fun n : ℕ => f n * r^(2*n+1))

theorem extension_radius (initial : ℕ → ℝ) (N : ℕ) {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    Converges (extend initial N R) r ↔ r < R := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [Converges,hR]
  have he : (fun n : ℕ => extend initial N R n * r^(2*n+1)) =ᶠ[atTop]
      (fun n : ℕ => (1/R^2)^n * r^(2*n+1)) := by
    filter_upwards [eventually_gt_atTop N] with n hn
    simp [extend,hn.not_ge]
  exact (summable_congr_atTop he).trans (by
    simpa using RadiusRemark.model_radius hR zero_lt_one hr)

/-- Any finite prefix, including the cubic and quintic coefficients,
allows both a radius proportional to μ and a fixed radius while
retaining the same sufficient interval. These scalar extensions have
no obligation to satisfy the wave recurrence. -/
theorem distinct_radii (initial : ℕ → ℝ) (N : ℕ) {c : ℝ}
    (hc : 0 < c) (hμ : 0 < μ) (hsmall : 2*c*μ < 1) :
    ∃ f g : ℕ → ℝ, (∀ n ≤ N, f n = initial n ∧ g n = initial n) ∧
      (∀ r ≥ 0, (Converges f r ↔ r < 2*c*μ) ∧ (Converges g r ↔ r < 1)) ∧
      (∀ r ∈ Icc 0 (c*μ), Converges f r ∧ Converges g r) := by
  have hR : 0 < 2*c*μ := by positivity
  refine ⟨extend initial N (2*c*μ),extend initial N 1,?_,?_,?_⟩
  · intro n hn
    simp [extend,hn]
  · intro r hr
    exact ⟨extension_radius _ _ hR hr,extension_radius _ _ zero_lt_one hr⟩
  · intro r hr
    have h : r < 2*c*μ := by linarith [hr.2]
    exact ⟨(extension_radius _ _ hR hr.1).mpr h,
      (extension_radius _ _ zero_lt_one hr.1).mpr (h.trans hsmall)⟩

end Gsqg.ReportedRatios
