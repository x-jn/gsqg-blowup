module

public import Gsqg.HeatAnalytic
public import Gsqg.StripSource
public import Gsqg.StripRegions
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# The field of older strips, ou:old

We differentiate the actual torus kernel away from the moving plateaux.
All derivatives are Fréchet derivatives on the lift with the maximum
norm. The plateau hypothesis uses the Euclidean radius of the paper.
-/

noncomputable section
open Set Filter Metric MeasureTheory Real
open scoped ContDiff Topology

namespace Gsqg.OldStrips

open HeatVelocity HeatRegularity StripSource StripSpace StripSpace.Parameters

variable {a : Parameters} {T r α : ℝ} {x : Point}

theorem radius_le (z : Point) : Kernel.radius z ≤ 3 / 2 * ‖z‖ := by
  unfold Kernel.radius
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  change Transport.square z ≤ _
  nlinarith [(Transport.square_bounds z).2,sq_nonneg ‖z‖]

theorem centered_zero (v : Family a T) (p : a.space × Icc 0 T)
    {j : ℕ} (hpos : 0 < r)
    (hp : ∀ i ≤ j, ∀ z, Kernel.radius z < 2*r → v.strip i p z = 1)
    (O : StripRegions.Rect (a.space × Icc 0 T))
    (hr : 2 * O.δ p * O.r p ≤ r) (hs : 2 * O.δ p * O.s p ≤ r) :
    ∀ z ∈ O.region p, v.centeredSum j p z = 0 := by
  intro z hz
  have hn : ‖z‖ ≤ r := by
    refine (O.region_in_ball (R := max (O.r p) (O.s p))
      (le_max_left _ _) (le_max_right _ _) hz).trans ?_
    rw [mul_max_of_nonneg _ _ (mul_nonneg (by norm_num) (O.pos p).le)]
    exact max_le hr hs
  have hb : Kernel.radius z < 2*r := by linarith [radius_le z]
  apply Finset.sum_eq_zero
  intro i hi
  rw [hp i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) z hb, sub_self, mul_zero]

/-- The spatial integral is over a fixed compact subset away from the
singularity for each strip and fixed time. The kernel may be tensor-valued. -/
def localField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set Point) (f : Field) (k : Point → E) (x : Point) :=
  ∫ z in K, f z • k (x-z)

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K U : Set Point} {f : Field} {k : Point → E}

theorem local_derivative (hK : IsCompact K) (hU : IsOpen U) (hf : Continuous f)
    (hk : ∀ x ∈ U, ∀ z ∈ K, ContDiffAt ℝ ∞ k (x-z)) (hx : x ∈ U) :
    HasFDerivAt (localField K f k) (localField K f (fderiv ℝ k) x) x := by
  let F := fun y z : Point => f z • k (y-z)
  have hc : ContinuousOn F.uncurry (U ×ˢ K) := by
    apply (hf.comp continuous_snd).continuousOn.smul
    intro p hp
    exact ((hk _ hp.1 _ hp.2).continuousAt.comp
      (f := fun p : Point × Point => p.1-p.2)
      (continuous_fst.sub continuous_snd).continuousAt).continuousWithinAt
  have hd (y : Point) (hy : y ∈ U) (z : Point) (hz : z ∈ K) :
      HasFDerivAt (fun w => F w z) (f z • fderiv ℝ k (y-z)) y := by
    have h := ((hk _ hy _ hz).differentiableAt (by simp)).hasFDerivAt
    have hh := (h.comp (f := fun w => w-z) y (hasFDerivAt_sub_const z)).const_smul (f z)
    rw [ContinuousLinearMap.comp_id] at hh
    exact hh
  have hcd : ContinuousOn (fun p => fderiv ℝ (fun w => F w p.2) p.1) (U ×ˢ K) := by
    have hc' : ContinuousOn (fun p : Point × Point => fderiv ℝ k (p.1-p.2))
        (U ×ˢ K) := by
      intro p hp
      exact (((hk _ hp.1 _ hp.2).continuousAt_fderiv (by simp)).comp
        (f := fun p : Point × Point => p.1-p.2)
        (continuous_fst.sub continuous_snd).continuousAt).continuousWithinAt
    exact ((hf.comp continuous_snd).continuousOn.smul hc').congr
      (fun p hp => (hd p.1 hp.1 p.2 hp.2).fderiv)
  have H := hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space (μ := volume)
    (F := F) (hU.mem_nhds hx) hK hK.measure_lt_top.ne Subset.rfl hc
    (fun z hz y hy => (hd y hy z hz).differentiableAt.differentiableWithinAt) hcd
  apply H.congr_fderiv
  exact setIntegral_congr_fun hK.measurableSet fun z hz => (hd x hx z hz).fderiv

theorem local_bound (hK : IsCompact K) (hU : IsOpen U) (hf : Continuous f)
    (hk : ∀ x ∈ U, ∀ z ∈ K, ContDiffAt ℝ ∞ k (x-z)) (hx : x ∈ U)
    (n : ℕ) {B : Point → ℝ} (hi : Integrable B) (hn : ∀ z, 0 ≤ B z)
    (hb : ∀ z ∈ K, ‖f z‖ * ‖iteratedFDeriv ℝ n k (x-z)‖ ≤ B z) :
    ‖iteratedFDeriv ℝ n (localField K f k) x‖ ≤ ∫ z, B z := by
  induction n generalizing E with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    refine (norm_integral_le_of_norm_le (hi.integrableOn (s := K)) ?_).trans
      (setIntegral_le_integral hi (Eventually.of_forall hn))
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    rw [norm_smul]
    simpa only [norm_iteratedFDeriv_zero] using hb z hz
  | succ n ih =>
    have he : fderiv ℝ (localField K f k) =ᶠ[𝓝 x] localField K f (fderiv ℝ k) :=
      eventuallyEq_of_mem (hU.mem_nhds hx) fun _ hy =>
        (local_derivative hK hU hf hk hy).fderiv
    rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv ℝ n).eq_of_nhds]
    apply ih (fun y hy z hz => (hk y hy z hz).fderiv_right (m := ∞) (by simp))
    intro z hz
    rw [norm_iteratedFDeriv_fderiv]
    exact hb z hz

end Integral

/-- The factor used for all orders of the analytic estimate. -/
def analytic (C : ℝ) (n : ℕ) : ℝ := C^(n+2) * (n+1).factorial

theorem kernel_decay {z : Point} {C : ℝ} (hα : 0 < α) (h1 : α < 1)
    (hC : 0 < C) (hk : ∀ y : Point, ‖y‖ ≤ 3*π/2 → y ≠ 0 → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (kernel α) y‖ ≤ C^(n+1) * n.factorial *
        Kernel.radius y ^ (-1-α-n))
    (hr : 0 < r) (hx : ‖x‖ ≤ r) (hr' : r ≤ π/2) (hz : z ∈ cell)
    (hz' : 4*r/3 ≤ ‖z‖) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) (kernel α) (x-z)‖ ≤
      analytic (8*C) n * (r^n)⁻¹ * Kernel.tail α r z := by
  have hrz : r < ‖z‖ := by linarith
  have hd : ‖z‖ / 4 ≤ ‖x-z‖ := by linarith [norm_sub_norm_le z x, norm_sub_rev x z]
  have hne : x-z ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [TorusKernel.cell_eq, mem_closedBall_zero_iff] at hz
  have hu : ‖x-z‖ ≤ 3*π/2 := by linarith [norm_sub_le x z]
  have hp : 0 < ‖z‖ := hr.trans hrz
  have hg : ‖z‖ / 4 ≤ Kernel.radius (x-z) := hd.trans (Kernel.norm_le_radius _)
  have hm : Kernel.radius (x-z) ^ (-1-α-((n+1:ℕ):ℝ)) ≤
      (8:ℝ)^(n+2) * (r^n)⁻¹ * Kernel.tail α r z := by
    rw [Kernel.tail, indicator_of_mem (show ‖z‖ ∈ Ioi r from hrz)]
    push_cast
    have hpow : (4:ℝ)^(2+α) ≤ 64 := by
      apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
        (by linarith : 2+α ≤ 3)).trans
      norm_num
    calc
      _ ≤ (‖z‖ / 4) ^ (-1-α-(n+1:ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hg (by linarith)
      _ = (4:ℝ)^(2+α) * 4^n * (‖z‖^n)⁻¹ * ‖z‖ ^ (-2-α) := by
        rw [show (-1-α-(n+1:ℝ)) = (-2-α) + -(n:ℝ) by ring,
          Real.rpow_add (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
          Real.div_rpow hp.le (by norm_num), show -2-α = -(2+α) by ring,
          Real.rpow_neg hp.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4), div_pow, inv_div, div_eq_mul_inv, inv_inv]
        ring
      _ ≤ _ := by
        have h4 : (4:ℝ)^(2+α) * 4^n ≤ 8^(n+2) := by
          rw [pow_add,mul_comm ((8:ℝ)^n)]
          exact mul_le_mul (hpow.trans (by norm_num)) (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
            (by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul h4
          (inv_anti₀ (by positivity) (pow_le_pow_left₀ hr.le hrz.le n)) (by positivity) (by positivity)) (by positivity)
  refine (hk _ hu hne _).trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_)
  rw [analytic,mul_pow]
  ring

/-- The single-strip derivative estimate (ou:old0), with order n+1.
The uniform coefficient is independent of the width and of the field. -/
theorem single_bound (hα : 0 < α) (h1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r a : ℝ} {f : Field}, 0 < r → r < π/2 →
      Continuous f → (∀ z, ‖f z‖ ≤ a) → (∀ z, Kernel.radius z < 2*r → f z = 0) →
      ∀ {x : Point}, ‖x‖ ≤ r → ∀ n : ℕ,
        ‖iteratedFDeriv ℝ (n+1) (TorusKernel.velocity (kernel α) f) x‖ ≤
          analytic C n * (r^n)⁻¹ * (8/α) * (a * r ^ (-α)) := by
  obtain ⟨C,hC,hk⟩ := HeatAnalytic.kernel_bounds hα h1
  refine ⟨8*C, by positivity, ?_⟩
  intro r a f hr hrπ hf ha hz x hx n
  have ha' := (norm_nonneg _).trans (ha 0)
  let K := cell \ ball (0:Point) (4*r/3)
  let U := ball (0:Point) (min (4*r/3) (π/2))
  have hK : IsCompact K := Gradient.cell_compact.diff isOpen_ball
  have hu : x ∈ U := mem_ball_zero_iff.mpr
    (lt_min (by linarith) (hx.trans_lt hrπ))
  have he : TorusKernel.velocity (kernel α) f = localField K f (kernel α) := by
    funext y
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      sdiff_subset (fun z hh => ?_)
    have hh' : ‖z‖ < 4*r/3 :=
      mem_ball_zero_iff.mp (by by_contra hn; exact hh.2 ⟨hh.1,hn⟩)
    rw [hz _ (by linarith [radius_le z]), zero_smul]
  have hs : ∀ y ∈ U, ∀ z ∈ K, ContDiffAt ℝ ∞ (kernel α) (y-z) := by
    intro y hy z h
    have hne : y-z ≠ 0 := sub_ne_zero.mpr fun e =>
      h.2 (e ▸ ball_subset_ball (min_le_left _ _) hy)
    have hc := h.1
    rw [TorusKernel.cell_eq, mem_closedBall_zero_iff] at hc
    have hsize := (mem_ball_zero_iff.mp hy).trans_le (min_le_right _ _)
    have hm := box_mem (show ‖y-z‖ ≤ 3*π/2 by linarith [norm_sub_le y z])
    exact (component_smooth hα h1 (show HeatBound.UnitDirection (0,-1) by
      simp [HeatBound.UnitDirection]) hm hne).prodMk
      (component_smooth hα h1 (show HeatBound.UnitDirection (1,0) by
        simp [HeatBound.UnitDirection]) hm hne)
  obtain ⟨hi,ht⟩ := Kernel.tail_integral hα hr
  have hp : 0 ≤ analytic (8*C) n := by unfold analytic; positivity
  rw [he]
  refine (local_bound hK isOpen_ball hf hs hu (n+1)
    (hi.const_mul (a * (analytic (8*C) n * (r^n)⁻¹)))
    (fun z => mul_nonneg (by positivity) (Kernel.tail_nonneg _ _ z)) ?_).trans_eq ?_
  · intro z h
    have hd : 4*r/3 ≤ ‖z‖ := le_of_not_gt fun h' => h.2 (mem_ball_zero_iff.mpr h')
    rw [mul_assoc]
    exact mul_le_mul (ha z)
      (kernel_decay hα h1 hC (fun y hy hne m =>
        (le_add_of_nonneg_left (norm_nonneg _)).trans ((hk y hy m).2 hne))
        hr hx hrπ.le h.1 hd n) (norm_nonneg _) ha'
  · rw [integral_const_mul,ht]
    ring

section Prefix

variable (v : Family a T) (p : a.space × Icc 0 T)

def term (i : ℕ) : Field := fun z => a.amplitude p.1 i * (v.strip i p z - 1)

theorem term_smooth (i : ℕ) : SmoothPeriodic (term v p i) := by
  obtain ⟨q,hq,he,_⟩ := v.passives p.1
  have hs : SmoothPeriodic (v.strip i p) := by
    rw [← he i p.2]
    exact ⟨(hq.smooth i).comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨p.2.property,trivial⟩), hq.periodic i _ p.2.property⟩
  exact ⟨contDiff_const.mul (hs.1.sub contDiff_const), fun z k => by
    rw [term,hs.2 z k]; rfl⟩

theorem term_bound (h : StripData.Conclusions a) (i : ℕ) (z : Point) :
    ‖term v p i z‖ ≤ a.amplitude p.1 i := by
  have hz : v.strip i p z ∈ Icc (0:ℝ) 1 :=
    (a.stripBounds p.1.property).range i (v.back p z)
  rw [term,norm_mul,Real.norm_eq_abs,abs_of_pos (h.amplitudes _ _),Real.norm_eq_abs]
  exact mul_le_of_le_one_right (h.amplitudes _ _).le
    (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)

theorem prefix_velocity (hα : 0 < a.α) (h1 : a.α < 1)
    (h : StripData.Conclusions a) (j : ℕ) :
    TorusKernel.velocity (kernel a.α) (v.centeredSum j p) =
      fun z => ∑ i ∈ Finset.range (j+1), TorusKernel.velocity (kernel a.α) (term v p i) z := by
  funext z
  change (∫ y in cell, (∑ i ∈ Finset.range (j+1), term v p i y) • kernel a.α (z-y)) = _
  simp_rw [Finset.sum_smul]
  exact integral_finsetSum _ fun i _ => convolution_exists hα h1
    (term_smooth v p i).1.continuous.aestronglyMeasurable
    (Eventually.of_forall (term_bound v p h i)) z

theorem prefix_smooth (hα : 0 < a.α) (h1 : a.α < 1)
    (h : StripData.Conclusions a) (j : ℕ) :
    ContDiff ℝ ∞ (TorusKernel.velocity (kernel a.α) (v.centeredSum j p)) := by
  rw [prefix_velocity v p hα h1 h]
  refine ContDiff.sum fun i _ => ?_
  rw [velocity_eq_synthesis hα h1 (term_smooth v p i)]
  exact Synthesis.velocity_smooth (h1.le.trans (by norm_num)) (term_smooth v p i)

theorem prefix_zero (h1 : a.α < 1) (j : ℕ) :
    TorusKernel.velocity (kernel a.α) (v.centeredSum j p) 0 = 0 := by
  have he (z : Point) : v.centeredSum j p (-z) = v.centeredSum j p z := by
    simp only [Family.centeredSum,v.strip_even h1.le]
  have hv := TorusKernel.velocity_odd he (kernel_odd a.α) 0
  rw [neg_zero] at hv
  have h₁ := congrArg Prod.fst hv
  have h₂ := congrArg Prod.snd hv
  ext <;> simp at h₁ h₂ ⊢ <;> linarith

/-- All numerical strip parameters refer to a single time. The zeroth
index in the finite prefix is the first strip of the paper. -/
structure Prefix (j : ℕ) (R : ℕ → ℝ) (A : ℝ) : Prop where
  positive : ∀ i ≤ j, 0 < R i
  small : ∀ i ≤ j, R i < π/2
  nested : ∀ i ≤ j, R j ≤ R i
  rate : ∀ i ≤ j, a.amplitude p.1 i * (R i) ^ (-a.α) ≤ A * Scales.H (a.L 0) i
  plateau : ∀ i ≤ j, ∀ z, Kernel.radius z < 2*R i → v.strip i p z = 1

variable {v p}

theorem merge {C D : ℝ} (hC : 0 < C) (hD : 0 ≤ D) (n : ℕ) :
    analytic C n * D ≤ analytic (C * (1+D)) n := by
  have he := pow_le_pow_right₀ (show 1 ≤ 1+D by linarith) (by omega : 1 ≤ n+2)
  rw [pow_one] at he
  rw [analytic, analytic, mul_pow, mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : D ≤ (1+D)^(n+2)) (by positivity)) (by positivity)

/-- The actual prefix, with a single analytic constant for all indices,
all times and all admissible data. This gives (ou:old1) at order n+1. -/
theorem prefix_bound {A : ℝ} (hα : 0 < α) (h1 : α < 1) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Parameters} {T : ℝ}, a.α = α → StripData.Conclusions a →
      8 ≤ log (a.L 0) → 0 < a.L 0 → ∀ {v : Family a T} {p : a.space × Icc 0 T} {j : ℕ}
      {R : ℕ → ℝ}, Prefix v p j R A → ∀ {x : Point}, ‖x‖ ≤ R j → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ (n+1) (TorusKernel.velocity (kernel a.α) (v.centeredSum j p)) x‖ ≤
        analytic C n * Scales.H (a.L 0) j * ((R j)^n)⁻¹ := by
  obtain ⟨C,hC,hk⟩ := single_bound hα h1
  let D := 2 * (8 / α) * A
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨C*(1+D), by positivity, ?_⟩
  intro a T he h hb hb' v p j R hp x hx n
  subst α
  have hs (i : ℕ) : ContDiff ℝ ∞ (TorusKernel.velocity (kernel a.α) (term v p i)) := by
    rw [velocity_eq_synthesis hα h1 (term_smooth v p i)]
    exact Synthesis.velocity_smooth (h1.le.trans (by norm_num)) (term_smooth v p i)
  have ham := hp.positive _ le_rfl
  have hpos : 0 ≤ analytic C n := by unfold analytic; positivity
  have hsum : ∑ i ∈ Finset.range (j+1), Scales.H (a.L 0) i ≤ 2 * Scales.H (a.L 0) j := by
    simpa only [pow_one] using Scales.sum_H_pow hb hb' (k := 1) le_rfl j
  rw [prefix_velocity v p hα h1 h, iteratedFDeriv_fun_sum_apply
    (fun i _ => ((hs i).of_le (by simp)).contDiffAt)]
  refine (norm_sum_le _ _).trans ?_
  let E := analytic C n * ((R j)^n)⁻¹ * (8/a.α) * A
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), E * Scales.H (a.L 0) i := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hz (z : Point) (hz : Kernel.radius z < 2*R i) : term v p i z = 0 := by
        rw [term,hp.plateau i hij z hz,sub_self,mul_zero]
      refine (hk (hp.positive _ hij) (hp.small _ hij) (term_smooth v p i).1.continuous
        (term_bound v p h i) hz (hx.trans (hp.nested _ hij)) n).trans ?_
      unfold E
      rw [mul_assoc (_ * _ * _) A]
      have hpow := inv_anti₀ (by positivity) (pow_le_pow_left₀ ham.le (hp.nested i hij) n)
      have hi' := hp.positive i hij
      have ha := h.amplitudes p.1 i
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hpos) (by positivity))
        (hp.rate i hij) (by positivity) (by positivity)
    _ ≤ E * (2 * Scales.H (a.L 0) j) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by unfold E; positivity)
    _ = analytic C n * D * Scales.H (a.L 0) j * ((R j)^n)⁻¹ := by
      unfold E D
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (merge hC hD n) (Scales.H_pos _ _).le) (by positivity)

end Prefix

section Central

variable {U : Point → Point} {L : ℝ} {M : Point →L[ℝ] Point}

theorem linear (hs : ContDiff ℝ ∞ U) (hz : U 0 = 0)
    (hb : ∀ z, ‖z‖ ≤ r → ‖iteratedFDeriv ℝ 1 U z‖ ≤ L) (hx : ‖x‖ ≤ r) :
    ‖U x‖ ≤ L * ‖x‖ := by
  have hd (y : Point) (hy : y ∈ closedBall (0:Point) r) : ‖fderiv ℝ U y‖ ≤ L := by
    rw [← norm_iteratedFDeriv_one]
    exact hb y (mem_closedBall_zero_iff.mp hy)
  have h := (convex_closedBall (0:Point) r).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hs.differentiable (by simp) y) hd
    (mem_closedBall_self ((norm_nonneg _).trans hx)) (mem_closedBall_zero_iff.mpr hx)
  rwa [hz,sub_zero,sub_zero] at h

theorem derivative_remainder (hs : ContDiff ℝ ∞ U) (hm : M = fderiv ℝ U 0)
    (hb : ∀ z, ‖z‖ ≤ r → ‖iteratedFDeriv ℝ 2 U z‖ ≤ L) (hx : ‖x‖ ≤ r) :
    ‖fderiv ℝ U x - M‖ ≤ L * ‖x‖ := by
  have hd (y : Point) (hy : y ∈ closedBall (0:Point) r) :
      ‖fderiv ℝ (fderiv ℝ U) y‖ ≤ L := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact hb y (mem_closedBall_zero_iff.mp hy)
  have h := (convex_closedBall (0:Point) r).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y) hd
    (mem_closedBall_self ((norm_nonneg _).trans hx)) (mem_closedBall_zero_iff.mpr hx)
  rwa [← hm,sub_zero] at h

theorem quadratic (hs : ContDiff ℝ ∞ U) (hz : U 0 = 0) (hm : M = fderiv ℝ U 0)
    (hb : ∀ z, ‖z‖ ≤ r → ‖iteratedFDeriv ℝ 2 U z‖ ≤ L) (hx : ‖x‖ ≤ r) :
    ‖U x - M x‖ ≤ L * ‖x‖^2 := by
  have hl := (norm_nonneg _).trans (hb x hx)
  have hd (y : Point) (hy : y ∈ closedBall (0:Point) ‖x‖) :
      ‖fderiv ℝ (fun z => U z - M z) y‖ ≤ L * ‖x‖ := by
    have he := ((hs.differentiable (by simp) y).hasFDerivAt.sub
      (M.hasFDerivAt (x := y))).fderiv
    change ‖fderiv ℝ (U - ⇑M) y‖ ≤ L * ‖x‖
    rw [he]
    have hy' := mem_closedBall_zero_iff.mp hy
    exact (derivative_remainder hs hm hb (hy'.trans hx)).trans
      (mul_le_mul_of_nonneg_left hy' hl)
  have h := (convex_closedBall (0:Point) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hs.differentiable (by simp) y).sub (M.differentiableAt)) hd
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.mpr le_rfl)
  simp only [Pi.sub_apply,hz,map_zero,sub_zero,mul_assoc,← sq] at h
  exact h

variable {v : Family a T} {p : a.space × Icc 0 T} {A : ℝ} {j : ℕ} {R : ℕ → ℝ}

theorem Prefix.zero_region (hp : Prefix v p j R A) (O : StripRegions.Rect (a.space × Icc 0 T))
    (hr : 2 * O.δ p * O.r p ≤ R j) (hs : 2 * O.δ p * O.s p ≤ R j) :
    ∀ z ∈ O.region p, v.centeredSum j p z = 0 :=
  centered_zero v p (hp.positive _ le_rfl) (fun i hi z hz =>
    hp.plateau i hi z (hz.trans_le (by linarith [hp.nested i hi]))) O hr hs

/-- Both estimates in (ou:old1) and the linearisation used in (ou:old2),
with the actual physical gradient rather than a projected surrogate. -/
theorem estimates {A : ℝ} (hα : 0 < α) (h1 : α < 1) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Parameters} {T : ℝ}, a.α = α → StripData.Conclusions a →
      8 ≤ log (a.L 0) → 0 < a.L 0 → ∀ {v : Family a T} {p : a.space × Icc 0 T} {j : ℕ}
      {R : ℕ → ℝ}, Prefix v p j R A →
      let V := TorusKernel.velocity (kernel a.α) (v.centeredSum j p)
      ∀ {x : Point}, ‖x‖ ≤ R j →
        (∀ n : ℕ, ‖iteratedFDeriv ℝ (n+1) V x‖ ≤
          analytic C n * Scales.H (a.L 0) j * ((R j)^n)⁻¹) ∧
        ‖V x‖ ≤ analytic C 0 * Scales.H (a.L 0) j * ‖x‖ ∧
        ‖fderiv ℝ V x - fderiv ℝ V 0‖ ≤ analytic C 1 * Scales.H (a.L 0) j / R j * ‖x‖ ∧
        ‖V x - fderiv ℝ V 0 x‖ ≤ analytic C 1 * Scales.H (a.L 0) j / R j * ‖x‖^2 := by
  obtain ⟨C,hC,hD⟩ := prefix_bound hα h1 hA
  refine ⟨C,hC,?_⟩
  intro a T he h hb hb' v p j R hp V x hx
  subst α
  have hs := prefix_smooth v p hα h1 h j
  have hz := prefix_zero v p h1 j
  have hd (z : Point) (hm : ‖z‖ ≤ R j) : ‖iteratedFDeriv ℝ 2 V z‖ ≤
      analytic C 1 * Scales.H (a.L 0) j / R j := by
    simpa only [pow_one,div_eq_mul_inv] using hD (a := a) rfl h hb hb' hp hm 1
  refine ⟨hD (a := a) rfl h hb hb' hp hx, linear hs hz (fun z hm => ?_) hx,
    derivative_remainder hs rfl hd hx,quadratic hs hz rfl hd hx⟩
  simpa only [pow_zero,inv_one,mul_one] using hD (a := a) rfl h hb hb' hp hm 0

end Central

section Absorption

/-- The large local box in (ou:par2), distinct from the smaller D. -/
def outer (l : ℝ) : ℝ := exp (√l/10)

theorem threshold (K : ℝ) : ∀ᶠ b : ℝ in atTop, ∀ n : ℕ,
    2 ≤ Scales.Q b (n+1) ∧ 8*K ≤ Scales.Q b (n+1) ∧
    Scales.H b n ≤ Scales.Q b (n+1)^2 ∧
    Scales.Q b (n+1)^13 ≤ outer (Scales.L b n) := by
  have hq : Tendsto (fun x : ℝ => exp (log x ^ 2)) atTop atTop := by
    simpa only [Function.comp_def, pow_two] using Real.tendsto_exp_atTop.comp
      (Real.tendsto_log_atTop.atTop_mul_atTop₀ Real.tendsto_log_atTop)
  have he := Scales.all_strips (Scales.Q_subpower (N := 13)
    (show (0:ℝ) < 1/10 by norm_num) (show (0:ℝ) < 1/2 by norm_num))
  filter_upwards [eventually_gt_atTop 0,
    Scales.all_strips (hq.eventually_ge_atTop (max 2 (8*K))),he] with b hb hq' hd n
  have hq'' : max 2 (8*K) ≤ Scales.Q b (n+1) := hq' (n+1)
  refine ⟨(le_max_left _ _).trans hq'', (le_max_right _ _).trans hq'',?_,?_⟩
  · refine (Scales.Hp_bound hb n).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (Scales.one_le_Q _ _) (by norm_num)
  · rw [outer,sqrt_eq_rpow,← Real.rpow_natCast,Scales.Q,Scales.L_succ,
      show (↑(13:ℕ) : ℝ) = 13 by norm_num,show (Scales.L b n) ^ (1/2 : ℝ) / 10 =
      1 / 10 * (Scales.L b n) ^ (1/2 : ℝ) by ring]
    exact hd n

variable {l Q K H δ : ℝ}

theorem fits (hq : 2 ≤ Q) (hd : Q^13 ≤ outer l) (hr : 0 < r)
    (_hδ : 0 < δ) (hw : δ ≤ exp (-(9/10)*√l) * r) :
    2*δ*(Q^5*outer l) ≤ r := by
  have hq' : 1 ≤ Q := by linarith
  have hpos : 0 < Q := by linarith
  have h1 : 2*Q^5 ≤ outer l := by
    calc
      _ ≤ Q^6 := by rw [pow_succ Q 5,mul_comm 2]; gcongr
      _ ≤ _ := (pow_le_pow_right₀ hq' (by norm_num : 6 ≤ 13)).trans hd
  have hD : 0 < outer l := exp_pos _
  calc
    _ = δ * (2*Q^5) * outer l := by ring
    _ ≤ exp (-(9/10)*√l) * r * outer l * outer l := by gcongr
    _ = exp (-(9/10)*√l + √l/10 + √l/10) * r := by
      rw [outer, exp_add, exp_add]; ring
    _ ≤ r := mul_le_of_le_one_left hr.le (Real.exp_le_one_iff.mpr (by
      linarith [Real.sqrt_nonneg l]))

theorem absorb (hq : 2 ≤ Q) (hd : Q^13 ≤ outer l)
    (hr : 0 < r) (hδ : 0 < δ) (hw : δ ≤ exp (-(9/10)*√l) * r)
    (hK : 0 ≤ K) (hk : 8*K ≤ Q) (hH : 0 ≤ H) (hh : H ≤ Q^2)
    (hx : ‖x‖ ≤ 2*δ*(Q^5*outer l)) :
    K * H / r * ‖x‖^2 ≤ δ/2 * exp (-√l/2) := by
  have hq' : 0 < Q := by linarith
  have hD : 0 < outer l := exp_pos _
  have hδ' : δ / r ≤ exp (-(9/10)*√l) := (div_le_iff₀ hr).mpr hw
  have hp : 8*K*H*Q^10 ≤ outer l := by
    refine le_trans ?_ hd
    calc
      _ ≤ Q * Q^2 * Q^10 := by gcongr
      _ = _ := by ring
  calc
    _ ≤ K * H / r * (2*δ*(Q^5*outer l))^2 := by gcongr
    _ = δ/2 * ((δ/r) * (8*K*H*Q^10) * (outer l)^2) := by ring
    _ ≤ δ/2 * (exp (-(9/10)*√l) * outer l * (outer l)^2) := by gcongr
    _ = δ/2 * exp (-(9/10)*√l + √l/10 + √l/10 + √l/10) := by
      rw [outer,exp_add,exp_add,exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith [Real.sqrt_nonneg l])) (by positivity)

end Absorption

/-- Direct transfer from physical widths and rates to the hypotheses
of the prefix estimates. The amplitude and radius use the same time. -/
theorem prefix_of_widths {γ : ℝ} {δ : ℕ → ℝ} {j : ℕ} {v : Family a T}
    {p : a.space × Icc 0 T} (hγ : 0 < γ)
    (hd : ∀ i ≤ j, 0 < δ i) (hπ : γ * δ 0 < π/2)
    (hmono : ∀ i < j, δ (i+1) ≤ δ i)
    (hν : ∀ i ≤ j, a.amplitude p.1 i * (δ i)^(-a.α) ≤ 2 * Scales.H (a.L 0) i)
    (hplateau : ∀ i ≤ j, ∀ z, Kernel.radius z < 2*(γ*δ i) → v.strip i p z = 1) :
    Prefix v p j (fun i => γ*δ i) (2 * γ^(-a.α)) := by
  have hm (i k : ℕ) (hik : i ≤ k) (hk : k ≤ j) : δ k ≤ δ i := by
    induction k, hik using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (hmono k hk).trans (ih (Nat.le_of_succ_le hk))
  refine ⟨fun i hi => mul_pos hγ (hd i hi), fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    hplateau⟩
  · exact (mul_le_mul_of_nonneg_left (hm 0 i (Nat.zero_le _) hi) hγ.le).trans_lt hπ
  · exact mul_le_mul_of_nonneg_left (hm i j hi le_rfl) hγ.le
  · rw [Real.mul_rpow hγ.le (hd _ hi).le, mul_left_comm,
      mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hν i hi) (by positivity)

/-- Uniform form of the central Taylor estimate in (ou:C1). The threshold
is chosen before the time, data, index and moving frame. -/
theorem central {A : ℝ} (hα : 0 < α) (h1 : α < 1) (hA : 0 ≤ A) :
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters} {T : ℝ}, a.α = α → a.L 0 = b →
      StripData.Conclusions a → ∀ {v : Family a T} {p : a.space × Icc 0 T}
      {j : ℕ} {R : ℕ → ℝ}, Prefix v p j R A →
      ∀ N : StripRegions.Rect (a.space × Icc 0 T),
      N.δ p ≤ exp (-(9/10)*√(Scales.L b j)) * R j →
      let V := TorusKernel.velocity (kernel a.α) (v.centeredSum j p)
      ∀ M : Point →L[ℝ] Point, M = fderiv ℝ V 0 →
      ∀ ζ : Point, ‖ζ‖ ≤ Scales.Q b (j+1)^5 * outer (Scales.L b j) →
      ‖V (N.forward p ζ) - M (N.forward p ζ)‖ ≤
        N.δ p / 2 * exp (-√(Scales.L b j)/2) := by
  obtain ⟨C,hC,he⟩ := estimates hα h1 hA
  filter_upwards [threshold (analytic C 1),eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop 8] with b hs hb hlog
  intro a T ha hL h v p j R hp N hw V M hm ζ hz
  obtain ⟨hq,hk,hh,hd⟩ := hs j
  have hr := hp.positive j le_rfl
  have hδ := N.pos p
  have hx := (N.forward_norm p ζ).2.trans
    (mul_le_mul_of_nonneg_left hz (by positivity))
  have ht := (he ha h (hL.symm ▸ hlog) (hL.symm ▸ hb) hp
    (hx.trans (fits hq hd hr hδ hw))).2.2.2
  rw [hm]
  refine ht.trans ?_
  rw [hL]
  exact absorb hq hd hr hδ hw (by unfold analytic; positivity) hk
    (Scales.H_pos _ _).le hh hx

theorem centered_smooth (v : Family a T) (j : ℕ) (p : a.space × Icc 0 T) :
    SmoothPeriodic (v.centeredSum j p) := by
  change SmoothPeriodic (fun z => ∑ i ∈ Finset.range (j+1), term v p i z)
  refine ⟨ContDiff.sum (fun i _ => (term_smooth v p i).1), ?_⟩
  intro z k
  exact Finset.sum_congr rfl (fun i _ => (term_smooth v p i).2 z k)

/-- First part of (ou:C1), valid for either the original or the doubled
older rectangle. Only the frame widths and the plateau conditions enter. -/
theorem zero_box : ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters} {T A : ℝ}
    {v : Family a T} {p : a.space × Icc 0 T} {j : ℕ} {R : ℕ → ℝ}, Prefix v p j R A →
    ∀ O : StripRegions.Rect (a.space × Icc 0 T),
    O.δ p ≤ exp (-(9/10)*√(Scales.L b j)) * R j →
    O.r p ≤ 2 * outer (Scales.L b j) * Scales.Q b (j+1)^4 →
    O.s p ≤ 2 * outer (Scales.L b j) →
    ∀ z ∈ O.region p, v.centeredSum j p z = 0 := by
  filter_upwards [threshold 0] with b hb
  intro a T A v p j R hp O hw hr hs
  obtain ⟨hq,_,_,hd⟩ := hb j
  have hδ := O.pos p
  have hf := fits hq hd (hp.positive j le_rfl) hδ hw
  have hq' := Scales.Q_pos b (j+1)
  have hd' : 0 ≤ outer (Scales.L b j) := (Real.exp_pos _).le
  have hwide : 2 * outer (Scales.L b j) * Scales.Q b (j+1)^4 ≤
      Scales.Q b (j+1)^5 * outer (Scales.L b j) := by
    rw [mul_right_comm, pow_succ _ 4, mul_comm (_^4)]
    gcongr
  have hshort := le_mul_of_one_le_right
    (show 0 ≤ 2*outer (Scales.L b j) by positivity)
    (one_le_pow₀ (Scales.one_le_Q b (j+1)) (n := 4))
  exact hp.zero_region O
    ((mul_le_mul_of_nonneg_left (hr.trans hwide) (by positivity)).trans hf)
    ((mul_le_mul_of_nonneg_left (hs.trans (hshort.trans hwide)) (by positivity)).trans hf)

/-- After the inverse moving frame, the residual in (ou:split) is at
most one. The matrix is identified with the derivative of the Fourier
velocity of the true centered prefix. -/
theorem transformed {A : ℝ} (hα : 0 < α) (h1 : α < 1) (hA : 0 ≤ A) :
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters} {T : ℝ}, a.α = α → a.L 0 = b →
      StripData.Conclusions a → ∀ {v : Family a T} {p : a.space × Icc 0 T}
      {j : ℕ} {R : ℕ → ℝ}, Prefix v p j R A →
      ∀ N : StripRegions.Rect (a.space × Icc 0 T),
      N.δ p ≤ exp (-(9/10)*√(Scales.L b j)) * R j →
      ∀ M : Point →L[ℝ] Point, M = fderiv ℝ (Synthesis.velocity a.α (v.centeredSum j p)) 0 →
      ∀ ζ : Point, ‖ζ‖ ≤ Scales.Q b (j+1)^5 * outer (Scales.L b j) →
      ‖N.inverse p (TorusKernel.velocity (kernel a.α) (v.centeredSum j p) (N.forward p ζ) -
        M (N.forward p ζ))‖ ≤ exp (-√(Scales.L b j)/2) := by
  filter_upwards [central hα h1 hA] with b hs
  intro a T ha hL h v p j R hp N hw M hm ζ hz
  subst α
  rw [← velocity_eq_synthesis hα h1 (centered_smooth v j p)] at hm
  have hq := hs rfl hL h hp N hw M hm ζ hz
  let y := TorusKernel.velocity (kernel a.α) (v.centeredSum j p) (N.forward p ζ) -
    M (N.forward p ζ)
  have hd := (N.forward_norm p (N.inverse p y)).1
  rw [N.forward_inverse] at hd
  change ‖y‖ ≤ _ at hq
  exact le_of_mul_le_mul_left (hd.trans (by linarith only [hq])) (N.pos p)

end Gsqg.OldStrips
