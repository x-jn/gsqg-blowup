module

public import Gsqg.TorusRate
public import Gsqg.TerminalMatrix

@[expose] public section

/-!
# The true rate in the matrix test

Apply the periodic time derivative estimate to the actual centered sum
in the outer map. Compare entries in physical time, before the projection.
The exclusion radius in the integral can exceed the radius of the mask.
-/

noncomputable section
open Set Real Module
open scoped ContDiff NNReal
namespace Gsqg.TorusRateTest
open StripSource StripSpace StripSpace.Parameters StripMatrix TorusRate

variable {a : Parameters} {T : ℝ}

/-- The initial sum is transported by the single velocity of the entire
series. The resulting scalar agrees with the assigned sum at all times. -/
theorem centered_passive (v : Family a T) (x : a.space) (j : ℕ) :
    ∃ P : Path, Passive P (v.u x) T ∧ ∀ t : Icc 0 T, P t = v.centeredSum j (x,t) := by
  let s := Finset.range (j+1)
  let d := ∑ i ∈ s, a.amplitude x i
  have hf := a.smooth_partialSum s x
  have hg : SmoothPeriodic (fun z ↦ a.partialSum s x z - d) :=
    ⟨hf.1.sub contDiff_const,fun z k ↦ by simp only [hf.2 z k]⟩
  obtain ⟨P,hP,_,ht,he⟩ := v.passive x hg
  refine ⟨P,⟨hP.smooth,hP.periodic,ht⟩,fun t ↦ ?_⟩
  rw [he t]
  funext z
  simp only [d,s,Function.comp_apply,partialSum,term,Family.centeredSum,Family.strip,
    mul_sub,mul_one,Finset.sum_sub_distrib]

theorem entry_le (A B : Point →L[ℝ] Point) (i k : Fin 2) :
    ‖entry A i k - entry B i k‖ ≤ ‖A-B‖ := by
  have h := (A-B).le_opNorm (Basis.finTwoProd ℝ k)
  have he : ‖Basis.finTwoProd ℝ k‖ = 1 := by fin_cases k <;> simp [Prod.norm_def]
  rw [he,mul_one] at h
  refine le_trans ?_ h
  rw [Prod.norm_def]
  unfold entry
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

variable (v : Family a T) (j : ℕ) (r : Radius a T) (x : a.space)

/-- The geometric premise of the induction. No condition is imposed on
the matrix being tested. -/
def plateau (R : Icc 0 T → ℝ) : Prop :=
  ∀ t : Icc 0 T, ∀ z ∈ cell, Kernel.radius z < R t → ∀ i ≤ j, v.strip i (x,t) z = 1

theorem mask_plateau {R : Icc 0 T → ℝ} (hR : ∀ t, r.val (x,t) ≤ R t)
    (hp : plateau v j x R) (t : Icc 0 T) (z : Point) (hz : z ∈ cell)
    (hs : Transport.square z < (r.val (x,t))^2) : ∀ i ≤ j, v.strip i (x,t) z = 1 :=
  hp t z hz (((Real.sqrt_lt' (r.pos (x,t))).mpr hs).trans_le (hR t))

theorem centered_zero {R : Icc 0 T → ℝ} (hp : plateau v j x R) (t : Icc 0 T)
    (z : Point) (hz : z ∈ cell) (hs : Kernel.radius z < R t) : v.centeredSum j (x,t) z = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [hp t z hz hs i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),sub_self,mul_zero]

variable (hα : 0 < a.α) (h1 : a.α < 1) (hd : StripData.Conclusions a)

/-- Equality to the second expression of `ou:Mo` holds even before
plateau preservation, since the mask itself vanishes near zero. -/
theorem matrix_integral (hα : 0 < a.α) (h1 : a.α < 1) (t : Icc 0 T) :
    matrix v j r (x,t) = ∫ z in cell,
      (v.centeredSum j (x,t) z * mask (r.val (x,t)) z) •
        fderiv ℝ (HeatVelocity.kernel a.α) z := by
  apply (TorusGradient.velocity_hasFDerivAt hα h1 (truncated_smooth v j r (x,t)) _).fderiv
  have hr := r.pos (x,t)
  filter_upwards [Metric.ball_mem_nhds (0:Point) (lt_min pi_pos
    (show 0 < r.val (x,t)/4 by positivity))] with z hz
  have hb := mem_ball_zero_iff.mp hz
  have hc : z ∈ cell := by
    rw [TorusKernel.cell_eq,mem_closedBall_zero_iff]
    exact hb.le.trans (min_le_left _ _)
  have hs : Transport.square z ≤ (r.val (x,t)/2)^2 := by
    have h := lt_of_lt_of_le hb (min_le_right _ _)
    nlinarith [(Transport.square_bounds z).2,norm_nonneg z]
  rw [truncatedSum,Pi.mul_apply,mask_zero hr (r.upper _) hc hs,mul_zero]

theorem raw_eq {R : Icc 0 T → ℝ} (hR : ∀ t, r.val (x,t) ≤ R t)
    (hp : plateau v j x R) (i k : Fin 2) (t : Icc 0 T) :
    raw v j r hα h1 hd x i k t =
      entry (fderiv ℝ (Synthesis.velocity a.α (v.centeredSum j (x,t))) 0) i k := by
  change entry (matrix v j r (x,t)) i k = _
  rw [StripMatrix.matrix,truncated_eq v j r (x,t) (mask_plateau v j r x hR hp t)]


/-- The coefficient obtained here is uniform in all data, indices, masks,
time horizons and radii. The factor `B` bounds the actual integral appearing
in `ou:Mdot`. -/
theorem raw_rate {a : Parameters} (hα : 0 < a.α) (h1 : a.α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} (v : Family a T) (j : ℕ) (r : Radius a T)
      (x : a.space) (hd : StripData.Conclusions a) (R : Icc 0 T → ℝ), Continuous R →
      (∀ t, r.val (x,t) ≤ R t) → plateau v j x R →
      ∀ (B : ℝ), (∀ t : Icc 0 T, moment a.α (R t) (v.centeredSum j (x,t)) (v.u x t) ≤ B) →
      ∀ (K : ℝ≥0), C * B ≤ K → ∀ i k, LipschitzWith K (raw v j r hα h1 hd x i k) := by
  obtain ⟨C,hC,hb⟩ := matrix_rate hα h1
  refine ⟨C,hC,?_⟩
  intro T v j r x hd R hc hR hp B hm K hK i k
  obtain ⟨P,hP,he⟩ := centered_passive v x j
  have hzero (t : Icc 0 T) : ∀ z ∈ cell, Kernel.radius z < R t → P t z = 0 := by
    rw [he t]
    exact centered_zero v j x hp t
  have hbound (t : Icc 0 T) : moment a.α (R t) (P t) (v.u x t) ≤ B := by
    rw [he t]
    exact hm t
  have hl := (hb (v.solves x) hP hc (fun t ↦ (r.pos (x,t)).trans_le (hR t)) hzero).2 B hbound
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [dist_eq_norm,raw_eq v j r x hα h1 hd hR hp,raw_eq v j r x hα h1 hd hR hp,
    ← he t,← he s]
  refine (entry_le _ _ i k).trans ((hl s s.property t t.property).trans ?_)
  change C * B * ‖t.val-s.val‖ ≤ (K:ℝ) * dist t.val s.val
  rw [dist_eq_norm]
  exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)

/-- Assemble the three tests from the weighted physical moment, the
predicted entry and rate estimates, and the common plateau. -/
theorem tests {a : Parameters} (hα : 0 < a.α) (h1 : a.α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} (p : Outer.Prediction a T) (v : Family a T) (j : ℕ)
      (x : a.space) (hd : StripData.Conclusions a) (R : Icc 0 T → ℝ), Continuous R →
      (∀ t, p.radius.val (x,t) ≤ R t) → plateau v j x R →
      ∀ (B : ℝ), (∀ t : Icc 0 T, moment a.α (R t) (v.centeredSum j (x,t)) (v.u x t) ≤ B) →
      ∀ K Kh : ℝ≥0, C * B ≤ K → K + Kh ≤ p.lip →
      (∀ i k, LipschitzOnWith Kh (p.predicted x i k) (Ici p.start)) →
      (∀ i k t, |raw v j p.radius hα h1 hd x i k t - p.predicted x i k t| ≤ p.tolerance) →
      p.Tests v j hα h1 hd x := by
  obtain ⟨C,hC,hb⟩ := raw_rate hα h1
  refine ⟨C,hC,?_⟩
  intro T p v j x hd R hc hR hp B hm K Kh hK hsum hL he
  have hl := hb v j p.radius x hd R hc hR hp B hm K hK
  exact ⟨he,⟨K,Kh,hsum,fun i k ↦ (hl i k).lipschitzOnWith,hL⟩,
    mask_plateau v j p.radius x hR hp⟩

end Gsqg.TorusRateTest
