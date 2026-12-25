module

public import Gsqg.GraphTimeScale
public import Gsqg.GraphScaleLinear

@[expose] public section

/-!
# Time-uniform linear comparison in Lemma 3.20(c)

Keep the pointwise estimate on the actual vertical jet at every frequency,
before the time supremum and before integrating. This avoids taking a union
of exceptional sets indexed by the times. The same choice of jets represents
the unnormalized and normalized estimates.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Gsqg.GraphTimeScaleLinear
open VerticalJet GraphIncrement KernelInfinity KernelLinearCutoff
open GraphTimeScale (timeMass high Bounds bounds measurable_high)
open GraphScaleLinear (uncut output)
open TruncatedDrift (Window)
open Wiener (analytic joint)

variable {T : Type*} [TopologicalSpace T] [SecondCountableTopology T]
  {μ : Measure ℝ} {ε α L f C : ℝ} {m : ℕ} {p ρ : ℝ → ℝ}
  {η r : T → ℝ} {u : T → ℝ → Jet (domain ε) m}
  {F : T → ℝ → ℝ → ℂ}

/-- The all-frequency bound retains the coefficient at the *same* time.
In particular it may be used for further time-dependent normalizations. -/
structure Estimate (μ : Measure ℝ) (r η : T → ℝ) (f C : ℝ)
    (u : T → ℝ → Jet (domain ε) m) (F : T → ℝ → ℝ → ℂ) : Prop where
  exists_jet : ∃ H : T → ℝ → Jet (domain ε) m,
    (∀ t, StronglyMeasurable (H t)) ∧
    (∀ t k (y : domain ε), coord (domain ε) m 0 (H t k) y = F t k y) ∧
    (∀ t k, ‖H t k‖ₑ * analytic (r t) k ≤
      ENNReal.ofReal (η t) * (ENNReal.ofReal C * (‖u t k‖ₑ * joint 1 (r t) f k))) ∧
    (∀ k t, ‖H t k‖ₑ * analytic (r t) k ≤
      ENNReal.ofReal (η t) * (ENNReal.ofReal C * high 1 r f u k)) ∧
    Bounds μ r η H (ENNReal.ofReal C * timeMass μ 1 r f u)

/-- Parameter version of `GraphScaleLinear.aggregate`. The small factor
`η t` is kept outside the common frequency majorant. -/
theorem aggregate (hp : KernelProfile.Signed ε p)
    (hf : 0 ≤ f) (hC : 0 ≤ C) (hη : ∀ t, 0 ≤ η t)
    (hu : ∀ t, StronglyMeasurable (u t)) (hc : ∀ k, Continuous (fun t => u t k))
    (hM : ∀ t y, Measurable (fun k => F t k y))
    (h : ∀ t k, Controlled ε m (F t k) (C * η t * (‖u t k‖ * (1+f*|k|)))) :
    Estimate μ r η f C u F := by
  unfold Controlled at h
  choose H he hb using h
  have hpw (t : T) (k : ℝ) : ‖H t k‖ₑ * analytic (r t) k ≤
      ENNReal.ofReal (η t) * (ENNReal.ofReal C * (‖u t k‖ₑ * joint 1 (r t) f k)) := by
    have h' := ENNReal.ofReal_le_ofReal (hb t k)
    rw [ENNReal.ofReal_mul (mul_nonneg hC (hη t)), ENNReal.ofReal_mul hC,
      ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_add zero_le_one (by positivity),
      ofReal_norm, ofReal_norm, ENNReal.ofReal_one] at h'
    simp only [joint,Wiener.horizontal,pow_one]
    refine (mul_le_mul' h' (le_refl (analytic (r t) k))).trans_eq ?_
    ac_rfl
  have hcommon (k : ℝ) (t : T) : ‖H t k‖ₑ * analytic (r t) k ≤
      ENNReal.ofReal (η t) * (ENNReal.ofReal C * high 1 r f u k) :=
    (hpw t k).trans (mul_le_mul_right (mul_le_mul_right
      (le_iSup (fun s => ‖u s k‖ₑ * joint 1 (r s) f k) t) _) _)
  refine ⟨H,?_,he,hpw,hcommon,?_⟩
  · intro t
    obtain ⟨hl,hd⟩ := domain_geometry hp.small.1 hp.small.2
    apply ModeVarying.measurable_lift hl hd
    apply Measurable.stronglyMeasurable
    apply ContinuousMap.measurable_iff_eval.mpr
    intro y
    simp only [component_eq _ _ (Nat.zero_le m)]
    change Measurable (fun k => coord (domain ε) m 0 (H t k) y)
    simp_rw [he]
    exact hM _ _
  · have hm := measurable_high hu hc 1 r f
    refine bounds hη (measurable_const.fun_mul hm) ?_ (Eventually.of_forall hcommon)
    rw [lintegral_const_mul _ hm, timeMass]

/-- Both cutoffs, with one constant. The time parameter may run over a
noncompact second countable space. Neither continuity of the radius nor
continuity of the scale is needed for the pointwise estimate. -/
theorem nl_lam_c_linear_time (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (hs : ContDiff ℝ ∞ ρ) (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1)
    (hL : 0 < L) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure ℝ) (r : T → ℝ) {f : ℝ} (l : T → ℝ),
      L ≤ f → (∀ t, |l t-f| ≤ f/2) → ∀ u : T → ℝ → Jet (domain ε) m,
      (∀ t, StronglyMeasurable (u t)) → (∀ k, Continuous (fun t => u t k)) →
      (∀ t k, |k| < 1 → u t k = 0) →
      Estimate μ r (fun t => |l t-f|) f C u
        (fun t k => uncut α f (l t) k p (u t k)) ∧
      ∀ d : ℝ, 8 ≤ d → 4*L⁻¹^2 ≤ d →
        Estimate μ r (fun t => |l t-f| + d^(-1-α)) f C u
          (fun t k => output ρ α d f (l t) k p (u t k)) := by
  obtain ⟨A,hA,ha⟩ := GraphScaleLinear.uncut_bound hp h₀ h₁ hL m
  obtain ⟨B,hB,hb⟩ := GraphScaleLinear.finite_bound hp hρ hs hen h₀ h₁ hL m
  refine ⟨A+B,by positivity,?_⟩
  intro μ r f l hf hl u hu hc hz
  have hf' := hL.trans_le hf
  constructor
  · apply aggregate hp hf'.le (by positivity) (fun t => abs_nonneg _) hu hc
    · intro t y
      have hmul (a : ℝ) : Measurable (fun k : ℝ => (↑(a*k) * Complex.I : ℂ)) := by fun_prop
      exact ((hmul f).fun_mul (GraphScaleLinear.full_measurable hp (hu t) α f y)).fun_sub
        ((hmul (l t)).fun_mul (GraphScaleLinear.full_measurable hp (hu t) α (l t) y))
    · intro t k
      rcases lt_or_ge |k| 1 with hk|hk
      · rw [hz t k hk]
        exact GraphScaleLinear.zero_control _ (fun y => GraphScaleLinear.uncut_zero _ _ _ _ _ y)
          (by positivity)
      exact (ha hf (hl t) hk (u t k)).mono (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (abs_nonneg _)) (by positivity))
  · intro d hd hd'
    have hd₀ : 0 < d := by linarith
    have hd₁ : 4 ≤ d*L^2 := by
      rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hd'
      exact hd'
    apply aggregate hp hf'.le (by positivity) (fun t => by positivity) hu hc
    · exact fun t => GraphScaleLinear.output_measurable hp hρ hen h₀ h₁ hd (hu t) f (l t)
    · intro t k
      rcases lt_or_ge |k| 1 with hk|hk
      · rw [hz t k hk]
        exact GraphScaleLinear.zero_control _ (fun y => GraphScaleLinear.output_zero _ _ _ _ _ _ _ y)
          (by positivity)
      exact (hb hf (hl t) hd hd₁ hk (u t k)).mono (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (by positivity)) (by positivity))


/-- Low modes that vanish at almost every frequency for each time can be
removed on a single common null set. This uses continuity of the original
coefficients, before the supremum over the time parameter is formed. -/
theorem support (hu : ∀ t, StronglyMeasurable (u t))
    (hc : ∀ k, Continuous (fun t => u t k))
    (hz : ∀ t, ∀ᵐ k ∂μ, |k| < 1 → u t k = 0) :
    ∃ v : T → ℝ → Jet (domain ε) m, (∀ t, StronglyMeasurable (v t)) ∧
      (∀ k, Continuous (fun t => v t k)) ∧ (∀ t k, |k| < 1 → v t k = 0) ∧
      (∀ᵐ k ∂μ, ∀ t, v t k = u t k) ∧
      (∀ i r f, timeMass μ i r f v = timeMass μ i r f u) := by
  let S := {k : ℝ | 1 ≤ |k|}
  let v (t : T) := S.indicator (u t)
  have ha : ∀ᵐ k ∂μ, ∀ t, v t k = u t k := by
    rcases isEmpty_or_nonempty T with he|he
    · exact ae_of_all _ fun _ t => isEmptyElim t
    filter_upwards [ae_all_iff.mpr fun i => hz (TopologicalSpace.denseSeq T i)] with k hk t
    by_cases h : k ∈ S
    · exact indicator_of_mem h _
    have h₀ := (TopologicalSpace.denseRange_denseSeq T).equalizer (hc k)
      (continuous_const (y := (0 : Jet (domain ε) m)))
      (funext fun i => hk i (lt_of_not_ge h))
    exact (indicator_of_notMem h _).trans (congrFun h₀ t).symm
  refine ⟨v,fun t => (hu t).indicator (measurableSet_le measurable_const
    (show Measurable (fun k : ℝ => |k|) by fun_prop)),?_,
    fun t k hk => indicator_of_notMem (show k ∉ S from not_le.mpr hk) _,ha,?_⟩
  · intro k
    by_cases h : k ∈ S
    · simpa only [v,indicator_of_mem h] using hc k
    · simp only [v,indicator_of_notMem h,continuous_const]
  · intro i r f
    apply lintegral_congr_ae
    filter_upwards [ha] with k hk
    simp only [high,hk]

end Gsqg.GraphTimeScaleLinear
