module

public import Gsqg.LateRadiusLimit
public import Gsqg.SlowRetime
public import Gsqg.EarlyModes

@[expose] public section

/-!
# Uniform analytic moments for the four terms of Step 3(a)

Each input to the primed limit carries its own bound on the same
extended interval. The slow input is a pure Lebesgue density. The first
pair and the frozen tail are integer atoms. Only the last correction
uses both parts of the mixed measure.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Gsqg.GraphFront

namespace Gsqg.LateRadiusParts

open LateRadiusLimit (Analytic Weighted)
open EarlySpectral (Fourier Scale Primed)
open Mixed (mixed ofDensity)
open GraphContinuity (Space)
open Weighted (Front both)
open StripWave (terminal amplitude)
open StripWaveTail (Estimate upper)

set_option maxRecDepth 6000
set_option maxHeartbeats 450000

variable {Q ρ B b : ℝ} {F : Front}

section Slow
open SlowStrip (Scales)
open SlowStrip.Scales (Symbol)
open SlowRetime (pull member)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : Scales}

theorem slow_factor (hρ : ρ ≤ p.radius p.T) (k : ℝ) (t : p.I) :
    Real.exp (ρ*|k|) ≤ p.weight k t := by
  have h₁ := p.radius_anti t.property (right_mem_Icc.mpr p.time_pos.le) t.property.2
  have h₂ := le_mul_of_one_le_left (p.radius_pos t).le (p.time_factor t.property)
  exact (Real.exp_monotone (mul_le_mul_of_nonneg_right
    ((hρ.trans h₁).trans h₂) (abs_nonneg k))).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_right
        (mul_nonneg (p.bar_pos t).le (abs_nonneg _))))

/-- The pullback path need not be surjective. At the integers both
sides of its frequency estimate are zero. -/
theorem slow {I : Set ℝ} [CompactSpace I] (clock : C(I,p.I)) {U v : p.Space E}
    (hd : ∀ᵐ k : ℝ, ∀ t : p.I, U k t = Symbol.raw v k t) (hρ : ρ ≤ p.radius p.T) :
    Analytic ρ ‖v‖ ((member U clock).toL1 (pull U clock)) := by
  have hi := (L1.integrable_coeFn v).norm
  refine LateRadiusLimit.of_point _ (Mixed.integrable_ofDensity_iff.mpr hi) ?_ ?_ ?_
  · rw [Mixed.integral_ofDensity hi,← L1.norm_eq_integral_norm]
  · rw [Mixed.ae_mixed_iff]
    constructor
    · filter_upwards [Mixed.assemble_ae (fun k => ‖v k‖) 0] with k hk
      exact (norm_nonneg _).trans_eq hk.symm
    · intro i
      rw [Mixed.ofDensity_int]
  · rw [Mixed.ae_mixed_iff]
    constructor
    · filter_upwards [hd,Mixed.assemble_ae (fun k => ‖v k‖) 0,
        Mixed.assemble_ae (SlowRetime.raw U clock) 0] with k hd' hv hu
      intro t
      unfold pull ofDensity
      rw [hv,hu]
      change Real.exp (ρ*|k|) * ‖U k (clock t)‖ ≤ _
      rw [hd']
      exact (mul_le_mul_of_nonneg_right (slow_factor hρ k _) (norm_nonneg _)).trans
        (Symbol.weight_raw v k _)
    · intro i t
      simp [pull]

end Slow


section Pair
open EarlyModes (pair)

theorem pair_zero : pair (0 : C(Scale Q,Space F 1)) = 0 := by
  funext k
  ext t : 1
  simp only [pair,ContinuousMap.coe_mk,WaveVarying.modes,zero_apply,
    map_zero,ite_self,Pi.zero_apply]

theorem pair_integral (p : C(Scale Q,Space F 1)) :
    (∫ k, ‖pair p k‖ ∂mixed) = 2 * ‖p‖ := by
  simpa only [pair_zero,Pi.zero_apply,sub_zero] using EarlyModes.distance p 0

theorem leading (p : C(Scale Q,Space F 1)) (ρ : ℝ) :
    Analytic ρ (Real.exp ρ * (2*‖p‖)) ((EarlyModes.integrable p).toL1 (pair p)) := by
  have he : (fun k => Real.exp (ρ*|k|)*‖pair p k‖) =
      (fun k => Real.exp ρ * ‖pair p k‖) := by
    funext k
    by_cases hk : k = 1
    · simp [hk]
    by_cases hk' : k = -1
    · simp [hk']
    simp [EarlyModes.off p k hk hk']
  apply LateRadiusLimit.of_representative
  · rw [he]
    exact (EarlyModes.integrable p).norm.const_mul _
  · rw [he,integral_const_mul,pair_integral]

end Pair


section Tail

variable {L f D : ℝ} {Z : ℕ → ℤ → Space F 2} {X : Type*} {a : X → ℝ}

theorem entry (h : Estimate L f D Z) (hL : 0 < L) (hf : 0 < f) (hρ : ρ ≤ f/16)
    {t : ℝ} (ht : t ≤ 0) (k : ℝ) :
    Real.exp (ρ*|k|) * ‖EarlyWave.entry L f Z t k‖ ≤
      terminal L ^ 2 * upper (f/16) (terminal L) Z k := by
  rw [EarlyWave.entry,LinearIsometryEquiv.norm_map]
  have hp := StripWave.amplitude_pos hL f t
  have hw : Real.exp (ρ*|k|) ≤ (1+|k|)^2 * Real.exp (f/16*|k|) :=
    (Real.exp_monotone (mul_le_mul_of_nonneg_right hρ (abs_nonneg _))).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le
        (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))
  have hb := h.dominates t ht k
  unfold StripWaveTail.weighted at hb
  rw [mul_left_comm,inv_mul_le_iff₀ (pow_pos hp 2)] at hb
  exact (mul_le_mul hw (StripWaveAssembly.mode_norm ..) (norm_nonneg _)
    (by positivity)).trans (hb.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (StripWave.amplitude_le hL hf ht) 2)
        (h.major_nonneg k)))

theorem tail (Q : ℝ) (h : Estimate L f D Z) (hL : 0 < L) (hf : 0 < f)
    (hρ : ρ ≤ f/16) (ha : ∀ x, a x ≤ 0) (x : X) :
    Analytic ρ (terminal L ^ 2 * (D * L^2))
      ((EarlyWave.integrable Q h hL hf ha x).toL1 (EarlyWave.wave Q h ha x)) := by
  refine LateRadiusLimit.of_point _ (h.major_integrable.const_mul (terminal L^2)) ?_
    (Eventually.of_forall fun k => mul_nonneg (sq_nonneg _) (h.major_nonneg k)) ?_
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.major_cost (sq_nonneg _)
  · exact Eventually.of_forall fun k t => entry h hL hf hρ (max_le t.property.2 (ha x)) k

end Tail


section Combined

variable {I : Set ℝ} [CompactSpace I] {E : Type*} [NormedAddCommGroup E]
    {U V : ℝ → C(I,E)} {A D : ℝ}

theorem relax {u : LateRadiusLimit.Path I E} (h : Analytic ρ B u) (hρ : b ≤ ρ) (hB : B ≤ D) :
    Analytic b D u := by
  refine LateRadiusLimit.of_major h.exponential (h.bound.trans hB)
    (Eventually.of_forall fun k => ?_)
  exact mul_le_mul_of_nonneg_right (Real.exp_monotone
    (mul_le_mul_of_nonneg_right hρ (abs_nonneg k))) (norm_nonneg _)

theorem combine {hU : Integrable U mixed} {hV : Integrable V mixed}
    (h : Analytic ρ A (hU.toL1 U)) (g : Analytic ρ B (hV.toL1 V)) :
    Analytic ρ (A+B) ((hU.add hV).toL1 (U+V)) := by
  have he : (hU.add hV).toL1 (U+V) = hU.toL1 U + hV.toL1 V := by
    apply Lp.ext
    filter_upwards [(hU.add hV).coeFn_toL1,Lp.coeFn_add (hU.toL1 U) (hV.toL1 V),
      hU.coeFn_toL1,hV.coeFn_toL1] with k hk he hu hv
    rw [hk,he,Pi.add_apply,Pi.add_apply,hu,hv]
  rw [he]
  exact h.add g

variable [NormedSpace ℝ E]

theorem norm_control {u v : LateRadiusLimit.Path I E} {L : C(I,ℝ)}
    (h : Analytic ρ B u) (hρ : 0 < ρ) (hw : Weighted L v u) :
    ‖v‖ ≤ (1 + ‖L‖ / (ρ/2)) * B := by
  rw [L1.norm_eq_integral_norm]
  refine le_trans (integral_mono_ae (L1.integrable_coeFn v).norm
    (h.integrable hρ (norm_nonneg L)) ?_) (h.mass_bound hρ (norm_nonneg L))
  filter_upwards [hw] with k hk
  rw [show v k = LateRadiusLimit.raw L k (u k) from ContinuousMap.ext hk]
  exact LateRadiusLimit.raw_bound ..

end Combined


section Assembly

open EarlySpectral (J)
open SlowRetime (pull member)
open SlowStrip (Scales)
open SlowStrip.Scales (Symbol)

variable {p : Scales} {q : LateSpace.Params}
    {L f D : ℝ} {Z : ℕ → ℤ → Space F 2} {X : Type*} {a : X → ℝ}

/-- A common extended path is obtained by adding the actual four terms
before assigning its Bochner class. The estimate is valid on the whole
time interval and includes both endpoints. -/
theorem four (clock : C(Scale q.Q,p.I)) {U v : p.Space (J F.ε)}
    (hd : ∀ᵐ k : ℝ, ∀ t : p.I, U k t = Symbol.raw v k t) (hr : ρ ≤ p.radius p.T)
    (r : C(Scale q.Q,Space F 1))
    (h : Estimate L f D Z) (hL : 0 < L) (hf : 0 < f) (hρ : ρ ≤ f/16)
    (ha : ∀ x, a x ≤ 0) (x : X)
    (z : LateSpace.Space F q) (hz : LateSynthesis.radiusOK q ρ) :
    let H := pull U clock + EarlyModes.pair r + EarlyWave.wave q.Q h ha x + LateSynthesis.U z
    let hi := (((member U clock).add (EarlyModes.integrable r)).add
      (EarlyWave.integrable q.Q h hL hf ha x)).add (LateSynthesis.integrable z)
    Analytic ρ (‖v‖ + Real.exp ρ * (2*‖r‖) + terminal L ^ 2 * (D*L^2) +
      LateSpace.bot q * ‖z‖) (hi.toL1 H) :=
  combine (combine (combine (slow clock hd hr) (leading r ρ))
    (tail q.Q h hL hf hρ ha x)) (LateRadiusLimit.correction z hz)

end Assembly


section Limit

variable {X : Type*} {e : ℝ} {U : X → Fourier Q e} {x : X} {seq : ℕ → X}
    {L : C(Scale Q,ℝ)} {M : ℕ → C(Scale Q,ℝ)}

/-- This version uses the actual first moment at the limit. In
particular the large values of the horizontal frequency near the join
multiply the graph at that same time. -/
theorem exact_limit (hi : ∀ y, Integrable (U y) mixed)
    (hρ : 0 < ρ) (h : ∀ y, Analytic ρ B ((hi y).toL1 (U y)))
    (hu : Primed U x seq) (hl : Tendsto M atTop (𝓝 L)) (h₀ : ∀ t, 0 ≤ L t)
    (hs : (∫ k, ⨆ t : Scale Q, (1 + L t*|k|) * ‖U x k t‖ ∂mixed) ≤ 1/64) :
    ∃ u v, Weighted L u ((hi x).toL1 (U x)) ∧
      (∀ n, Weighted (M n) (v n) ((hi (seq n)).toL1 (U (seq n)))) ∧
      Tendsto v atTop (𝓝 u) ∧ ‖u‖ ≤ 1/64 ∧ ∀ᶠ n in atTop, ‖v n‖ ≤ 1/32 := by
  refine LateRadiusLimit.small hρ (h x) (fun n => h (seq n))
    (LateRadiusLimit.primed hi hu) hl h₀ ?_
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hs
  filter_upwards [(hi x).coeFn_toL1] with k hk
  rw [hk]

/-- An alternative sufficient condition when a scalar upper bound on
the horizontal scale is inexpensive. -/
theorem limit (hi : ∀ y, Integrable (U y) mixed)
    (hρ : 0 < ρ) (h : ∀ y, Analytic ρ B ((hi y).toL1 (U y)))
    (hu : Primed U x seq) (hl : Tendsto M atTop (𝓝 L))
    (hs : (1 + ‖L‖ / (ρ/2)) * B ≤ 1/64) :
    ∃ u v, Weighted L u ((hi x).toL1 (U x)) ∧
      (∀ n, Weighted (M n) (v n) ((hi (seq n)).toL1 (U (seq n)))) ∧
      Tendsto v atTop (𝓝 u) ∧ ‖u‖ ≤ 1/64 ∧ ∀ᶠ n in atTop, ‖v n‖ ≤ 1/32 := by
  obtain ⟨u,v,hw,hv,ht⟩ := LateRadiusLimit.convergence hρ (h x)
    (fun n => h (seq n)) (LateRadiusLimit.primed hi hu) hl
  have hm := (norm_control (h x) hρ hw).trans hs
  exact ⟨u,v,hw,hv,ht,hm,ht.norm.eventually (ge_mem_nhds (hm.trans_lt (by norm_num)))⟩

end Limit

end Gsqg.LateRadiusParts
