module

public import Gsqg.WaveVarying
public import Gsqg.StripWaveEquation

@[expose] public section

/-!
# The varying wave and the nonlinear series on the same strip

In Lemma 5.6 the terminal direction in the varying wave must agree
with the first row of the series. We keep the same normalized seed
and use the second vertical jet for the tail. In (st:masses) the
frequency and the exponential weight are evaluated at the same time
as the coefficient. The supremum is inside the mixed integral.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
open Gsqg.GraphFront
open Gsqg.GraphContinuity (Space)
open Gsqg.Weighted (Front Pair both)
open Gsqg.StripTimes (q nextScale epsilon exponent)
open Gsqg.StripWave (amplitude terminal mu waveMode)
open Gsqg.StripWaveTail (Estimate upper weighted)
open Gsqg.StripLinearHigh (analytic)
open Gsqg.WaveVarying (Graph base lateWeight error)
open Gsqg.EvolutionPhysical (Slab)
open Gsqg.FirstScale (duration)

namespace Gsqg.StripWaveAssembly

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {F : Front} {α f L Q T s D V U Λ c₀ l C N : ℝ} {ha : 0 < α} {h1 : α < 1}
    {κ B ρ ω : ℝ → ℝ} {x v : Space F 1} {X : ℝ → Pair F} {z : ℝ → Space F 1}
    {Z : ℕ → ℤ → Space F 2}

section Mass

/-- The tail coefficient in the source space. -/
def mode (L f : ℝ) (Z : ℕ → ℤ → Space F 2) (t k : ℝ) : Space F 1 :=
  lower F (Nat.le_succ 1) (waveMode Z (amplitude L f t) k)

/-- The C¹ mass in Lemma 5.8 with a moving frequency and radius. -/
def mass (J : Set ℝ) (κ ρ ω : ℝ → ℝ) (z : ℝ → ℝ → Space F 1) : ℝ≥0∞ :=
  ∫⁻ k, ⨆ t ∈ J, ENNReal.ofReal ((1+|k|) * (1+κ t*|k|) *
    Real.exp (ρ t*|k|) * ‖z t k‖ / ω t) ∂Mixed.mixed

theorem mode_norm (L f : ℝ) (Z : ℕ → ℤ → Space F 2) (t k : ℝ) :
    ‖mode L f Z t k‖ ≤ ‖waveMode Z (amplitude L f t) k‖ := by
  rw [mode,GraphInitial.lower_norm]
  exact GraphInitial.size_le (Nat.le_succ 1) _

private theorem comparison {k lam r R a u A p K b w : ℝ}
    (hw : 0 < w) (ha : 0 < a) (hu : 0 ≤ u) (hU : u ≤ A)
    (hK : 1 ≤ K) (hl : lam ≤ K) (hr : r ≤ R)
    (hb : a ^ 2 ≤ b * w)
    (hp : (1+|k|)^2 * Real.exp (R*|k|) * ((a^2)⁻¹ * A) ≤ p) :
    (1+|k|) * (1+lam*|k|) * Real.exp (r*|k|) * u / w ≤ (K*b) * p := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hA := hu.trans hU
  have hp' : 0 ≤ p := le_trans (by positivity) hp
  have hj : 1 + lam*|k| ≤ K*(1+|k|) := by
    rw [mul_add,mul_one]
    exact add_le_add hK (mul_le_mul_of_nonneg_right hl (abs_nonneg _))
  rw [div_le_iff₀ hw]
  calc
    _ ≤ (1+|k|) * (K*(1+|k|)) * Real.exp (R*|k|) * A := by
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hj (by positivity))
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (abs_nonneg _)))
          (Real.exp_pos _).le (by positivity)) hU hu (by positivity)
    _ = K * a^2 * ((1+|k|)^2 * Real.exp (R*|k|) * ((a^2)⁻¹*A)) := by
      field_simp
    _ ≤ K * a^2 * p := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ K * (b*w) * p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hk.le) hp'
    _ = _ := by ring

/-- The majorant from 5.6(ii) pays both horizontal weights. The
coefficient itself contributes exactly r². -/
theorem tail_mass {J : Set ℝ} {K b : ℝ}
    (h : Estimate L f N Z) (hL : 0 < L)
    (hJ : ∀ t ∈ J, t ≤ 0) (hK : 1 ≤ K) (hb : 0 ≤ b)
    (hw : ∀ t ∈ J, 0 < ω t) (hk : ∀ t ∈ J, κ t ≤ K)
    (hr : ∀ t ∈ J, ρ t ≤ f/16)
    (ha : ∀ t ∈ J, amplitude L f t ^ 2 ≤ b * ω t) :
    mass J κ ρ ω (mode L f Z) ≤ ENNReal.ofReal (K*b*(N*L^2)) := by
  let p := upper (f/16) (terminal L) Z
  have hK' := zero_lt_one.trans_le hK
  have hi : Integrable (fun k => K*b*p k) Mixed.mixed := h.major_integrable.const_mul _
  have hn : 0 ≤ᵐ[Mixed.mixed] fun k => K*b*p k :=
    Eventually.of_forall fun k => mul_nonneg (by positivity) (h.major_nonneg k)
  calc
    _ ≤ ∫⁻ k, ENNReal.ofReal (K*b*p k) ∂Mixed.mixed := by
      refine lintegral_mono fun k => iSup_le fun t => iSup_le fun ht => ?_
      exact ENNReal.ofReal_le_ofReal
        (comparison (hw t ht) (StripWave.amplitude_pos hL f t) (norm_nonneg _)
          (mode_norm L f Z t k) hK (hk _ ht) (hr _ ht) (ha _ ht)
          (h.dominates t (hJ t ht) k))
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h.major_cost (by positivity))

private theorem radius_bound (w : Slab s T Q Λ f κ B) (hq : 0 < Q) (hT : 0 < T)
    (t : ℝ) (ht : t ∈ Icc s 0) : analytic Q T f t ≤ f / 16 := by
  have hs := (abs_le.mp w.duration).1
  have hs' : T ≤ Q^2 := by linarith [w.join.1]
  exact (StripLinearHigh.analytic_bounds hq hT hs' w.frequency
    ⟨hs.trans ht.1,ht.2⟩).2

theorem late_tail (h : Estimate L f N Z) (w : Slab s T Q Λ f κ B)
    (hQ : 1 ≤ Q) (hL : 0 < L) (hT : 0 < T) (hf : f ≤ U) (D : ℝ) :
    mass (Icc (-T) 0) κ (analytic Q T f) (fun t => lateWeight Q D L f T t ^ 2)
      (mode L f Z) ≤ ENNReal.ofReal ((1+U)*N * L^2) := by
  have hq := zero_lt_one.trans_le hQ
  have hu := w.frequency.trans_le hf
  have hw : 0 < base Q D L f T :=
    mul_pos (Real.rpow_pos_of_pos hq _) (StripWave.amplitude_pos hL f _)
  have hi (t) (ht : t ∈ Icc (-T) (0:ℝ)) : t ∈ Icc s 0 := ⟨w.join.1.trans ht.1,ht.2⟩
  rw [mul_assoc (1+U),← mul_one (1+U)]
  refine tail_mass h hL (fun _ ht => ht.2) (by linarith : 1 ≤ 1+U) zero_le_one ?_ ?_
    (fun t ht => radius_bound w hq hT t (hi t ht)) ?_
  · intro t ht
    rw [WaveVarying.late_eq ht.1]
    exact pow_pos (add_pos (StripWave.amplitude_pos hL f t) hw) _
  · intro t ht
    have h₁ := (w.late t (w.join_late ht)).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hQ (by norm_num))
    linarith [le_abs_self (κ t-f),w.nonnegative t (hi t ht)]
  · intro t ht
    rw [one_mul,WaveVarying.late_eq ht.1]
    exact pow_le_pow_left₀ (StripWave.amplitude_pos hL f t).le
      (le_add_of_nonneg_right hw.le) _

theorem early_tail (h : Estimate L f N Z) (w : Slab s T Q Λ f κ B)
    (hQ : 1 ≤ Q) (hL : 0 < L) (hT : 0 < T) (hD : Λ ≤ D) :
    mass (Icc s (-T)) κ (analytic Q T f) (fun _ => base Q D L f T)
      (mode L f Z) ≤ ENNReal.ofReal (amplitude L f (-T) * (N * L^2)) := by
  let r := amplitude L f (-T)
  have hr : 0 < r := StripWave.amplitude_pos hL f _
  have hq := zero_lt_one.trans_le hQ
  have hp : 0 < Q^Λ := Real.rpow_pos_of_pos hq _
  have hw : 0 < base Q D L f T := mul_pos (Real.rpow_pos_of_pos hq _) hr
  have hi (t) (ht : t ∈ Icc s (-T)) : t ∈ Icc s 0 := ⟨ht.1,ht.2.trans w.join.2⟩
  have hupper := EvolutionSelected.upper w.start_neg w.lip.choose_spec.continuousOn
    w.lipB.choose_spec.continuousOn w.derivative
  have heq : Q^Λ * (r / Q^Λ) = amplitude L f (-T) := mul_div_cancel₀ _ hp.ne'
  rw [← heq]
  refine tail_mass h hL (fun t ht => (hi t ht).2)
    (Real.one_le_rpow hQ (by linarith [w.large] : 0 ≤ Λ)) (div_pos hr hp).le
    (fun _ _ => hw) ?_ (fun t ht => radius_bound w hq hT t (hi t ht)) ?_
  · intro t ht
    exact (le_add_of_nonneg_right (w.nonnegative t (hi t ht))).trans (hupper _ (hi t ht))
  · intro t ht
    calc
      _ ≤ r^2 := pow_le_pow_left₀ (StripWave.amplitude_pos hL f t).le
        (StripWave.amplitude_mono hL w.frequency ht.2) _
      _ = (r / Q^Λ) * (Q^Λ * r) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ hD) hr.le)
        (div_pos hr hp).le

/-- The gain from the early radius is uniform in λ_f. -/
theorem early_small (hc₀ : 0 < c₀) (N : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ f : ℝ, 0 < f →
      amplitude (nextScale l) f (-duration c₀ f (nextScale l)) * (N * nextScale l ^ 2) ≤
        epsilon l := by
  have hn : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  have ht : Tendsto (fun L : ℝ => L ^ (14/15:ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [hn.eventually_ge_atTop 1,hn.eventually_ge_atTop N,
    (ht.comp hn).eventually_ge_atTop c₀⁻¹] with l hL hN hpow
  intro f hf
  let L := nextScale l
  have hpos : 0 < L := zero_lt_one.trans_le hL
  have hr : L^(1/15:ℝ) ≤ c₀ * L := by
    have h : 1 ≤ c₀ * L^(14/15:ℝ) := (inv_le_iff_one_le_mul₀' hc₀).mp hpow
    have hh := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hpos (1/15)).le
    rwa [one_mul,mul_assoc,← Real.rpow_add hpos,show (14/15+1/15:ℝ) = 1 by norm_num,
      Real.rpow_one] at hh
  have hN' : N * L^2 ≤ L^78 := by
    calc
      _ ≤ L * L^2 := mul_le_mul_of_nonneg_right hN (sq_nonneg _)
      _ = L^3 := by ring
      _ ≤ L^78 := pow_le_pow_right₀ hL (by norm_num)
  have hK : terminal L * (N * L^2) ≤ 1 := (inv_mul_le_iff₀ (pow_pos hpos 78)).mpr
    (by simpa only [mul_one] using hN')
  rw [StripWave.amplitude_at_join hpos hf,mul_right_comm]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le hK).trans
    (Real.exp_le_exp.mpr (neg_le_neg hr))

/-- Bounds on the early varying wave, with the same constant as on the
late slab. In particular the error is controlled on the shorter weight
even at the common endpoint. -/
theorem early_graph (h : Graph F ha h1 C Q L T s f κ B x v X z)
    (hQ : 1 ≤ Q) (hL : 0 < L) (hf : 0 < f) (hD : C ≤ D) (hd : 0 ≤ D)
    (hv : ‖v‖ ≤ V) (t : ℝ) (ht : t ∈ Icc s (-T)) :
    amplitude L f t ≤ base Q D L f T ∧
    ‖z t‖ ≤ (1+V) * base Q D L f T ∧
    ‖z t + amplitude L f t • v‖ ≤ (2*(1+V)) * base Q D L f T := by
  have hr := StripWave.amplitude_pos hL f (-T)
  have hv' := (norm_nonneg _).trans hv
  have hw : 0 < base Q D L f T := mul_pos
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hQ) _) hr
  have ha : amplitude L f t ≤ base Q D L f T :=
    (StripWave.amplitude_mono hL hf ht.2).trans
      (le_mul_of_one_le_left hr.le (Real.one_le_rpow hQ hd))
  have hz : ‖z t‖ ≤ base Q D L f T := (h.early t ht).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ hD) hr.le)
  refine ⟨ha,hz.trans (le_mul_of_one_le_left hw.le (le_add_of_nonneg_right hv')),?_⟩
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (StripWave.amplitude_pos hL f t).le]
  exact (add_le_add hz (mul_le_mul ha hv (norm_nonneg _) hw.le)).trans
    (by nlinarith [mul_nonneg hv' hw.le])

end Mass

section Source
open Gsqg.WaveVarying (modes lateWeight loss)

/-- Both time regions in (st:masses). The same mixed measure sees
the two atoms of the evolving coefficient and the complete nonlinear
tail. C is the exponent C₅. D is any sufficiently large C₆. -/
def SourceReady (s T Q L f Λ U C V N ε : ℝ) (κ : ℝ → ℝ)
    (z : ℝ → Space F 1) (v : Space F 1) (Z : ℕ → ℤ → Space F 2) : Prop :=
  ∀ D : ℝ, C + Λ + 2 ≤ D →
    let ω := base Q D L f T
    let W := lateWeight Q D L f T
    let ρ := analytic Q T f
    let I := Icc s (-T)
    let J := Icc (-T) 0
    mass I κ ρ (fun _ => ω) (modes z) ≤ 1 ∧
    mass J κ ρ W (modes z) ≤ ENNReal.ofReal (loss U * (1+V)) ∧
    mass I κ ρ (fun _ => ω) (mode L f Z) ≤ ENNReal.ofReal ε ∧
    mass J κ ρ (fun t => W t ^ 2) (mode L f Z) ≤ ENNReal.ofReal ((1+U)*N * L^2) ∧
    mass J κ ρ W (modes (error z L f v)) ≤ ENNReal.ofReal (loss U * Q^(-(1/5):ℝ)) ∧
    (∀ t ∈ I, amplitude L f t ≤ ω ∧ ‖z t‖ ≤ (1+V) * ω ∧
      ‖error z L f v t‖ ≤ (2*(1+V)) * ω) ∧
    (∀ t ∈ J, amplitude L f t ≤ W t ∧ ‖z t‖ ≤ (1+V) * W t ∧
      ‖error z L f v t‖ ≤ Q^(-(1/5):ℝ) * W t)

theorem source_ready {ε : ℝ} (h : Graph F ha h1 C Q L T s f κ B x v X z)
    (w : Slab s T Q Λ f κ B)
    (hC : 0 ≤ C) (hQ : 1 ≤ Q) (hL : 0 < L) (hT : 0 < T) (hf : f ≤ U) (hv : ‖v‖ ≤ V)
    (hlarge : 8 * Real.exp (U/16) ≤ Q^2) (ht : Estimate L f N Z)
    (hsmall : amplitude L f (-T) * (N * L^2) ≤ ε) :
    SourceReady s T Q L f Λ U C V N ε κ z v Z := by
  intro D hD
  have hd : Λ ≤ D := by linarith
  obtain ⟨hi,hj,herr⟩ := h.masses w hQ hL hT hf hD hv hlarge
  have h₀ := w.large
  have h₁ : C + 1/5 ≤ D := by linarith
  refine ⟨hi,hj,(early_tail ht w hQ hL hT hd).trans (ENNReal.ofReal_le_ofReal hsmall),
    late_tail ht w hQ hL hT hf D,herr,
    early_graph h hQ hL w.frequency (by linarith) (by linarith) hv,?_⟩
  intro t ht'
  refine ⟨?_,h.late_size hL hQ h₁ hv t ht',h.late_error hL hQ h₁ t ht'⟩
  rw [WaveVarying.late_eq ht'.1]
  exact le_add_of_nonneg_right (mul_nonneg
    (Real.rpow_nonneg (zero_le_one.trans hQ) _) (StripWave.amplitude_pos hL f _).le)

end Source

section Series

open Gsqg.WaveAssembly (seed)
open Gsqg.StripWaveTail (zeta coeff Result)
open Gsqg.WaveVarying (modes ell)
open Gsqg.WaveHigh (Series)

variable {he : F.ε ≤ 1/10} {hp : 0 ≤ f} {K G : ℝ}
    {g : WaveCone.Frozen F ha h1 f (mu L) K G (WaveAssembly.pair F ha h1 f)}
    {p : Series F he ha h1 f (mu L) hp (seed g 0)}

/-- The field represented by all rows of the frozen series. -/
def frozen (p : Series F he ha h1 f (mu L) hp (seed g 0)) (t x y : ℝ) :=
  ∑' n : ℕ, ((amplitude L f t^n : ℝ) : ℂ) * WaveSymmetry.row F 2 (p.Z 1) n x y

/-- Align the phase of the varying wave and that of the full frozen
series. This equality holds on the entire vertical line since the
jets are extended by zero outside the two faces. -/
theorem phase (h : Result L f N p) (hu : ∀ m, p.u m = seed g (m+1))
    (z : ℝ → Space F 1) (t : ℝ) (ht : t ≤ 0) (x y : ℝ) :
    ell z t x y + zeta p L t x y =
      frozen p t x y + ell (error z L f (seed g 1)) t x y := by
  have heq : StripWave.evalJet F 2 y (p.u 1) = GraphEnergy.toFun F 1 (seed g 1) y := by
    rw [hu 1,StripWave.evalJet_apply]
    unfold GraphEnergy.toFun
    rw [WaveOrientation.seed_coord,WaveOrientation.seed_coord g 1]
  rw [frozen,h.expansion t ht,WaveVarying.error_eq,WavePhase.expansion]
  unfold StripWave.pair
  simp only [heq,Complex.real_smul,map_mul,Complex.conj_ofReal]
  ring

/-- Comparison already at the coefficient level for the two first modes. -/
theorem first_mode (v : Space F 1) (z : ℝ → Space F 1) (L f t : ℝ) (k : ℤ) :
    modes z t k - amplitude L f t •
      WaveCoefficients.seed v (GraphNegative.jet (both F) 1 v) k =
    modes (error z L f v) t k := by
  by_cases hk : k = 1
  · subst k
    simp only [modes,WaveCoefficients.seed,Int.cast_one,ite_true,smul_neg,sub_neg_eq_add,error]
  by_cases hk' : k = -1
  · subst k
    have hn : (-1:ℝ) ≠ 1 := by norm_num
    simp only [modes,WaveCoefficients.seed,Int.cast_one,Int.cast_neg,ite_eq_right hk,
      ite_eq_right hn,ite_true,smul_neg,sub_neg_eq_add,error,map_add,map_smul]
  have hs : (k:ℝ) ≠ 1 := by exact_mod_cast hk
  have ht : (k:ℝ) ≠ -1 := by exact_mod_cast hk'
  simp only [modes,WaveCoefficients.seed,ite_eq_right hs,ite_eq_right ht,ite_eq_right hk,
    ite_eq_right hk',smul_zero,sub_zero]

end Series

/-- Polynomial exponents can be taken nonnegative without changing
any of the solutions or witnesses. -/
lemma increase (h : Graph F ha h1 C Q L T s f κ B x v X z)
    (hQ : 1 ≤ Q) (hL : 0 < L) (hd : C ≤ D) :
    Graph F ha h1 D Q L T s f κ B x v X z := by
  have hb : Q^C * amplitude L f (-T) ≤ Q^D * amplitude L f (-T) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ hd)
      (StripWave.amplitude_pos hL f _).le
  exact ⟨h.solution,h.continuous,h.derivative,h.energy,
    fun t ht => (h.early t ht).trans hb,
    fun t ht => (h.late t ht).trans (add_le_add le_rfl hb),h.equation,h.symmetry⟩

section Actual

open Gsqg.WaveAssembly (Wave seed normal earlyCost)
open Gsqg.StripWaveTail (zeta coeff Result)
open Gsqg.StripWaveEquation (input nonlinear potential synth)
open Gsqg.WaveVarying (modes ell)
open Gsqg.WaveHigh (Series)
open Gsqg.EvolutionSelected (degree)
open Gsqg.TimeChange
open Gsqg.MovingFrame (Frame Mat)
open Gsqg.CriticalBand (Thin)
open Gsqg.CriticalWindow (critical)

variable {he : F.ε ≤ 1/10} {hp : 0 ≤ f} {K G : ℝ} {cH CH τ : ℝ}
    {g : WaveCone.Frozen F ha h1 f (mu L) K G (WaveAssembly.pair F ha h1 f)}
    {p : Series F he ha h1 f (mu L) hp (seed g 0)}

theorem coefficient (hu : ∀ m, p.u m = seed g (m+1))
    (z : ℝ → Space F 1) (t k : ℝ) :
    modes z t k + mode L f (coeff p) t k - Mixed.assemble 0 (input p t) k =
      modes (error z L f (seed g 1)) t k := by
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hk
    simp only [Mixed.integers_apply,mode,waveMode,Mixed.assemble_int,input,
      StripWaveEquation.trace,(p.formal 0).first,hu 0]
    rw [add_sub_add_right_eq_sub]
    exact first_mode _ _ _ _ _ _
  have h₁ : k ≠ 1 := fun e => hk ⟨1, by simp [e]⟩
  have h₂ : k ≠ -1 := fun e => hk ⟨-1, by simp [e]⟩
  simp only [modes,ite_eq_right h₁,ite_eq_right h₂,mode,waveMode,Mixed.assemble,
    dite_eq_right hk,Pi.zero_apply,map_zero,add_zero,sub_zero]

/-- The frozen series, including the actual nonlinear potential in the
tail equation. All claims use one and the same normalized profile. -/
structure Frozen (p : Series F he ha h1 f (mu L) hp (seed g 0)) (N : ℝ) : Prop where
  normal_pos : 0 < normal g
  normalized : ‖seed g 0‖ = 1
  lifts : ∀ m, p.u m = seed g (m+1)
  symmetry : WavePhase.Symmetric F (seed g 0)
  tail : Result L f N p
  equation : ∀ t ≤ (0:ℝ), ∀ x : ℝ, ∀ y ∈ both F,
    Summable (fun k => ‖potential p t y k‖) ∧ DifferentiableAt ℝ (synth (potential p t y)) x ∧
    HasDerivWithinAt (fun u => zeta p L u x y)
      ((f:ℂ) * deriv (synth (potential p t y)) x) (Iic 0) t
  mixed : ∀ t ≤ (0:ℝ), ∀ k : ℝ,
    HasDerivWithinAt (fun u => mode L f (coeff p) u k)
      (WaveResolvent.linear F ha h1 1 (f*k) (mode L f (coeff p) t k) +
        (Complex.I * ((f*k:ℝ):ℂ)) • Mixed.assemble 0 (nonlinear p t) k) (Iic 0) t
  compare : ∀ z : ℝ → Space F 1, ∀ t ≤ (0:ℝ), ∀ x y,
    ell z t x y + zeta p L t x y = frozen p t x y + ell (error z L f (seed g 1)) t x y
  compare_modes : ∀ z : ℝ → Space F 1, ∀ t k,
    modes z t k + mode L f (coeff p) t k - Mixed.assemble 0 (input p t) k =
      modes (error z L f (seed g 1)) t k

/-- The wave of Lemma 5.6 at one scale. The frame, the joining time,
the actual frequency λ and B are those of Lemma 5.2. -/
def AtScale (ha : 0 < α) (h1 : α < 1) (F : Front) (he : F.ε ≤ 1/10)
    (l c₀ f cH CH τ U C V N : ℝ) : Prop :=
  let L := nextScale l
  let Q := q l
  let Λ := 2 * exponent α + 3
  let S := duration c₀ f L
  ∃ hp : 0 < f, ∃ K G,
  ∃ g : WaveCone.Frozen F ha h1 f (mu L) K G (WaveAssembly.pair F ha h1 f),
  ∃ p : Series F he ha h1 f (mu L) hp.le (seed g 0),
    Frozen p N ∧
    ∀ (T P : ℝ) {M : ℝ → Mat} (A : Frame T M) (b : ℝ → ℝ),
      Data T P cH CH τ l L Q A b →
      ∃ a ∈ Ioo (T-τ*l^40/P) T, freq f T A.g a = Q ^ exponent α ∧
        let v := speed α (Q*P) T A.g
        let s := clock T v a
        let κ := freq f T A.g ∘ physical a T v
        let B := (fun t => b t / v t) ∘ physical a T v
        Late a T α CH l Q S f A.g b (transverse A) v ∧
        ∃ h : EvolutionGrowth.Regime α Q s 0 (degree α Λ) κ B,
        ∃ Y X, Wave g (GraphEndpoint.coefficients h) S Q (earlyCost α Λ) (terminal L) Y X ∧
          ‖seed g 1‖ ≤ V ∧
          ∃ x z, Graph F ha h1 C Q L S s f κ B x (seed g 1) X z ∧
            SourceReady s S Q L f Λ U C V N (epsilon l) κ z (seed g 1) (coeff p)

/-- Agreement of the selected frozen tower and all the physical paths
at one fixed scale. -/
theorem assemble {H R : ℝ} {M : ℕ → ℝ} (hc₀ : 0 < c₀)
    (hw : WaveVarying.OnStrip ha h1 F l c₀ f cH CH τ C V)
    (hs : StripWaveTail.Selected F he ha h1 (nextScale l) f N R M)
    (hf : f ≤ H) (hH : H ≤ U) (hd : WaveTame.threshold F ha h1 H M ≤ D)
    (hr : 2 * Real.exp (f/16) * terminal (nextScale l) ≤ WaveRadius.radius D * mu (nextScale l))
    (hlarge : 8 * Real.exp (U/16) ≤ q l ^ 2)
    (hsmall : amplitude (nextScale l) f (-duration c₀ f (nextScale l)) *
      (N * nextScale l ^ 2) ≤ epsilon l) :
    AtScale ha h1 F he l c₀ f cH CH τ U (max C 0) V N := by
  obtain ⟨K,G,g,hpos,hnorm,hpaths⟩ := hw
  obtain ⟨hL,hp,_,_,_,_,hb,hh⟩ := hs
  obtain ⟨p,hu,hsym,ht⟩ := hh K G _ g
  have hfrozen : Frozen p N :=
    ⟨hpos,hnorm,hu,hsym,ht,
      fun t ht' x _ hy =>
        StripWaveEquation.physical p hb hsym ht.major hp hf hL hd hr t ht' x hy,
      fun t ht' k => StripWaveEquation.mixed p hb hsym ht.major hp hf hL hd hr t ht' k,
      phase ht hu,coefficient hu⟩
  refine ⟨hp,K,G,g,p,hfrozen,?_⟩
  intro T P M A b hA
  obtain ⟨a,ha',heq,hl,h,Y,X,hx,hv,x,z,hz⟩ := hpaths T P A b hA
  have hL' := zero_lt_one.trans_le hL
  have hS : 0 < duration c₀ f (nextScale l) := by
    unfold duration FirstScale.growth
    positivity
  have w := (WaveVarying.slab (StripTimes.q_pos l).le hS.le hl.coefficients).1
  have hz' := increase hz (StripTimes.q_ge_one l) hL' (le_max_left C 0)
  exact ⟨a,ha',heq,hl,h,Y,X,hx,hv,x,z,hz',source_ready hz' w
    (le_max_right C 0) (StripTimes.q_ge_one l) hL'
    hS (hf.trans hH) hv hlarge ht.major hsmall⟩

variable {k r b a A ψ t : ℝ}

/-- Lemma 5.6(i)–(iii), together with the wave contributions to
(st:masses). The thickness and the two constants V,N are independent
of the exterior data. The polynomial growth exponent C is chosen
before the strip scale. -/
theorem st_wave (S : UniformSelection.Selection ha h1 k r b a A ψ t U) :
    ∃ η > 0, ∃ hη : η ≤ ψ, ∀ F : Front, ∀ hF : F.ε ≤ η, ∀ hf : Thin α F,
    ∃ he : F.ε ≤ 1/10, ∃ V N : ℝ, 0 < V ∧ 0 ≤ N ∧
      ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ cH > (0:ℝ), ∀ CH ≥ (1:ℝ), ∀ τ > (0:ℝ), ∃ C ≥ (0:ℝ),
        ∀ᶠ l : ℝ in atTop,
          let f := (S.data F (hF.trans hη) hf).frequency (mu (nextScale l))
          AtScale ha h1 F he l c₀ f cH CH τ U C V N := by
  obtain ⟨η,hη,hη',hw⟩ := WaveVarying.strip S
  obtain ⟨δ,hδ,hδ',ht⟩ := StripWaveTail.strip S
  refine ⟨min η δ,lt_min hη hδ,(min_le_left _ _).trans hη',?_⟩
  intro F hF hf
  obtain ⟨hF₁,hF₂⟩ := le_min_iff.mp hF
  obtain ⟨V,hV,hv⟩ := hw F hF₁ hf
  obtain ⟨he,N,R,D,M,hN,hd,hp⟩ := ht F hF₂ hf
  refine ⟨he,V,N,hV,hN,?_⟩
  intro c₀ hc₀ cH hcH CH hCH τ hτ
  obtain ⟨C,hc⟩ := hv c₀ hc₀ cH hcH CH hCH τ hτ
  have hq : Tendsto (fun l => q l ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp StripTimes.tendsto_q
  refine ⟨max C 0,le_max_right _ _,?_⟩
  filter_upwards [hc,hp,hq.eventually_ge_atTop (8 * Real.exp (U/16)),
    early_small hc₀.1 N] with l hw ht hlarge hsmall
  obtain ⟨hfreq,hr,hs⟩ := ht
  have hf' := (S.span F hf).2
  have hpos := hs.2.choose
  exact assemble hc₀.1 hw hs hfreq.2.le hf' hd hr hlarge (hsmall _ hpos)

end Actual

section Example
open Gsqg.MovingFrame
open Gsqg.TimeChange (Data)

/-- A constant trace-free strain and shear for which the physical
path in Lemma 5.2 is nonempty at every large scale. -/
def sample (l : ℝ) : Mat :=
  ((1/l^39) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-(1/l^39)) • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma sample_apply (l : ℝ) (x : Gsqg.Point) :
    sample l x = (1/l^39*x.1 + x.2,-(1/l^39)*x.2) := rfl

def sampleFrame (l : ℝ) : Frame (l^40) (fun _ => sample l) where
  g t := Real.exp (1/l^39*t)
  e _ := (1,0)
  g_zero := by simp
  e_zero := rfl
  positive _ _ := Real.exp_pos _
  unit _ _ := by simp [dot]
  trace _ _ := by simp [traceless,sample_apply]
  dg t _ := by
    have h := (((hasDerivAt_id' t).const_mul (1/l^39)).exp).hasDerivWithinAt (s := Icc 0 (l^40))
    simpa [chi,dot,sample_apply,mul_comm] using h
  de t _ := by
    simpa [omega,dot,J_apply,sample_apply] using
      (hasDerivWithinAt_const t (Icc 0 (l^40)) ((1,0) : Gsqg.Point))

theorem sample_data (hl : 1 ≤ l) :
    Data (l^40) 1 1 2 1 l (nextScale l) (q l) (sampleFrame l) (fun _ => 1) := by
  have hl' := zero_lt_one.trans_le hl
  have hs : l ≤ nextScale l := Real.self_le_rpow_of_one_le hl (by norm_num)
  refine ⟨le_rfl,?_,pow_le_pow_left₀ hl'.le hs _,?_,?_,?_,?_⟩
  · rw [mul_one]
    exact le_self_pow₀ (StripTimes.q_ge_one l) (by norm_num)
  · simp
  · change Real.exp (1/l^39*l^40) ≤ Real.exp (2*l)
    apply Real.exp_le_exp.mpr
    have hx : 1/l^39 * l^40 = l := by field_simp
    linarith
  · intro u _ t ht
    change Real.exp (1/l^39*u) ≤ l * Real.exp (1/l^39*t)
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.1 (by positivity))).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le hl)
  refine ⟨?_,?_,?_,⟨0,LipschitzOnWith.of_dist_le_mul (fun _ _ _ _ => by simp)⟩,?_⟩
  · intro t _
    have h : TimeChange.longitudinal (sampleFrame l) t = 1/l^39 := by
      simp [TimeChange.longitudinal,sampleFrame,chi,dot,sample_apply]
    rw [h,one_mul,mul_one]
    exact ⟨le_rfl,div_le_div_of_nonneg_right (by norm_num) (by positivity)⟩
  · intro t _
    norm_num [TimeChange.transverse,sampleFrame,shear,dot,omega,J_apply,sample_apply]
  · intro t _
    have h : TimeChange.transverse (sampleFrame l) t = 1 := by
      simp [TimeChange.transverse,sampleFrame,shear,dot,omega,J_apply,sample_apply]
    rw [h,sub_self,abs_zero]
    positivity
  · exact Eventually.of_forall fun t _ =>
      ⟨0,by rw [abs_zero]; positivity,hasDerivWithinAt_const t _ 1⟩

/-- For every α and arbitrarily thin fronts the common wave theorem
applies to a nonempty family of actual frames at each large scale. -/
theorem realized (ha : 0 < α) (h1 : α < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k r b a A ψ t U, ∃ S : UniformSelection.Selection ha h1 k r b a A ψ t U,
    ∃ F : Front, F.ε ≤ δ ∧ ∃ hf : CriticalBand.Thin α F, ∃ hF : F.ε ≤ ψ,
    ∃ he : F.ε ≤ 1/10, ∃ V N : ℝ, 0 < V ∧ 0 ≤ N ∧
      ∀ c₀ ∈ Ioc (0:ℝ) 1, ∃ C ≥ (0:ℝ), ∀ᶠ l : ℝ in atTop,
        let f := (S.data F hF hf).frequency (mu (nextScale l))
        AtScale ha h1 F he l c₀ f 1 2 1 U C V N ∧
          Data (l^40) 1 1 2 1 l (nextScale l) (q l) (sampleFrame l) (fun _ => 1) := by
  obtain ⟨k,r,b,a,A,ψ,t,U,S⟩ := UniformSelection.selection ha h1
  obtain ⟨η,hη,_,h⟩ := st_wave S
  obtain ⟨F,hF,hψ,hf⟩ := S.compatible_front (lt_min hδ hη)
  obtain ⟨he,V,N,hV,hN,hw⟩ := h F (hF.trans (min_le_right _ _)) hf
  refine ⟨k,r,b,a,A,ψ,t,U,S,F,hF.trans (min_le_left _ _),hf,hψ,he,V,N,hV,hN,?_⟩
  intro c₀ hc₀
  obtain ⟨C,hC,hc⟩ := hw c₀ hc₀ 1 zero_lt_one 2 one_le_two 1 zero_lt_one
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,eventually_ge_atTop (1:ℝ)] with l he hl
  exact ⟨he,sample_data hl⟩

end Example

end Gsqg.StripWaveAssembly
