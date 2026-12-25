module

public import Gsqg.WaveOrientation
public import Gsqg.WaveHigh
public import Gsqg.WaveSymmetry
public import Gsqg.StripWave
public import Gsqg.UniformSelection
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

/-!
# The common Fourier majorant for the strip wave

For Lemma 5.6(ii) we take the actual second vertical jet of the formal
solution of Proposition 3.18. The second-order tail has degree index n+2.
We place its integer modes in the mixed measure and construct a single
integrable upper bound for all negative times, including both endpoints
of every strip interval. The majorant has zero atom at zero.
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology Gsqg.GraphFront ComplexConjugate

namespace Gsqg.StripWaveTail

set_option maxRecDepth 4096
set_option maxHeartbeats 550000

open StripWave
open Weighted (Front both)
open WaveResolvent (Space Bounds)
open WaveHigh (Series)
open WaveRadius (Bound radius)
open WaveBootstrap (shift)
open CriticalBand (Thin)
open CriticalWindow (critical)

section Envelope
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Z : ℕ → ℤ → E} {lo hi C L f : ℝ}

/-- The coefficient at k is divided by r(s)² before taking any supremum. -/
def upper (ρ R : ℝ) (Z : ℕ → ℤ → E) : ℝ → ℝ :=
  Mixed.assemble 0 (fun k => ∑' n, major ρ R Z (k,n))

def weighted (L f : ℝ) (Z : ℕ → ℤ → E) (s k : ℝ) :=
  (1+|k|)^2 * exp (f/16*|k|) *
    ((amplitude L f s ^ 2)⁻¹ * ‖waveMode Z (amplitude L f s) k‖)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem upper_nonneg (ρ R : ℝ) (hR : 0 ≤ R) (Z : ℕ → ℤ → E) (k : ℝ) :
    0 ≤ upper ρ R Z k := by
  unfold upper Mixed.assemble
  split
  · exact tsum_nonneg fun _ => by unfold major weight; positivity
  · exact le_rfl

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem upper_zero (ρ R : ℝ) (hz : ∀ n, Z n 0 = 0) : upper ρ R Z 0 = 0 := by
  unfold upper
  rw [← Int.cast_zero (R := ℝ),Mixed.assemble_int]
  simp only [major,hz,norm_zero,mul_zero,tsum_zero,Int.cast_zero]

omit [CompleteSpace E] in
theorem pointwise (hL : 0 < L) (hf : 0 < f)
    (hm : Summable (major (f/16) (terminal L) Z)) (s : ℝ) (hs : s ≤ 0) (k : ℝ) :
    weighted L f Z s k ≤ upper (f/16) (terminal L) Z k := by
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨n,rfl⟩ := hk
    have hb := (single_mode (show 0 < terminal L by unfold terminal; positivity)
      (show 0 ≤ f/16 by positivity) (amplitude_pos hL f s) (amplitude_le hL hf hs) hm n).2
    simpa only [weighted,upper,waveMode,Mixed.integers_apply,Mixed.assemble_int,weight,one_mul]
      using hb
  · simp only [weighted,waveMode,upper,Mixed.assemble,dite_eq_right hk,Pi.zero_apply,
      norm_zero,mul_zero,le_refl]

omit [CompleteSpace E] in
theorem dominates (hL : 0 < L) (hf : 0 < f)
    (hm : Summable (major (f/16) (terminal L) Z)) (s₀ : ℝ) (hs₀ : s₀ ≤ 0) (k : ℝ) :
    envelope (f/16) Z (amplitude L f) s₀ k ≤ upper (f/16) (terminal L) Z k := by
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨n,rfl⟩ := hk
    rw [Mixed.integers_apply,upper,Mixed.assemble_int]
    exact (envelope_at_mode (show 0 < terminal L by unfold terminal; positivity) (show 0 ≤ f/16 by positivity) hs₀
      (fun s hs => ⟨amplitude_pos hL f s,amplitude_le hL hf hs.2⟩) hm n).2
  · rw [envelope_atomic]
    simp only [upper,Mixed.assemble,dite_eq_right hk,le_refl]

theorem continuous (hL : 0 < L) (hf : 0 < f)
    (h : Frozen f (f/16) (terminal L) (frozenBound C L f) Z) (k : ℝ) :
    ContinuousOn (fun s => waveMode Z (amplitude L f s) k) (Iic 0) := by
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hk
    simp only [Mixed.integers_apply,waveMode,Mixed.assemble_int,tail]
    have hr : 0 ≤ terminal L := by unfold terminal; positivity
    have hs := (h.term_bound hf.le (by positivity) hr le_rfl).prod_symm.prod_factor j
    have hc : Continuous (amplitude L f) := continuous_iff_continuousAt.mpr
      (fun s => (amplitude_deriv L f s).continuousAt)
    refine continuousOn_tsum (f := fun n s => amplitude L f s ^ (n+2) • Z n j)
      (fun n => ((hc.pow (n+2)).smul (continuous_const (y := Z n j))).continuousOn) hs ?_
    intro n s h
    change _ ≤ ‖terminal L ^ (n+2) • Z n j‖
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (amplitude_pos hL f s).le _),abs_of_nonneg (pow_nonneg hr _)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (amplitude_pos hL f s).le (amplitude_le hL hf h) _) (norm_nonneg _)
  · simp only [waveMode,Mixed.assemble,dite_eq_right hk]
    exact continuousOn_const

/-- A single weighted majorant works before and after the time supremum,
and also proves absolute convergence at each frequency. -/
structure Estimate (L f D : ℝ) (Z : ℕ → ℤ → E) : Prop where
  summable : Summable (major (f/16) (terminal L) Z)
  absolute : ∀ s ≤ (0:ℝ), ∀ k, Summable
    (fun n : ℕ => ‖amplitude L f s ^ (n+2) • Z n k‖)
  continuous : ∀ k, ContinuousOn (fun s => waveMode Z (amplitude L f s) k) (Iic 0)
  zero : ∀ s, waveMode Z (amplitude L f s) 0 = 0
  major_zero : upper (f/16) (terminal L) Z 0 = 0
  major_nonneg : ∀ k, 0 ≤ upper (f/16) (terminal L) Z k
  major_integrable : Integrable (upper (f/16) (terminal L) Z) Mixed.mixed
  major_cost : (∫ k, upper (f/16) (terminal L) Z k ∂Mixed.mixed) ≤ D * L^2
  dominates : ∀ s ≤ (0:ℝ), ∀ k, weighted L f Z s k ≤ upper (f/16) (terminal L) Z k
  sup_le : ∀ s₀ ≤ (0:ℝ), ∀ k, envelope (f/16) Z (amplitude L f) s₀ k ≤ upper (f/16) (terminal L) Z k
  mixed : ∀ s₀ ≤ (0:ℝ), Integrable (envelope (f/16) Z (amplitude L f) s₀) Mixed.mixed ∧
    (∫ k, envelope (f/16) Z (amplitude L f) s₀ k ∂Mixed.mixed) ≤ D * L^2

theorem estimate (hL : 1 ≤ L) (hlo : 0 < lo) (hf : f ∈ Icc lo hi) (hC : 0 ≤ C)
    (hz : ∀ n, Z n 0 = 0) (h : Frozen f (f/16) (terminal L) (frozenBound C L f) Z) :
    Estimate L f (tailConstant lo hi C) Z := by
  have hL' := zero_lt_one.trans_le hL
  have hf' := hlo.trans_le hf.1
  have ht : 0 < terminal L := by unfold terminal; positivity
  have hρ : 0 ≤ f/16 := by positivity
  obtain ⟨ha,hb⟩ := h.majorant ht hlo hf.1
  have hc := scale_cost (lo := lo) hC hL hf.2
  have h0 : Integrable (0 : ℝ → ℝ) volume := integrable_zero _ _ _
  refine ⟨ha,fun s hs k => (single_mode ht hρ (amplitude_pos hL' f s)
    (amplitude_le hL' hf' hs) ha k).1,continuous hL' hf' h,fun _ => zero_mode hz _,
    upper_zero _ _ hz,upper_nonneg _ _ ht.le _,Mixed.integrable_assemble_iff.mpr
      ⟨h0,ha.prod.norm⟩,?_,pointwise hL' hf' ha,dominates hL' hf' ha,?_⟩
  · rw [upper,Mixed.integral_assemble h0 ha.prod.norm]
    simpa only [Pi.zero_apply,integral_zero,zero_add] using hb.trans hc
  · intro s₀ hs₀
    obtain ⟨ha',hb'⟩ := h.mixed_bound (r := amplitude L f) ht hρ hlo hf.1 hs₀
      (fun s hs => ⟨amplitude_pos hL' f s,amplitude_le hL' hf' hs.2⟩)
    exact ⟨ha',hb'.trans hc⟩

end Envelope

section Rows

variable {α f μ L H C lo K D : ℝ} {ha : 0 < α} {h1 : α < 1}
  {F : Front} {he : F.ε ≤ 1/10} {hl : 0 ≤ f} {e : Space F 0}
  {M : ℕ → ℝ} (s : Series F he ha h1 f μ hl e)

/-- Index one of the tower is the second vertical jet. -/
def coeff (n : ℕ) := s.Z 1 (n+2)

theorem modes (hb : Bounds F ha h1 f μ C M) : Modes (coeff s) :=
  formal_modes (s.formal 1) (WaveSpectrum.invertible_tail F ha h1 hb 2)
    (WaveKernel.adds F he ha h1 f hl 2 (by omega))

theorem projections (hb : Bounds F ha h1 f μ C M) :
    shift (s.A 1) = resonant f (coeff s) ∧ shift (s.B 1) = outer f (coeff s) := by
  constructor
  · exact funext fun n => ((modes s hb).finite_projections f n).1.symm
  · exact funext fun n => ((modes s hb).finite_projections f n).2.symm

theorem synth_row (m n : ℕ) (x y : ℝ) :
    synthesize (evalJet F (m+1)) (s.Z m n) x y =
      WaveSymmetry.row F (m+1) (s.Z m) n x y := by
  apply tsum_congr
  intro k
  rw [evalJet_apply,mul_comm]
  unfold Multilinear.phase
  rw [mul_comm Complex.I]
  rfl

theorem symmetry (hb : Bounds F ha h1 f μ C M)
    (hp : 0 < f) (hs : WavePhase.Symmetric F e)
    (m n : ℕ) (x y : ℝ) :
    conj (synthesize (evalJet F (m+1)) (s.Z m n) x y) =
      synthesize (evalJet F (m+1)) (s.Z m n) x y ∧
    synthesize (evalJet F (m+1)) (s.Z m n) (-x) (-y) =
      -synthesize (evalJet F (m+1)) (s.Z m n) x y := by
  rw [synth_row,synth_row]
  exact ⟨Complex.conj_eq_iff_re.mpr (WaveSymmetry.row_real F _ ha h1 he f hl _
      hb (s.formal m) hp n x y),WaveSymmetry.row_odd F _ ha h1 he f hl _ hb (s.formal m) hp
      (WavePhase.lift_symmetry F (s.lift m) hs) n x y⟩

def zeta (L t x y : ℝ) :=
  synthesize (evalJet F 2) (tail (amplitude L f t) (coeff s)) x y

theorem zeta_symmetry (hb : Bounds F ha h1 f μ C M)
    (hp : 0 < f) (hs : WavePhase.Symmetric F e)
    (hf : Frozen f (f/16) (terminal L) (frozenBound K L f) (coeff s))
    (hL : 0 < L) (t : ℝ) (ht : t ≤ 0) (x y : ℝ) :
    conj (zeta s L t x y) = zeta s L t x y ∧
    zeta s L t (-x) (-y) = -zeta s L t x y :=
  hf.physical_symmetry hp.le (by positivity) (amplitude_pos hL f t).le (amplitude_le hL hp ht)
    (evalJet F 2) x y (fun n => (symmetry s hb hp hs 1 (n+2) x y).1)
    (fun n => (symmetry s hb hp hs 1 (n+2) x y).2)

/-- The exact wave is the tail minus the conjugate pair, with the
minus sign prescribed by the recurrence. -/
theorem zeta_identity (hp : 0 < f)
    (hf : Frozen f (f/16) (terminal L) (frozenBound K L f) (coeff s))
    (hL : 0 < L) (t : ℝ) (ht : t ≤ 0) (x y : ℝ) :
    (∑' n : ℕ, ((amplitude L f t^n : ℝ) : ℂ) *
      WaveSymmetry.row F 2 (s.Z 1) n x y) =
    zeta s L t x y - pair (fun w => amplitude L f t • evalJet F 2 w (s.u 1)) x y := by
  have hc : evalJet F 2 y (GraphNegative.jet (both F) 2 (s.u 1)) =
      conj (evalJet F 2 y (s.u 1)) := by
    rw [evalJet_apply,evalJet_apply,GraphNegative.toFun_jet]
  apply Eq.trans _ (physical_series (s.formal 1) hf hp.le (by positivity)
    (amplitude_pos hL f t).le (amplitude_le hL hp ht) (evalJet F 2) x y hc).2
  exact tsum_congr fun n => congrArg (((amplitude L f t ^ n : ℝ) : ℂ) * ·)
    (synth_row s 1 n x y).symm

end Rows

section Actual
variable {α f L H C lo K D : ℝ} {ha : 0 < α} {h1 : α < 1}
  {F : Front} {he : F.ε ≤ 1/10} {hl : 0 ≤ f} {e : Space F 0}
  {M : ℕ → ℝ} (s : Series F he ha h1 f (mu L) hl e)

theorem frozen (hb : Bounds F ha h1 f (mu L) C M)
    (hh : f ≤ H) (hL : 0 < L)
    (hD : 0 ≤ D) (hK : AnalyticFactor H 2 K)
    (bound : Bound (shift (s.A 1)) (shift (s.B 1)) (mu L)
      (2 * exp (f/16) * terminal L) D) :
    Frozen f (f/16) (terminal L) (frozenBound (8*K*D) L f) (coeff s) := by
  rw [(projections s hb).1,(projections s hb).2] at bound
  exact frozen_of_projections (modes s hb) ⟨hl,hh⟩ hL hD hK bound.resonant bound.outer

/-- The strip estimates are derived from one tower of physical jets. -/
structure Result (L f T : ℝ) {hl : 0 ≤ f} {e : Space F 0}
    (s : Series F he ha h1 f (mu L) hl e) : Prop where
  major : Estimate L f T (coeff s)
  parity : ∀ t ≤ (0:ℝ), ∀ x y, conj (zeta s L t x y) = zeta s L t x y ∧
    zeta s L t (-x) (-y) = -zeta s L t x y
  expansion : ∀ t ≤ (0:ℝ), ∀ x y,
    (∑' n : ℕ, ((amplitude L f t^n : ℝ) : ℂ) * WaveSymmetry.row F 2 (s.Z 1) n x y) =
      zeta s L t x y - pair (fun w => amplitude L f t • evalJet F 2 w (s.u 1)) x y

theorem result (hb : Bounds F ha h1 f (mu L) C M) (hs : WavePhase.Symmetric F e)
    (hlo : 0 < lo) (hf : f ∈ Icc lo H) (hL : 1 ≤ L)
    (hD : 0 ≤ D) (hK : AnalyticFactor H 2 K)
    (bound : Bound (shift (s.A 1)) (shift (s.B 1)) (mu L)
      (2 * exp (f/16) * terminal L) D) :
    Result L f (tailConstant lo H (8*K*D)) s := by
  have hL' := zero_lt_one.trans_le hL
  have hf' := hlo.trans_le hf.1
  have h := frozen s hb hf.2 hL' hD hK bound
  exact ⟨estimate hL hlo hf (by have := hK.1; positivity)
      (fun n => (s.formal 1).mean (n+2)) h,
    zeta_symmetry s hb hf' hs h hL',zeta_identity s hf' h hL'⟩

/-- All scale dependence in (nl:N6b) is explicit. -/
theorem uniform (F : Front) (ha : 0 < α) (h1 : α < 1)
    (hlo : 0 < lo) (hH : 0 ≤ H) (hC : 0 ≤ C) (hM : ∀ m, 0 ≤ M m) :
    ∃ T D : ℝ, 0 ≤ T ∧ WaveTame.threshold F ha h1 H M ≤ D ∧ radius D ∈ Ioc (0:ℝ) 1 ∧
      ∀ᶠ L : ℝ in atTop, ∀ f ∈ Icc lo H, 1 ≤ L ∧
        2 * exp (f/16) * terminal L ≤ radius D * mu L ∧
        ∀ {e : Space F 0} {he : F.ε ≤ 1/10} {hl : 0 ≤ f}
          (s : Series F he ha h1 f (mu L) hl e), Bounds F ha h1 f (mu L) C M →
            WavePhase.Symmetric F e → Result L f T s := by
  let D := WaveHigh.scale F ha h1 H C M hH hC hM
  obtain ⟨hr,hu⟩ := WaveHigh.common F ha h1 hH hC hM
  obtain ⟨B,hB,hb⟩ := hu 1
  obtain ⟨A,hA⟩ := analytic_factor hH (show (0:ℝ) ≤ 2 by norm_num)
  refine ⟨tailConstant lo H (8*A*B),D,?_,WaveHigh.threshold F ha h1 hH hC hM,hr,?_⟩
  · have := hA.1
    unfold tailConstant
    positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),wave_radius hr.1 H] with L hL hrad
  intro f hf
  have hf' := hlo.trans_le hf.1
  have hL' := zero_lt_one.trans_le hL
  have hμ : mu L ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold mu; positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hL)⟩
  have hR := (hrad f hf' hf.2).1
  refine ⟨hL,hR,?_⟩
  intro e he hl s b hs
  exact result s b hs hlo hf hL hB hA (hb (he := he) (hl := hl) b hf' hf.2
    s.leading hs (s.lift 1) (s.formal 1) hμ ⟨by unfold terminal; positivity,hR⟩)

end Actual

section Selection
variable {α a H c C : ℝ} {τ : ℝ → ℝ}

/-- The two-sided gap in Lemma 2.11 gives approach from the left.
This is the branch picked by the strip, not an arbitrary inverse
of the growth function. -/
theorem frequency_limit (D : SpectralBounds.RateData α a H c C τ) :
    Tendsto (fun L => D.frequency (mu L)) atTop (𝓝[<] H) := by
  have ht : Tendsto mu atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num : (40:ℕ) ≠ 0)).inv_tendsto_atTop
  have ht' : Tendsto (fun L => H - mu L ^ 2 / c) atTop (𝓝 H) := by
    simpa using tendsto_const_nhds (x := H) |>.sub ((ht.pow 2).div_const c)
  have hu : ∀ᶠ L in atTop, H - mu L ^ 2 / c ≤ D.frequency (mu L) ∧ D.frequency (mu L) < H := by
    filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (gt_mem_nhds D.muBound_pos)]
      with L hL hb
    have hl := D.frequency_bounds (show 0 < mu L by unfold mu; positivity) hb.le
    exact ⟨sub_le_comm.mp hl.2.2.2.2.1,hl.2.2.1⟩
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' ht' tendsto_const_nhds
      (hu.mono fun _ h => h.1) (hu.mono fun _ h => h.2.le),hu.mono fun _ h => h.2⟩

end Selection

section Canonical
open WaveAssembly (seed)
open SpectralBounds (RateData)
open Weighted (H)
open Dispersion (physicalSquare)

variable {α f L a c C : ℝ} {ha : 0 < α} {h1 : α < 1} {F : Front}

/-- In the uniform window we retain the prescribed real phase for any
realization of the data of Proposition 4.6. -/
def Selected (F : Front) (he : F.ε ≤ 1/10) {α : ℝ} (ha : 0 < α) (h1 : α < 1)
    (L f T C : ℝ) (M : ℕ → ℝ) : Prop :=
  1 ≤ L ∧ ∃ hf : 0 < f, ∃ K G z, WaveCone.Frozen F ha h1 f (mu L) K G z ∧
    Bounds F ha h1 f (mu L) C M ∧
    ∀ K G z, ∀ g : WaveCone.Frozen F ha h1 f (mu L) K G z,
      ∃ s : Series F he ha h1 f (mu L) hf.le (seed g 0),
        (∀ m, s.u m = seed g (m+1)) ∧ WavePhase.Symmetric F (seed g 0) ∧ Result L f T s

/-- The selected positive branch actually enters the frozen window and
has the prescribed eigenvector for all sufficiently large L. This only
uses the constants of Sections 2 and 3 and the scaling of Section 5. -/
theorem physical (ha : 0 < α) (h1 : α < 1) :
    ∃ δ > (0:ℝ), ∀ F : Front, F.ε ≤ δ → ∀ h : Thin α F,
      let H := critical ha h1 h 0
      ∃ he : F.ε ≤ 1/10, ∀ {a c C : ℝ},
      ∀ d : RateData α a H c C (Band.rate H (physicalSquare ha h1 le_rfl F)),
      ∃ T B D : ℝ, ∃ M : ℕ → ℝ, 0 ≤ T ∧
        WaveTame.threshold F ha h1 H M ≤ D ∧ radius D ∈ Ioc (0:ℝ) 1 ∧
        ∀ᶠ L : ℝ in atTop,
          let f := d.frequency (mu L)
          f ∈ Ico (3/4*H) H ∧
          2 * exp (f/16) * terminal L ≤ radius D * mu L ∧
          Selected F he ha h1 L f T B M := by
  obtain ⟨t,ht,hfreq⟩ := GrowthShift.Control.critical_lower ha h1
  have ht' : 0 < 3/4*t := by positivity
  obtain ⟨δ,B,hδ,_,hctrl⟩ := WaveControl.uniform ha h1 ht'
  obtain ⟨ε,hε,hori⟩ := WaveOrientation.physical ha h1
  refine ⟨min (min ε δ) (1/10),by positivity,?_⟩
  intro F hf h H
  obtain ⟨hf',he⟩ := le_min_iff.mp hf
  obtain ⟨hε',hδ'⟩ := le_min_iff.mp hf'
  obtain ⟨C,M,hb⟩ := hori F hε' h
  have hH : 0 < H := (CriticalWindow.critical_spec ha h1 h le_rfl).pos
  refine ⟨he,?_⟩
  intro a c C' d
  have event : ∀ᶠ L : ℝ in atTop,
      let f := d.frequency (mu L)
      f ∈ Ico (3/4*H) H ∧ Bounds F ha h1 f (mu L) C M ∧
        ∃ K G z, WaveCone.Frozen F ha h1 f (mu L) K G z := by
    filter_upwards [d.scaled_frequency,(frequency_limit d).eventually hb,
      eventually_ge_atTop (1:ℝ)] with L hL ho hL'
    obtain ⟨hp,hr,hl,hu,_⟩ := hL
    have hμ : mu L ∈ Ioc (0:ℝ) 1 :=
      ⟨by unfold mu; positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hL')⟩
    have hf'' : 3/4*t ≤ d.frequency (mu L) :=
      (mul_le_mul_of_nonneg_left (hfreq F h).le (by norm_num : (0:ℝ) ≤ 3/4)).trans hl
    have hc := hctrl F hδ' h _ ⟨hf'',hu⟩ _ hμ hr
    obtain ⟨G,g⟩ := WaveAssembly.freeze hc
    exact ⟨⟨hl,hu⟩,(ho.2 _ _ _ _ g).2.2.2,_,G,_,g⟩
  obtain ⟨_,_,b,_⟩ := event.exists
  have hlo : 0 < 3/4*H := by positivity
  obtain ⟨T,D,hT,hd,hR,hevt⟩ := uniform F ha h1 hlo hH.le b.pos.le (fun m => (b.pos_m m).le)
  refine ⟨T,C,D,M,hT,hd,hR,?_⟩
  filter_upwards [event,hevt] with L hl ht
  intro f
  obtain ⟨hf'',hb',⟨K,G,z,g⟩⟩ := hl
  have hp := hlo.trans_le hf''.1
  obtain ⟨hL,hsize,hres⟩ := ht f ⟨hf''.1,hf''.2.le⟩
  refine ⟨hf'',hsize,hL,hp,K,G,z,g,hb',?_⟩
  intro k j p g'
  obtain ⟨hlead,hsym⟩ := WaveOrientation.leading g' hp he
  obtain ⟨s⟩ := WaveHigh.series F he ha h1 hp.le hb' hp hlead hsym
  exact ⟨s,fun m => WaveOrientation.seed_eq g' (s.lift m),hsym,hres s hb' hsym⟩

end Canonical

open StripTimes (nextScale)

/-- The scale and frequency are exactly those supplied to the varying
wave. Retain the radius margin for subsequent differentiation. -/
theorem strip {α k r b a A ψ t U : ℝ} {ha : 0 < α} {h1 : α < 1}
    (S : UniformSelection.Selection ha h1 k r b a A ψ t U) :
    ∃ η > 0, ∃ hη : η ≤ ψ, ∀ F : Front, ∀ hF : F.ε ≤ η, ∀ hf : Thin α F,
    ∃ he : F.ε ≤ 1/10, ∃ T C D : ℝ, ∃ M : ℕ → ℝ, 0 ≤ T ∧
      WaveTame.threshold F ha h1 (critical ha h1 hf 0) M ≤ D ∧
      ∀ᶠ l : ℝ in atTop,
        let L := nextScale l
        let f := (S.data F (hF.trans hη) hf).frequency (mu L)
        f ∈ Ico (3/4 * critical ha h1 hf 0) (critical ha h1 hf 0) ∧
        2 * exp (f/16) * terminal L ≤ radius D * mu L ∧
        Selected F he ha h1 L f T C M := by
  obtain ⟨δ,hδ,hphys⟩ := physical ha h1
  refine ⟨min δ ψ,lt_min hδ S.slopes.thickness.1,min_le_right ..,?_⟩
  intro F hF hf
  obtain ⟨he,h⟩ := hphys F (hF.trans (min_le_left ..)) hf
  obtain ⟨T,C,D,M,hT,hd,_,hevt⟩ := h (S.data F (hF.trans (min_le_right ..)) hf)
  have hn : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  exact ⟨he,T,C,D,M,hT,hd,hn.eventually hevt⟩

end Gsqg.StripWaveTail
