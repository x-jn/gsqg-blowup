module

public import Gsqg.FirstNonlinearSource
public import Gsqg.FirstWaveGrid
public import Gsqg.StripWaveTail
public import Gsqg.FirstShiftLoss
public import Gsqg.WaveSummation

@[expose] public section

/-!
# First-strip directional coupling from the prescribed wave

The frequency representatives here are those of the original physical
tower, split after degree one. The seed and the tail have a common
time-independent moment bound, fixed before the first scale or lattice.
The output is constructed by summing the directional series.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Gsqg.GraphFront

namespace Gsqg.FirstWaveFamily

set_option maxRecDepth 5000
set_option maxHeartbeats 600000

open Weighted (Front both)
open Mixed (first)
open FirstSourceControl (Times R)
open FirstNonlinear (Coeff Vector)
open GraphLinear (Data)
open SourceMajorant (Profile moment)
open SourceCoupling (Inputs Coefficients coefficients)
open FirstNonlinearT (amplitude second Family first_measure)
open FirstWaveGrid (extend seedBound)
open VerticalJet (Jet)

variable {N : ℕ} {F : Front} {P : Data (both F)} {hN : 0 < N} {L : ℝ}
    {m : ℝ≥0∞} {w : Times L → Coeff hN P}

/-- The directional estimate only needs separate controls on the
two parts of the background and smallness of the resulting mass. -/
structure Control (hN : 0 < N) (P : Data (both F)) (L : ℝ)
    (w : Times L → Coeff hN P) (m : ℝ≥0∞) : Prop where
  nonnegative : ∀ t, 0 ≤ R L P.L t
  small : (amplitude L + second L) * m ≤ 1/32
  split : ∃ M T : Profile, moment (first N hN) (M+T) ≤ m ∧
    ∀ t : Times L, ∃ A B : ℝ → Jet (both F) 1,
      Inputs (first N hN) P (R L P.L t) 0 A B 0 (amplitude L) (second L) 0 M T ∧
        (w t).val = 0 + A + B

theorem Control.family (h : Control hN P L w m) (z : Times L → Coeff hN P) :
    ∃ M T : Profile, ∃ G : Vector L F, ∃ Y : Family P hN L (R L P.L) M T G,
      (∀ t, (Y t).x = w t) ∧ (∀ t, (Y t).z = z t) ∧
        moment (first N hN) (M+T) ≤ m := by
  obtain ⟨M,T,hm,hc⟩ := h.split
  choose A B hA hB using hc
  have hs (t : Times L) : AnalyticGraph.mass (first N hN) 1 0 P.L (w t).val ≤ 1/32 := by
    rw [hB]
    refine (hA t).small (h.nonnegative t) (r := amplitude L + second L)
      (by rw [zero_add]) ?_
    rw [zero_add]
    exact (mul_le_mul_right hm _).trans h.small
  choose X hX using fun t => coefficients P (w t) (z t) (first_measure hN) (hs t)
  refine ⟨M,T,fun t => SourceCoupling.series (X t),fun t =>
    ⟨0,A t,B t,hA t,w t,z t,hB t,?_,(hX t).inverse⟩,fun _ => rfl,fun _ => rfl,hm⟩
  exact (hX t).summable.integrable (Wiener.analytic_ge_one le_rfl)


open WaveResolvent (Space Bounds costAll)
open WaveHigh (Series)
open WaveRadius (Bound)
open WaveBootstrap (shift)
open StripWave (mu terminal Frozen frozenBound tailConstant waveMode AnalyticFactor)
open Wiener (analytic horizontal)

variable {α lo hi D K C f : ℝ} {M : ℕ → ℝ} {ha : 0 < α} {h1 : α < 1}
    {he : F.ε ≤ 1/10} {hl : 0 ≤ f} {e : Space F 0}

/-- This constant depends only on the fixed spectral band, the front
and the two fixed constants in the tail estimate. -/
def cap (F : Front) {α : ℝ} (ha : 0 < α) (h1 : α < 1) (lo hi D K : ℝ) :=
  2 * analytic (hi/16) 1 * (1 + horizontal hi 1) *
      (ENNReal.ofReal (costAll F ha h1 1) + ENNReal.ofReal (costAll F ha h1 1)) +
    ENNReal.ofReal (max 1 hi * tailConstant lo hi (8*K*D))

theorem cap_lt : cap F ha h1 lo hi D K < ⊤ := by
  unfold cap analytic horizontal
  finiteness

section Tower
variable (s : Series F he ha h1 f (mu L) hl e)

theorem first_pair (i : ℤ) (h : i ≠ 1) (h' : i ≠ -1) : s.Z 0 1 i = 0 := by
  simp [(s.formal 0).first,WaveCoefficients.seed,h,h']

theorem pair_mass (hN : 0 < N) (hh : f ≤ hi) :
    moment (first N hN) (seedBound f (f/16) (s.Z 0 1)) ≤
      2 * analytic (hi/16) 1 * (1 + horizontal hi 1) *
        (ENNReal.ofReal (costAll F ha h1 1) + ENNReal.ofReal (costAll F ha h1 1)) := by
  rw [FirstWaveGrid.pair_mass hN (first_pair s)]
  refine mul_le_mul' (mul_le_mul' (mul_le_mul_right ?_ _) (add_le_add le_rfl ?_)) ?_
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hh (abs_nonneg _))
  · simp only [(s.formal 0).first,WaveCoefficients.seed,ite_true,
      show (-1:ℤ) ≠ 1 by norm_num,ite_false,← ofReal_norm,norm_neg,GraphNegative.jet_norm]
    exact add_le_add (ENNReal.ofReal_le_ofReal (s.control 0))
      (ENNReal.ofReal_le_ofReal (s.control 0))

/-- Actual coefficients of the part of degree at least two, restricted
to the first jet. No representative is changed between the estimates. -/
def remainder (n : ℕ) := s.Z 0 (n+2)

theorem frozen (hb : Bounds F ha h1 f (mu L) C M) (hh : f ≤ hi) (hL : 0 < L)
    (hD : 0 ≤ D) (hK : AnalyticFactor hi 2 K)
    (bound : Bound (shift (s.A 1)) (shift (s.B 1)) (mu L)
      (2 * Real.exp (f/16) * terminal L) D) :
    Frozen f (f/16) (terminal L) (frozenBound (8*K*D) L f) (remainder s) := by
  have heq : remainder s = FirstWaveGrid.lower (StripWaveTail.coeff s) := by
    funext n k
    exact (WaveKernel.lower_solution F he ha h1 f hl _ _ (by decide : 1 ≤ 2)
      hb (s.lift 1) (s.lift 0) (s.formal 1) (s.formal 0) (n+2) k).symm
  rw [heq]
  exact FirstWaveGrid.frozen_lower (by unfold terminal; positivity)
    (StripWaveTail.frozen s hb hh hL hD hK bound)


def full (t : Times L) :=
  extend (WaveSummation.series (s.Z 0) (StripWave.amplitude L f t))

theorem decompose (hL : 0 < L) (hf : 0 < f)
    (h : Frozen f (f/16) (terminal L) (frozenBound C L f) (remainder s))
    (t : Times L) :
    full s t = 0 + StripWave.amplitude L f t • extend (s.Z 0 1) +
      waveMode (remainder s) (StripWave.amplitude L f t) := by
  rw [zero_add (StripWave.amplitude L f t • extend (s.Z 0 1))]
  have hR : 0 < terminal L := by unfold terminal; positivity
  have hs := (h.majorant hR hf le_rfl).1
  funext k
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨i,rfl⟩ := hk
    have hu := (StripWave.single_mode hR (by positivity)
      (StripWave.amplitude_pos hL f t) (StripWave.amplitude_le hL hf t.property.2) hs i).1
    have ht : Summable (fun n : ℕ => StripWave.amplitude L f t ^ n • s.Z 0 n i) :=
      (summable_nat_add_iff 2).mp hu.of_norm
    simp only [full,Mixed.integers_apply,FirstWaveGrid.extend_int,WaveSummation.series,
      Pi.add_apply,Pi.smul_apply,waveMode,Mixed.assemble_int,StripWave.tail]
    rw [← ht.sum_add_tsum_nat_add 2,Finset.sum_range_succ,Finset.sum_range_one,
      (s.formal 0).start,Pi.zero_apply,smul_zero,pow_one,
      zero_add (StripWave.amplitude L f t • s.Z 0 1 i)]
    rfl
  · simp [full,FirstWaveGrid.extend,waveMode,Mixed.assemble,hk]

end Tower


section Actual

variable {hp : 0 ≤ P.L} (s : Series F he ha h1 P.L (mu L) hp e)

/-- The moment bound is for the same split as the pointwise directional
control. In particular it contains the negative first pair. -/
theorem control (hb : Bounds F ha h1 P.L (mu L) C M)
    (hlo : 0 < lo) (hf : P.L ∈ Icc lo hi) (hL : 1 ≤ L)
    (hD : 0 ≤ D) (hK : AnalyticFactor hi 2 K)
    (bound : Bound (shift (s.A 1)) (shift (s.B 1)) (mu L)
      (2 * Real.exp (P.L/16) * terminal L) D)
    (hw : ∀ t, (w t).val = full s t)
    (hsmall : (amplitude L + second L) * cap F ha h1 lo hi D K ≤ 1/32) :
    Control hN P L w (cap F ha h1 lo hi D K) := by
  have hpos := zero_lt_one.trans_le hL
  have hfreq := hlo.trans_le hf.1
  have hfrozen := frozen s hb hf.2 hpos hD hK bound
  have hr (t : Times L) : R L P.L t ∈ Icc (P.L/16/2) (P.L/16) :=
    FirstAnalytic.bounds hfreq (by positivity : 0 < L^40) t.property
  have hC : 0 ≤ 8*K*D := by have := hK.1; positivity
  obtain ⟨T,hT,hA⟩ := FirstWaveGrid.coupling_inputs (P := P) hN hL hC hlo hf
    (le_max_left 1 hi) (hf.2.trans (le_max_right _ _)) (first_pair s)
    (fun t => (hr t).2) (fun t => t.val) (fun t => t.property.2) hfrozen
  refine ⟨fun t => (by positivity : 0 ≤ P.L/16/2).trans (hr t).1,hsmall,
    seedBound P.L (P.L/16) (s.Z 0 1),T,?_,?_⟩
  · have hm := (hA ⟨0,neg_nonpos.mpr (by positivity),le_rfl⟩).leading_bound.right
    rw [SourceMajorant.moment_add hm]
    exact add_le_add (pair_mass s hN hf.2) hT
  · intro t
    refine ⟨_,_,?_,(hw t).trans (decompose s hpos hfreq hfrozen t)⟩
    simpa only [amplitude,second,terminal,inv_pow] using hA t

end Actual


open SourceCoupling (atScale)

/-- The admissible amplitude and the required mass smallness hold
simultaneously and uniformly on the compact frequency band. The bound
on degree two is evaluated inside the radius of the physical tower. -/
theorem eventual (P : Data (both F)) {c : ℝ} (hc : 0 < c)
    (hlo : 0 < lo) (hD : 0 ≤ D) (hK : AnalyticFactor hi 2 K) :
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} {hN : 0 < N} {f : ℝ} {hf : 0 ≤ f}
      {e : Space F 0} (s : Series F he ha h1 f (mu L) hf e)
      {w : Times L → Coeff hN (atScale P f hf)} {C : ℝ} {M : ℕ → ℝ},
      Bounds F ha h1 f (mu L) C M → f ∈ Icc lo hi →
      (∀ r ∈ Icc 0 (c * mu L), Bound (shift (s.A 1)) (shift (s.B 1)) (mu L) r D) →
      (∀ t, (w t).val = full s t) →
      Control hN (atScale P f hf) L w (cap F ha h1 lo hi D K) := by
  filter_upwards [StripWave.wave_radius hc hi,FirstShiftLoss.large P
    (cap_lt (ha := ha) (h1 := h1) (F := F) (lo := lo) (hi := hi) (D := D) (K := K))]
    with L hR hL
  intro N hN f hf e s w C M hb hh bound hw
  have hl : 0 < L := by linarith [hL.1]
  have hr := (hR f (hlo.trans_le hh.1) hh.2).1
  exact control (P := atScale P f hf) s hb hlo hh (by linarith [hL.1]) hD hK
    (bound _ ⟨by unfold terminal; positivity,hr⟩) hw hL.2.1

end Gsqg.FirstWaveFamily
