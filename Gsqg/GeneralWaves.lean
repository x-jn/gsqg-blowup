module

public import Gsqg.GeneralClock
public import Gsqg.ComparisonLateOn

@[expose] public section

/-!
# Waves for all admissible ordinary strip data

At a fixed scale the normalization, frequency and tower of Lemma 5.6
are chosen before the four input paths. The varying mode uses the same
crossing as the clock selection. The output graph retains the actual
mixed continuous and atomic correction at that time.
-/

noncomputable section
open Set Filter
open scoped Topology Gsqg.GraphFront

namespace Gsqg.GeneralWaves

open Weighted (Front)
open GeneralInputs (Params)
open GeneralClock (Clock rate)
open StripTimes (exponent epsilon)
open StripWave (mu)
open EarlyModes (Regular Positive)
open StripWaveAssembly (AtScale Frozen SourceReady)
open StripWaveTail (coeff zeta)
open WaveAssembly (seed)
open WaveVarying (ell)
open GraphContinuity (Space)
open FirstScale (duration)
open ComparisonLateOn (Λ)
open TimeChange (clock freq physical)

set_option maxRecDepth 16000
set_option maxHeartbeats 900000

variable {s : Params} {lo hi f U D V N : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {b : Clock s lo hi f}

def start (b : Clock s lo hi f) (x : GeneralInputs.Datum s) := clock s.T (rate x) (b.joining x)

theorem large (b : Clock s lo hi f) : 0 < s.L := Real.rpow_pos_of_pos b.valid.hl _

/-- Rescaled coefficients of H1 and H2 on the inverse time interval. -/
def strip (b : Clock s lo hi f) (x : GeneralInputs.Datum s) :
    WaveTrace.Strip (duration s.c₀ f s.L) s.Q (Λ s.α) f := by
  have hT : 0 ≤ duration s.c₀ f s.L := by
    have hf := b.pos
    have hL := large b
    have hc₀ := b.valid.hc₀
    unfold duration FirstScale.growth
    positivity
  have h := WaveVarying.slab s.Q_pos.le hT (b.join x).late.coefficients
  exact ⟨start b x,
    freq f s.T x.frame.g ∘ physical (b.joining x) s.T (rate x),
    (fun t => x.b₀ t / rate x t) ∘ physical (b.joining x) s.T (rate x),h.1,h.2⟩

/-- One common frozen tower and the varying positive mode of each
datum, with both windows of the residual estimates. -/
structure Waves (F : Front) (he : F.ε ≤ 1/10) (b : Clock s lo hi f) (U D V N : ℝ) where
  large : 0 < s.L
  coeff_pos : 0 < s.c₀
  lower : 0 < lo
  positive : 0 < f
  regular : Regular b.valid.alpha b.valid.upper F s.L f
  K : ℝ
  G : ℝ
  g : WaveCone.Frozen F b.valid.alpha b.valid.upper f (mu s.L) K G
    (WaveAssembly.pair F b.valid.alpha b.valid.upper f)
  tower : WaveHigh.Series F he b.valid.alpha b.valid.upper f (mu s.L) positive.le (seed g 0)
  frozen : Frozen tower N
  z : GeneralInputs.Datum s → ℝ → Space F 1
  mode : ∀ x, Positive g D (strip b x) (z x)
  bound : ∀ _x : GeneralInputs.Datum s, ‖seed g 1‖ ≤ V
  ready : ∀ x, let w := strip b x
    SourceReady w.start (duration s.c₀ f s.L) s.Q s.L f (Λ s.α) U D V N
      (epsilon s.l) w.κ (z x) (seed g 1) (coeff tower)

/-- The crossing used by the universal wave theorem is forced to be the
same physical joining time as that of our fixed clock. -/
theorem realize (b : Clock s lo hi f)
    (hr : Regular b.valid.alpha b.valid.upper F s.L f)
    (hw : AtScale b.valid.alpha b.valid.upper F he s.l s.c₀ f s.c s.C s.τ U D V N) :
    Nonempty (Waves F he b U D V N) := by
  obtain ⟨hp,K,G,g,p,hfrozen,h⟩ := hw
  have hh (x : GeneralInputs.Datum s) :
      ∃ z, Positive g D (strip b x) z ∧ ‖seed g 1‖ ≤ V ∧
        let w := strip b x
        SourceReady w.start (duration s.c₀ f s.L) s.Q s.L f (Λ s.α) U D V N
          (epsilon s.l) w.κ z (seed g 1) (coeff p) := by
    obtain ⟨t,ht,heq,_,Hq,Y,X,hx,hv,y,z,hz,hm⟩ := h s.T s.Hp x.frame x.b₀ x.data
    have ha := b.unique x t (Ioo_subset_Icc_self ht) heq
    subst t
    exact ⟨z,⟨Hq,Y,X,hx,y,hz⟩,hv,hm⟩
  choose z hz using hh
  exact ⟨large b,b.valid.hc₀,b.positive,hp,hr,K,G,g,p,hfrozen,z,fun x => (hz x).1,
    fun x => (hz x).2.1,fun x => (hz x).2.2⟩

/-- The correction uses a different spelling of the same duration. -/
def Waves.trace (_w : Waves F he b U D V N) (x : GeneralInputs.Datum s) :
    WaveTrace.Strip (LateParameters.T s.l f s.c₀) s.Q (Λ s.α) f :=
  let j := strip b x
  ⟨j.start,j.κ,j.B,by rw [ComparisonLateOn.time_eq]; exact j.data,j.positive⟩

variable {ha : 0 < s.α} {hu : s.α < 1} {hf : CriticalBand.Thin s.α F}
  {R Z₀ C' A lo' B : ℝ} {n₆ n₇ : ℕ}
  {r : LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇}

abbrev params (r : LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) (x : GeneralInputs.Datum s) :=
  r.params (w.trace x)

abbrev Correction (r : LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) :=
  ∀ x : GeneralInputs.Datum s, LateSpace.Space F (params r w x)

def decomposition {p : LateSpace.Params} (w : Waves F he b U D V N) (x : GeneralInputs.Datum s)
    (Y : LevelGraph.Point → ℝ) (z : LateSpace.Space F p) (t u y : ℝ) :=
  Y ((t,u),y) +
    (ell (w.z x) (clock s.T (rate x) t) u y).re +
    (zeta w.tower s.L (clock s.T (rate x) t) u y).re +
    (GraphIncrement.profile (StarProduct.synth Mixed.mixed
      (LateSynthesis.row z (clock s.T (rate x) t)) u) y).re

def graph (w : Waves F he b U D V N) (Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ)
    (z : Correction r w) (x : GeneralInputs.Datum s) (p : LevelGraph.Point) :=
  decomposition w x (Y x) (z x) p.1.1 p.1.2 p.2

def spectrum (w : Waves F he b U D V N) (z : Correction r w) :
    GeneralInputs.Datum s → EarlySpectral.Fourier s.Q F.ε :=
  fun x => LateSynthesis.U (z x)

end Gsqg.GeneralWaves
