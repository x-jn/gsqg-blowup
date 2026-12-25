module

public import Gsqg.GeneralWindows
public import Gsqg.GeneralWaves

@[expose] public section

/-!
# Joining estimates for the entire ordinary family

The same arbitrary admissible datum supplies the (H1) frame, the
(H2) reference coefficient and the two external fields. The estimate
on the slow graph needs only its common Fourier bound. Its width
parameter is the prescribed exponent CM, with no lower bound added.
-/

noncomputable section
open Set Filter
open scoped Topology Gsqg.GraphFront
namespace Gsqg.GeneralWindowsFamily

open Weighted (Front)
open GeneralInputs (Params)
open GeneralClock (Clock rate)
open GeneralWaves (Waves strip Correction graph start)
open ComparisonSourceScale (Data)
open ComparisonTerminalAssembly (rates)
open FirstScale (duration)
open TimeChange (freq clock longitudinal transverse)
open StripTimes (epsilon)
open LevelGraph (bands)
open LateContraction (ball)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {s : Params} {lo f U D V N R Z C' B K : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {n₆ n₇ m : ℕ} {hf : CriticalBand.Thin s.α F} {b : Clock s lo U f}
  {w : Waves F he b U D V N} {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}

theorem alignment (b : Clock s lo U f) (x : GeneralInputs.Datum s) :
    GeneralWindows.Alignment (strip b x) (b.joining x) s.T (rate x)
      (freq f s.T x.frame.g) :=
  ⟨rfl,fun _ ht => congrArg (freq f s.T x.frame.g) ((b.join x).late.rescale.left ht)⟩

/-- This is the slow part on the whole physical interval. The notation
`CM-6` cancels the offset in the definition of `ComparisonSlow.Spectral`. -/
def Slow (F : Front) (m : ℕ) (f K : ℝ) (Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ) :=
  ∀ x : GeneralInputs.Datum s, ComparisonSlow.Spectral (M := s.M) F m s.l (s.CM-6) K (freq f s.T x.frame.g)
    (rate x) (longitudinal x.frame) (transverse x.frame) (fun t => x.p t) (Y x)

theorem Slow.on_interval (hY : Slow F m f K Y) (b : Clock s lo U f) (x : GeneralInputs.Datum s) :
    GeneralWindows.Slow F s.l (b.joining x) s.T (freq f s.T x.frame.g) (Y x) :=
  fun _ ht u _ hy =>
    ComparisonWindows.slow (hY x) (Icc_subset_Icc (b.join x).start.le le_rfl ht) u hy

variable (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
    lo B s.CM n₆ n₇ m)
  (hY : Slow F m f K Y)
  (z : Correction A.prepared w)
  (hz : ∀ i : GeneralInputs.Datum s, ‖z i‖ ≤ ball s.Q)

include hY hz

theorem windows (x : GeneralInputs.Datum s) :
    ComparisonProfiles.Windows F s.l f (duration s.c₀ f s.L) (b.joining x) s.T
      (rate x) (graph w Y z x) :=
  GeneralWindows.windows A (alignment b x) (hY.on_interval b x) w.frozen (w.mode x) (hz x)

theorem right (x : GeneralInputs.Datum s) :
    StripMatrixLate.Right F (WaveAssembly.seed w.g 0) s.l f (duration s.c₀ f s.L)
      (b.joining x) s.T (rate x) (freq f s.T x.frame.g) (graph w Y z x) :=
  GeneralWindows.right A (alignment b x) (hY.on_interval b x) w.frozen (w.mode x) (hz x)

theorem st_Zbd (i : GeneralInputs.Datum s) :
    let S := duration s.c₀ f s.L
    let lam := freq f s.T i.frame.g
    let Z₀ := graph w Y z i
    (∀ t ∈ Icc (b.joining i) s.T, clock s.T (rate i) t ∈ Icc (start b i) (-S) →
      ∀ x, ∀ y ∈ bands F.ε,
        let E := fun u => Z₀ ((t,u),y)
        |E x| + |lam t * deriv E x| ≤ epsilon s.l ^ 2) ∧
    StripMatrixLate.Right F (WaveAssembly.seed w.g 0) s.l f S
      (b.joining i) s.T (rate i) lam Z₀ :=
  ⟨fun t ht hr x y hy => (GeneralWindows.left A (alignment b i)
    (hY.on_interval b i) w.frozen (w.mode i) (hz i) t ht hr x y hy).pay,
    right A hY z hz i⟩

omit hY in
theorem terminal (i : GeneralInputs.Datum s)
    {source : LateSelection.Source F}
    (hr : LateSelection.Regular (GeneralWaves.params A.prepared w i) source)
    (heq : LateSpace.rep (z i) =ᵐ[Mixed.mixed] (A.prepared.problem (w.trace i)).result source) :
    ComparisonProfiles.Terminal F (rates b.valid.hc₁ b.valid.hc₀ b.valid.hC b.positive
      (b.frequency.1.trans b.frequency.2)) m s.l (b.joining i) (graph w Y z i) (Y i) :=
  GeneralWindows.terminal (Y := Y i) A (alignment b i) w.frozen (w.mode i) (hz i)
    b.valid.hc₁ b.valid.hC hr heq

end Gsqg.GeneralWindowsFamily
