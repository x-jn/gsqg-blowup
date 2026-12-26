module

public import Gsqg.Plane.RealStrip.GeneralWindows
public import Gsqg.Plane.RealStrip.GeneralWaves
public import Gsqg.Plane.RealStrip.ComparisonSlow

@[expose] public section

/-!
# Joining estimates for the full real family

The same arbitrary admissible datum supplies the (H1) frame, the
(H2) reference coefficient and the two external fields. The estimate
on the slow graph needs only its common Fourier bound. Its width
parameter is the prescribed exponent CM, with no lower bound added.
-/

noncomputable section
open Set Filter
open scoped Topology Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.ComparisonWindows

open Weighted (Front)
open SlowProfile (get get_bound)
open VerticalJet (domain)
open LevelGraph (bands)
open StripTimes (epsilon)
open Gsqg.ComparisonWindows (Cost)

variable {F : Front} {l y : ℝ}

variable {α T M R CV D Cw K₀ : ℝ} {m : ℕ}
    {ν β χ ψ : ℝ → ℝ}
    {V : Icc 0 T → Class α D CV (D/(100*M)) R}
    {Y : LevelGraph.Point → ℝ}

theorem slow (h : ComparisonSlow.Spectral F m l Cw K₀ ψ ν χ β V Y)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) (hy : y ∈ bands F.ε) :
    Cost (ψ t) (2 * epsilon l ^ 3) (fun u => Y ((t,u),y)) x := by
  obtain ⟨p,rfl,u,_,_,hs,hf,rfl⟩ := h
  have hpc : p.L ≤ p.c := by linarith [hf.gap,p.L_pos]
  have hd := SlowProfile.horizontal_output (f := u) hpc ⟨t,ht⟩ x y
  rw [← LevelVelocity.domain_eq] at hy
  have hb := hf.solution.2.1
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,← (hs t ht).1,two_mul]
  refine add_le_add ((get_bound _ _ hy).trans
    ((SlowProfile.point_bound (f := u) hpc ⟨t,ht⟩ x).trans hb)) ?_
  have h₀ : 0 < p.scale t := (p.bar_pos _).trans_le (p.lower _ ht)
  have hn := SlowProfile.horizontal_norm (f := u) hpc ⟨t,ht⟩ 1 (x / p.scale t)
  simp only [SlowProfile.horizontal,pow_one,mul_div_cancel₀ x h₀.ne',Nat.factorial_one,
    Nat.cast_one,one_mul] at hn
  rw [← smul_eq_mul,← map_smul]
  exact (get_bound _ _ hy).trans (hn.trans hb)

end Gsqg.Plane.RealStrip.ComparisonWindows

namespace Gsqg.Plane.RealStrip.GeneralWindowsFamily

open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves strip Correction graph start)
open Gsqg.ComparisonSourceScale (Data)
open Gsqg.ComparisonTerminalAssembly (rates)
open FirstScale (duration)
open TimeChange (freq clock longitudinal transverse)
open StripTimes (epsilon)
open LevelGraph (bands)
open LateContraction (ball)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {s : Params} {lo f U D V N R Z C' B K : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {n₆ n₇ m : ℕ} {hf : CriticalBand.Thin s.α F} {b : Clock s lo U f}
  {w : Waves F he b U D V N} {Y : Datum s → LevelGraph.Point → ℝ}

theorem alignment (b : Clock s lo U f) (x : Datum s) :
    GeneralWindows.Alignment (strip b x) (b.joining x) s.T (rate x)
      (freq f s.T x.frame.g) :=
  ⟨rfl,fun _ ht => congrArg (freq f s.T x.frame.g) ((b.join x).late.rescale.left ht)⟩

/-- This is the slow part on the whole physical interval. The notation
`CM-6` cancels the offset in the definition of `ComparisonSlow.Spectral`. -/
def Slow (F : Front) (m : ℕ) (f K : ℝ) (Y : Datum s → LevelGraph.Point → ℝ) :=
  ∀ x : Datum s, ComparisonSlow.Spectral (M := s.M) F m s.l (s.CM-6) K (freq f s.T x.frame.g)
    (rate x) (longitudinal x.frame) (transverse x.frame) (fun t => x.p t) (Y x)

theorem Slow.on_interval (hY : Slow F m f K Y) (b : Clock s lo U f) (x : Datum s) :
    GeneralWindows.Slow F s.l (b.joining x) s.T (freq f s.T x.frame.g) (Y x) :=
  fun _ ht u _ hy =>
    ComparisonWindows.slow (hY x) (Icc_subset_Icc (b.join x).start.le le_rfl ht) u hy

variable (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
    lo B s.CM n₆ n₇ m)
  (hY : Slow F m f K Y)
  (z : Correction A.prepared w)
  (hz : ∀ i : Datum s, ‖z i‖ ≤ ball s.Q)

include hY hz

theorem windows (x : Datum s) :
    Gsqg.ComparisonProfiles.Windows F s.l f (duration s.c₀ f s.L) (b.joining x) s.T
      (rate x) (graph w Y z x) :=
  GeneralWindows.windows A (alignment b x) (hY.on_interval b x) w.frozen (w.mode x) (hz x)

theorem right (x : Datum s) :
    Gsqg.StripMatrixLate.Right F (WaveAssembly.seed w.g 0) s.l f (duration s.c₀ f s.L)
      (b.joining x) s.T (rate x) (freq f s.T x.frame.g) (graph w Y z x) :=
  GeneralWindows.right A (alignment b x) (hY.on_interval b x) w.frozen (w.mode x) (hz x)

theorem st_Zbd (i : Datum s) :
    let S := duration s.c₀ f s.L
    let lam := freq f s.T i.frame.g
    let Z₀ := graph w Y z i
    (∀ t ∈ Icc (b.joining i) s.T, clock s.T (rate i) t ∈ Icc (start b i) (-S) →
      ∀ x, ∀ y ∈ bands F.ε,
        let E := fun u => Z₀ ((t,u),y)
        |E x| + |lam t * deriv E x| ≤ epsilon s.l ^ 2) ∧
    Gsqg.StripMatrixLate.Right F (WaveAssembly.seed w.g 0) s.l f S
      (b.joining i) s.T (rate i) lam Z₀ :=
  ⟨fun t ht hr x y hy => (GeneralWindows.left A (alignment b i)
    (hY.on_interval b i) w.frozen (w.mode i) (hz i) t ht hr x y hy).pay,
    right A hY z hz i⟩

omit hY in
theorem terminal (i : Datum s)
    {source : LateSelection.Source F}
    (hr : RealStrip.Correction.Regular (GeneralWaves.params A.prepared w i) source)
    (heq : RealStrip.Correction.rep (z i) =ᵐ[Mixed.mixed] (A.prepared.problem (w.trace i)).result source) :
    Gsqg.ComparisonProfiles.Terminal F (rates b.valid.hc₁ b.valid.hc₀ b.valid.hC b.positive
      (b.frequency.1.trans b.frequency.2)) m s.l (b.joining i) (graph w Y z i) (Y i) :=
  GeneralWindows.terminal (Y := Y i) A (alignment b i) w.frozen (w.mode i) (hz i)
    b.valid.hc₁ b.valid.hC hr heq

end Gsqg.Plane.RealStrip.GeneralWindowsFamily
