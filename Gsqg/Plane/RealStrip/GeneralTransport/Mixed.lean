module

public import Gsqg.Plane.RealStrip.GeneralTransport
public import Gsqg.Plane.RealStrip.SourceShearComparison
public import Gsqg.Plane.RealStrip.LateSourceMixed

@[expose] public section

/-! # Cost of the shear difference on the assigned clock -/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralTransport
open Set Filter
open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves params)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.ComparisonSourceScale (Data)
open Gsqg.SourceShearWindows (Clocks Inputs Numbers Budget pairCost fundamental tail)
open Gsqg.Plane.RealStrip.SourceShearWindows (mixedCost mixed_full_bound)
open Gsqg.Plane.RealStrip.LateSourceTransport (full)
open Gsqg.Plane.RealStrip.LateSourceMixed (Piece)
open StripTimes (q nextScale epsilon)
open StripWave (amplitude)
open FirstScale (duration)

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

def Mixed (F : Front) (α C U lo c₀ V N : ℝ) (n₆ n₇ n : ℕ) (l : ℝ) : Prop :=
  ∃ K H : ℝ,
      1 ≤ H ∧ Budget F (nextScale l) (q l) (epsilon l) K H (pairCost U V) N ∧
      mixedCost K H (pairCost U V) N (epsilon l) ≤ q l^n * epsilon l^3 ∧
      ∀ f ∈ Icc lo U, 1 ≤ H*f ∧
        Numbers α C l f (duration c₀ f (nextScale l)) K
          (q l^n₆ * amplitude (nextScale l) f (-duration c₀ f (nextScale l))) n₇

theorem uniform_mixed (F : Front) (α C U : ℝ) {lo c₀ V N : ℝ} (hlo : 0 < lo)
    (hc₀ : 0 < c₀) (hV : 0 ≤ V) (hN : 0 ≤ N) (n₆ n₇ : ℕ) :
    ∃ n : ℕ, ∀ᶠ l : ℝ in atTop, Mixed F α C U lo c₀ V N n₆ n₇ n l :=
  SourceShearWindows.uniform_mixed F α C U hlo hc₀ hV hN n₆ n₇

variable {F : Front} {s : Params} {lo f U D V N R Z C' B K : ℝ}
    {m n₆ n₇ k : ℕ} {b : Clock s lo U f}
    {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {Y : Datum s → LevelGraph.Point → ℝ}

variable (w : Waves F he b U D V N) (x : Datum s)
variable (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ
    U D V N R Z C' lo B s.CM n₆ n₇ k)

variable {n : ℕ} (y : Family F m K b Y)
    (h : Mixed F s.α s.C U lo s.c₀ V N n₆ n₇ n s.l)

include h in
theorem estimates :
    let p := params A.prepared w x
    ∃ J H : ℝ, Clocks p (epsilon s.l) J ((w.trace x).B - cut b x) (cut b x) ∧
      Inputs p (epsilon s.l) H (pairCost U V) N (slow y x) (fundamental F (w.z x))
        (tail F s.L f (StripWaveTail.coeff w.tower)) ∧
      (∀ t ∈ Icc p.a 0, |cut b x t| ≤ J) ∧
      mixedCost J H (pairCost U V) N (epsilon s.l) ≤ s.Q^n * epsilon s.l^3 := by
  obtain ⟨J,H,hH,_,hc,ht⟩ := h
  obtain ⟨hHf,hpr⟩ := ht f A.frequency
  obtain ⟨hu,hv,hb⟩ := window_estimates w x A y hH hHf hpr
  exact ⟨J,H,hu,hv,hb,hc⟩

theorem slow_base (hs : GeneralInputs.Valid s) :
    slow y (ofSymmetric (x.base hs)) = 0 := by
  unfold slow
  rw [y.u_base x hs]
  exact SourceShearWindows.slowGraph_zero (p₀ := SlowFixedContinuous.retime
    (y.p (ofSymmetric (x.base hs)))) F (show 1 ≤ m+2 by omega) _

include h in
theorem mixed_price (z : Correction.Space F (params A.prepared w x))
    (hz : ‖z‖ ≤ LateContraction.ball s.Q) :
    let x₀ := ofSymmetric (x.base b.valid)
    let p := params A.prepared w x
    let Φ (i : Datum s) := full (p := p) (w.trace i).B (cut b i)
      (slow y i) (fundamental F (w.z i)) (tail F s.L f (StripWaveTail.coeff w.tower))
    Piece p (w.trace x).κ (Φ x z - Φ x₀ z) (s.Q^n * epsilon s.l^3) := by
  obtain ⟨_,_,hc,hi,hb,hr⟩ := estimates w x A y h
  dsimp only
  rw [slow_base x y b.valid]
  exact mixed_full_bound hc hi rfl hb z hz (w.trace x).κ (w.trace x).B hr

end Gsqg.Plane.RealStrip.GeneralTransport
