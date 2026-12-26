module

public import Gsqg.ComparisonForcingMass
public import Gsqg.Plane.RealStrip.LateQuadraticMass

@[expose] public section

/-!
# Smallness of the physical graph with a real correction

Only the estimate for the correction uses the enlarged space.
The three background estimates and the calculation of their sum
apply directly to the same Fourier paths.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.ComparisonForcingMass
namespace Calculation
/-! Both windows are used for the varying waves and the frozen tail. -/
open Set MeasureTheory
open Gsqg.LateQuadraticMass (Cost Tracks under under_const slow)
open Gsqg.ComparisonForcingMass.Calculation (Tight combine)
open Gsqg.SourceCouplingInputs (FieldPath Slice Packet)
open Gsqg.SourceCouplingPrice (radiusBound Rates)
open Gsqg.SourceQuadraticWindows (Physical Budget cap cap_large)
open LateSpace (Params)
open Correction (Space)
open LateContraction (ball)
open Gsqg.LateQuadraticLimit (Input)
open LateSymbolLimit (clock)
open Gsqg.EarlySpectral (Scale)
open Weighted (Front both)
open VerticalJet (Jet)
open WaveTrace (Strip)
open Mixed (mixed)
open scoped Gsqg.GraphFront
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 10000
variable {B : Front} {p : Params}
  {Λ c₀ f M Y V N : ℝ} {n₆ n₇ : ℕ}

open StripWaveAssembly (mode)
open WaveVarying (modes)
open Gsqg.LateQuadraticLimit (frozen)

theorem assembled {u : FieldPath B} {v : ℝ → Slice B} {Z : ℕ → ℤ → Jet (both B) 2}
    {b ℓ t g a : Input p.I B.ε}
    (w : Strip p.T p.Q Λ f) (hs : w.start = p.a)
    (h : Packet p w.κ u v Z f M Y V N)
    (hp : Physical p c₀ f Λ n₆ n₇ w.κ w.B)
    (r : Rates p Λ (Gsqg.SourceCouplingInputs.size M Y V N) 0)
    (d : Budget Y p.L 8 (2 * ball p.Q))
    (hY : f ≤ Y) (hV : 0 ≤ V)
    (hb : Tracks p u b) (hℓ : Tracks p (modes v) ℓ)
    (ht : Tracks p (mode p.L f Z) t)
    {G : C(Scale p.Q,Jet (both B) 1)} (hG : ‖G‖ ≤ radiusBound p * V)
    (hg : g =ᵐ[mixed] EarlyModes.pair G)
    (z : Space B p) (hz : ‖z‖ ≤ ball p.Q)
    (ha : a =ᵐ[mixed] RealStrip.LateSynthesis.U z) :
    Tight (clock w).val b ∧ Tight (clock w).val (b+ℓ+t+a) ∧
    Tight (frozen p.Q f) (g+t) := by
  have hA := under (p := p) w hs
  have hC := under_const (p := p) w hs
  have hf := w.data.frequency.le
  have hj := hp.slab.join
  have hc : 0 ≤ cap Y p.L := (by norm_num : (0:ℝ) ≤ 4).trans (cap_large _ p.hL)
  have hcap : cap Y p.L * ‖z‖ ≤ 1/512 := by
    have hr : (p.L ^ 70)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ p.hL)
    linarith only [hr,d.jets,mul_le_mul_of_nonneg_left hz hc]
  have hcost := RealStrip.LateQuadraticMass.correction _ hA z (r.good.bounded hp.slab hY)
  have hsmall : Cost (clock w).val a (1/512) :=
    le_trans (hcost.congr ha) (ENNReal.ofReal_le_ofReal hcap)
  exact combine (b := b) (ℓ := ℓ) (t := t) (z := a) (g := g) r (fun t => (hA t).1) hf
    (slow h r hA hb) (Gsqg.LateQuadraticMass.main h r hj hA hℓ)
    (Gsqg.LateQuadraticMass.tail h r hj hA ht)
    hsmall ((Gsqg.LateQuadraticMass.first (p := p) G hf hY hV hG).congr hg)
    (Gsqg.LateQuadraticMass.tail h r hj hC ht)

end Calculation
end Gsqg.Plane.RealStrip.ComparisonForcingMass
