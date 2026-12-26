module

public import Gsqg.SourceCouplingPrice
public import Gsqg.Plane.RealStrip.SourceCouplingWindows

@[expose] public section

/-!
# Uniform leading estimate on the real strip

The background prices are independent of the parity of the direction.
Use the same constants and compare two real corrections in the ball.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.SourceCouplingPrice

open Weighted (Front both)
open Mixed (mixed)
open GraphLinear (Data)
open LateSpace (Params)
open Correction (Space)
open LateContraction (ball)
open Gsqg.LateSourceAggregate (Leading Residual)
open SourceCoupling (Represents)
open Gsqg.SourceCouplingWindows (Background)
open Gsqg.SourceCouplingWindows.Background.Both (MixedPath rhs)
open Gsqg.Plane.RealStrip.SourceCouplingWindows (direction)
open Gsqg.Plane.RealStrip.SourceCouplingWindows.Background (tangent)
open Gsqg.Plane.RealStrip.SourceCouplingWindows.Background.Both (T₁)
open Gsqg.SourceQuadraticWindows (Physical Interval cap)
open StripTimes (nextScale q)

export Gsqg.SourceCouplingPrice
  (constant bound bound_eq same Rates rates Profiles Masses weight_bound radiusBound radius_pos)

set_option maxHeartbeats 550000
set_option maxRecDepth 5000

variable {F : Front} {c₀ : ℝ}

/-- Both terms with the actual graph inputs and clock. All smallness
thresholds are chosen before the slab, the varying cutoff, the
background functions and the direction in the closed ball. -/
theorem actual (hc : 0 < c₀) (n₆ n₇ : ℕ) (Λ B₀ : ℝ)
    (P₀ : Data (both F)) (hp : P₀.p = Weighted.p F) (m : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {p : Params}, p.L = nextScale l →
      ∀ {f : ℝ}, f ≤ B₀ → ∀ {lam shear : ℝ → ℝ},
      Physical p c₀ f Λ n₆ n₇ lam shear →
      ∀ (P : Data (both F)), P.α = P₀.α → P.c = P₀.c → P.ε = P₀.ε → P.p = P₀.p →
      ∀ (d : Background p P), (∀ s : Interval p, d.l s = lam s) →
        Masses d m →
        (∃ N, MixedPath d N ∧ Residual p lam (rhs N)) ∧
        (∀ u v : Space F p, ‖u‖ ≤ ball p.Q → ‖v‖ ≤ ball p.Q →
          ∃ N, Represents mixed (tangent d (u-v)).diff N ∧
            Leading p lam (rhs N) (2*bound P₀ m) ‖u-v‖ (direction (u-v))) := by
  let K := bound P₀ m
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hl : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [hl.eventually (rates hc n₆ n₇ Λ m K),Gsqg.SourceCutoffPrice.reserve,
    Gsqg.SourceQuadraticWindows.budget B₀ (K := 0) le_rfl] with l hr hres hb
  intro p hL f hf lam shear hw P hα hc' hε hP d he x
  have hQ : p.Q = q l := by rw [hw.scale,hL]; rfl
  have hC : constant P m ≤ ENNReal.ofReal K := by
    unfold K
    rw [same hα hc' hε hP,bound_eq]
  have r := hr hL hw
  have j := hw.slab.join
  let c := x.windows r j
  have hs : c.size ≤ 1/64 := x.small r j
  obtain ⟨hi,hj⟩ := x.mixed_bounds r j hK hC hL (hres p hQ hL)
  refine ⟨c.r₄ (hs.trans (by norm_num)) hi hj lam,?_⟩
  intro u v hu hv
  have hnorm : ‖u-v‖ ≤ 2 * ball (q l) := by
    rw [← hQ,two_mul]
    exact (norm_sub_le u v).trans (add_le_add hu hv)
  have hsmall : cap B₀ p.L * ‖u-v‖ ≤ 1/64 := by
    rw [hL]
    exact (hb (norm_nonneg _) hnorm).small
  have hcost : ENNReal.ofReal (cap B₀ p.L) * ENNReal.ofReal ‖u-v‖ ≤ 1/64 := by
    rw [← ENNReal.ofReal_mul (by unfold cap; positivity)]
    refine (ENNReal.ofReal_le_ofReal hsmall).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  exact T₁ (u-v) c (hP.trans hp) (x.prices r j hK hC)
    (weight_bound r.good hw hf he) ((add_le_add hs hcost).trans (by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div])) lam

end Gsqg.Plane.RealStrip.SourceCouplingPrice
