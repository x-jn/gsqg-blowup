module

public import Gsqg.LateQuadraticMass
public import Gsqg.Plane.RealStrip.LateSynthesis
public import Gsqg.Plane.RealStrip.SourceQuadraticWindows

@[expose] public section

/-!
# Joint mass of a real correction

The same frequency majorant works throughout the constant extension.
The clamped row and the reindexed row have identical norms on the
two bands. No symmetry of the vertical labels enters the estimate.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateQuadraticMass
open Weighted (Front)
open LateSpace (Params)
open Gsqg.SourceQuadraticWindows (Interval cap cap_large scale width)
open Gsqg.Plane.RealStrip.SourceQuadraticWindows (input input_bound majorant_eq majorant_mass)

export Gsqg.LateQuadraticMass
  (size size_ae size_eq Cost Tracks Under join_mem under under_const upper upper_bound
   upper_meas point one two slow main tail pair_mass factor_main first Prices prices)

namespace Cost
export Gsqg.LateQuadraticMass.Cost (add integral of_major congr plus)
end Cost

variable {B : Front} {p : Params} {Y : ℝ} {lam : ℝ → ℝ}

theorem correction (A : C(p.I,ℝ)) (hA : Under p lam A) (z : Correction.Space B p)
    (h : ∀ s : Interval p, scale p (lam s) s ≤ cap Y p.L) :
    Cost A (LateSynthesis.U z) (cap Y p.L * ‖z‖) := by
  have hc : 0 ≤ cap Y p.L := (by norm_num : (0:ℝ) ≤ 4).trans (cap_large _ p.hL)
  refine Cost.of_major (fun t => (hA t).1) (upper_bound hc (majorant_mass z)) ?_
  intro t
  let s : Interval p := ⟨p.join t,join_mem p t⟩
  have ha := (hA t).1
  have hl : 0 ≤ lam s := ha.trans (hA t).2
  have hρ : 0 ≤ p.ρ s := (p.radius _ (p.join t).property).1
  filter_upwards [majorant_eq z] with k hk
  have hn : ‖LateSynthesis.U z k t‖ = ‖Correction.raw z k s‖ := by
    rw [← LateSynthesis.row_eq,LateSynthesis.row,LinearIsometryEquiv.norm_map]
    change ‖Correction.raw z k t‖ = ‖Correction.raw z k (max p.a (t:ℝ))‖
    rw [Correction.raw,Correction.raw,p.clamp_eq,p.clamp_max]
  have hb : ‖LateSynthesis.U z k t‖ ≤ width p s * input z k := by
    rw [hn]
    exact (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr
      (mul_nonneg hρ (abs_nonneg k)))).trans (input_bound z k s)
  have h₁ : 1 + A t * |k| ≤ (1+lam s)*(1+|k|) := by
    have ht : A t ≤ lam s := (hA t).2
    nlinarith [mul_le_mul_of_nonneg_right ht (abs_nonneg k),abs_nonneg k]
  have hi := SourceQuadraticWindows.input_nonneg z k
  have hw : (1:ℝ≥0∞) + ENNReal.ofReal |k| = ENNReal.ofReal (1 + |k|) := by
    rw [ENNReal.ofReal_add zero_le_one (abs_nonneg _),ENNReal.ofReal_one]
  rw [upper,hk,← ofReal_norm,Real.norm_eq_abs,
    hw,← ENNReal.ofReal_mul (by positivity : 0 ≤ 1+|k|),← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul h₁ hb (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = scale p (lam s) s * ((1+|k|)*input z k) := by unfold scale; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h s) (by positivity)

end Gsqg.Plane.RealStrip.LateQuadraticMass
