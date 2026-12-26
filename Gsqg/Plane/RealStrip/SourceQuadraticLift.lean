module

public import Gsqg.SourceQuadraticLift
public import Gsqg.Plane.RealStrip.Correction

@[expose] public section

/-!
# Common graph inputs and mixed frequency majorants

A real correction defines a graph in each time slice. All slices use
the same representative, with no reflection constraint in the labels.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront Topology
namespace Gsqg.Plane.RealStrip.SourceQuadraticWindows
open Weighted (Front both)
open Mixed (mixed)
open VerticalJet (Jet)
open GraphLinear (Data)
open GraphLinearJet (space)
open GraphRemainder (kernelCost polynomial changes envelopeInput)
open SourceMajorant (Profile Scaled moment)
open SourceQuadratic (Inputs charge weightedSup)
open SourceCutoff (Mass massCost Prices)
open Wiener (analytic bracket)
open LateSpace (Params)
open Correction (Space raw)
open StripLinearLow (weight second slot tiny)
open StripLinearSplit (denom val)
open StripTimes (nextScale q)
open EvolutionPhysical (Slab)

set_option maxRecDepth 5000
set_option maxHeartbeats 600000

variable {F : Front} {p : Params} {a b c D : ℝ} {U V M : Profile}

export Gsqg.SourceQuadraticWindows (increase bound_moment real_control Interval)

section Lift
open Correction (rep rep_meas rep_integrable rep_ae)
open LateSpace.Ambient (toModel)
open AnalyticGraph (dX norm_dX measurable_dX)

def slice (z : Space F p) (s : Interval p) (k : ℝ) : LateSpace.J F :=
  (rep_meas z).mk (rep z) k (p.clamp s)

theorem slice_strong (z : Space F p) (s : Interval p) :
    StronglyMeasurable (slice z s) :=
  (ContinuousMap.evalCLM ℂ (M := LateSpace.J F) (p.clamp s)).continuous.comp_stronglyMeasurable
    (rep_meas z).stronglyMeasurable_mk

theorem slice_integrable (z : Space F p) (s : Interval p) :
    Integrable (slice z s) mixed :=
  (ContinuousMap.evalCLM ℂ (M := LateSpace.J F) (p.clamp s)).integrable_comp
    ((rep_integrable z).congr (rep_meas z).ae_eq_mk)

theorem slice_point (z : Space F p) (s : Interval p) :
    ∀ᵐ k ∂mixed, |k| * ‖slice z s k‖ ≤ ‖toModel z.val k‖ := by
  filter_upwards [(rep_meas z).ae_eq_mk,rep_ae z] with k hk he
  let t := p.clamp s
  rw [slice,← hk,he]
  change |k| * ‖(p.factor k t)⁻¹ • toModel z.val k t‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (p.factor_pos _ _).le),← mul_assoc]
  have hh : |k| ≤ p.factor k t :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (mul_nonneg (p.radius _ t.property).1 (abs_nonneg k))))
  have h' : |k| * (p.factor k t)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]; exact (div_le_one (p.factor_pos _ _)).mpr hh
  exact (mul_le_of_le_one_left (norm_nonneg _) h').trans
    ((toModel z.val k).norm_coe_le_norm t)

theorem slice_horizontal (z : Space F p) (L : ℝ) (hL : 0 ≤ L) (s : Interval p) :
    Integrable (dX L (slice z s)) mixed := by
  refine ((L1.integrable_coeFn (toModel z.val)).norm.const_mul L).mono'
    (measurable_dX (slice_strong z s).aestronglyMeasurable L) ?_
  filter_upwards [slice_point z s] with k hk
  rw [norm_dX hL,mul_assoc]
  exact mul_le_mul_of_nonneg_left hk hL

/-- A single strongly measurable representative for all times and
horizontal scales. The encoded norm provides the factor of |k|. -/
def toSpace (z : Space F p) (L : ℝ) (hL : 0 ≤ L) (s : Interval p) :
    space mixed L (both F) :=
  ⟨slice z s,slice_strong z s,slice_integrable z s,slice_horizontal z L hL s⟩

theorem toSpace_ae (z : Space F p) :
    ∀ᵐ k ∂mixed, ∀ (L : ℝ) (hL : 0 ≤ L) (s : Interval p),
      (toSpace z L hL s).val k = raw z k s := by
  filter_upwards [(rep_meas z).ae_eq_mk] with k hk
  exact fun _ _ s => congrArg (fun u : LateSpace.Path F p => u (p.clamp s)) hk.symm

theorem toSpace_cont (z : Space F p) (l : Interval p → ℝ) (h : ∀ s, 0 ≤ l s) (k : ℝ) :
    Continuous fun s => (toSpace z (l s) (h s) s).val k :=
  ((rep_meas z).mk (rep z) k).continuous.comp
    ((continuous_const.max (continuous_subtypeVal.min continuous_const)).subtype_mk _)


end Lift
end Gsqg.Plane.RealStrip.SourceQuadraticWindows
