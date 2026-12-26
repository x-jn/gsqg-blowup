module

public import Gsqg.Plane.Recovery.OffsetScale
public import Gsqg.Plane.Recovery.SpreadWeight
public import Gsqg.Plane.Recovery.CompareCaps

/-!
# Constants for the translated planar comparison

The cutoff derivative, its action on vertically weighted bounded fields
and its exact range all refer to a single kernel. The numerical margins
are uniform in the ordinary generation.
-/

@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
namespace Gsqg.Plane.Recovery.Offset
open Scales

def Margins (α γ c Cw C b : ℝ) (n : ℕ) : Prop :=
  let D := Scales.D α b n
  let E := ComparisonScales.depth b Cw n
  let H := Scales.H b (n+1)
  let Q := Scales.Q b (n+1)
  1 ≤ b^40 ∧ 1 ≤ H ∧ StripTimes.epsilon (L b n) ≤ γ/16 ∧
  (1+2*D) * exp (-(c/2) * L b (n+1)) ≤ 1 ∧
  (1+b^40) * (1+2*D) ≤ exp (E/2) ∧
  5*(16*C*H)*Q^Cw ≤ Q^(Cw+3) ∧ 2*(16*C*H) ≤ γ*Q^(Cw+3)

structure Cutoff (α K C : ℝ) : Prop where
  positive : 1 ≤ K
  constant : 1 ≤ C
  control : ∀ {d : ℝ}, 0 < d →
    let k := VelocityPhysical.cutoff α GevreyBump.ρ d
    (∀ z, k z ≠ 0 → ‖z‖ ≤ d) ∧
    (∀ z, z ≠ 0 → ‖fderiv ℝ k z‖ ≤ K * Kernel.radius z ^ (-2-α)) ∧
    (∀ (x : Point) {f : Field} {B : ℝ}, 0 ≤ B →
      (∀ y, k (x-y) ≠ 0 → (1+|y.2|)*|f y| ≤ B) → ‖Kernel.convolve k f x‖ ≤ C * B)

theorem cutoff_control {α : ℝ} (ha : 0 < α) (hu : α < 1) : ∃ K C, Cutoff α K C := by
  obtain ⟨K,hK,hk⟩ := cutoff_bounds ha hu
  obtain ⟨C,hC,hc⟩ := weighted_constant ha hu (zero_lt_one.trans_le hK)
  refine ⟨K,C,hK,hC,?_⟩
  intro d hd
  obtain ⟨hi,hs,hr,hf⟩ := hk hd
  exact ⟨hr,hf,hc hi hs⟩

theorem eventually_margins {α γ c Cw : ℝ} (ha : 0 < α) (hu : α < 1) (hc : 0 < c)
    (hγ : 0 < γ) (hCw : 2 ≤ Cw) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ, Margins α γ c Cw C b n :=
  scale_bounds ha hu hc hγ hCw (16*C)

end Gsqg.Plane.Recovery.Offset
