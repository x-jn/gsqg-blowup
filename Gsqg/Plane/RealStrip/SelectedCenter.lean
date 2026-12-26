module

public import Gsqg.Plane.RealStrip.SelectionBudget
public import Gsqg.Plane.RealStrip.GeneralSymmetryZero
public import Gsqg.Plane.RealStrip.GeneralWindowsProposition

@[expose] public section

/-!
# The comparison correction for the actual strip

We erase only the two exterior fields. The same fixed point construction
is evaluated at both inputs, including the same varying first harmonic,
the same finite tower and the same coefficient of the second weight.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralWindowsProposition

open Set Filter
open GeneralInputs (Params)
open Weighted (Front)
open Gsqg.Plane.RealStrip.GeneralWaves (params)
open Gsqg.LateSourceAggregate (Price)
open StripTimes (q epsilon)
open CriticalWindow (critical)
open Gsqg.ComparisonLateOn (Λ)

set_option maxRecDepth 24000
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo f U D V N R Z C' : ℝ}
  {F : Front} {he : F.ε ≤ 1/10} {n₆ n₇ m : ℕ}
  (h : Result s F he lo f U D V N R Z C' n₆ n₇ m)

private theorem Result.assigned_fixed (i : Datum s) :
    ‖h.z i‖ ≤ LateContraction.ball s.Q ∧ Correction.rep (h.z i) =ᵐ[Mixed.mixed]
      (h.A.scale.prepared.problem (h.w.trace i)).result ((h.assigned i).f (h.z i)) := by
  rw [h.assigned_source i]
  exact h.solution.fixed i

/-- At the exterior-free input, the old and the unrestricted equations
agree on the symmetric subspace. Uniqueness in the full ball identifies
the actual selected correction with an element of that subspace. -/
theorem Result.symmetric_base (i : Datum s) :
    let i₀ := ofSymmetric (i.base h.b.valid)
    ∃ u : LateSpace.Space F (params h.A.scale.prepared h.w i), Correction.embed u = h.z i₀ := by
  intro i₀
  let P := h.A.scale.prepared
  have hi := GeneralSolved.estimates h.A h.w h.y h.d h.hd i₀
  have he := GeneralSymmetryZero.selected_input P h.w h.y h.d h.hd i hi.1
  refine Correction.range_of_fixed (f := (h.assigned i₀).f)
    (P.scale (h.w.trace i₀)) (h.assigned i₀).estimates P.budget
    (h.assigned i₀).input P.small ?_ (h.assigned_fixed i₀)
  rw [h.assigned_source i₀]
  exact fun u hu => (he u hu).even

/-- The sole use of the factor Q raised to the linear early exponent is
included in degree. The constant does not depend on the strip input. -/
theorem Result.close_base (i : Datum s) (n : ℕ)
    (hp : let i₀ := ofSymmetric (i.base h.b.valid)
      let g := GeneralSolved.forcing h.A h.w h.y h.d h.hd
      Price (params h.A.scale.prepared h.w i) (h.w.trace i).κ
        (g i (h.z i₀) - g i₀ (h.z i₀)) (s.Q ^ n * epsilon s.l ^ (3/2:ℝ))
          (s.Q ^ n * epsilon s.l ^ 2)) :
    let z₀ : Correction.Space F (params h.A.scale.prepared h.w i) :=
      h.z (ofSymmetric (i.base h.b.valid))
    ‖h.z i - z₀‖ ≤
      Correction.coefficient F h.b.valid.alpha h.b.valid.upper
        (critical h.b.valid.alpha h.b.valid.upper h.hf 0) Z C' lo *
      s.Q ^ Correction.degree s.α (Λ s.α) n₆ n * epsilon s.l ^ (3/2:ℝ) := by
  let i₀ := ofSymmetric (i.base h.b.valid)
  refine Correction.on_prepared h.A.scale.prepared (h.w.trace i)
    (g := (h.assigned i).f) (h := (h.assigned i₀).f) (x := h.z i) (y := h.z i₀)
    (h.assigned i).estimates (h.assigned i₀).estimates
    (h.assigned i).input (h.assigned i₀).input
    (h.assigned_fixed i) (h.assigned_fixed i₀) n ?_
  rw [h.assigned_source i, h.assigned_source i₀]
  exact hp

end Gsqg.Plane.RealStrip.GeneralWindowsProposition
