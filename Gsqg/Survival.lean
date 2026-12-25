module

public import Gsqg.OuterMap
public import Gsqg.StripSource

@[expose] public section

/-! The physical terminal gradient at every truncation and the
contradiction between uniform boundedness and growth at a fixed point. -/

namespace Gsqg.Outer

open StripSpace StripMap Set Function

variable {a : Parameters} {c D T : ℝ}

/-- The true derivative after subtracting the plateaus of the first n+1
transported profiles. No projected matrices enter this definition. -/
noncomputable def gradient (v : StripSource.Family a T) (x : a.space) (n : ℕ) :=
  fderiv ℝ (Synthesis.velocity a.α
    (v.centeredSum n (x, endpoint (v.solves x)))) 0

/-- A fixed solution on the whole interval gives a uniform bound on all
of its true partial gradients, without any passive-solution assumption. -/
theorem uniform_gradient (hα : 0 < a.α) (h1 : a.α < 1) (hc : 0 < a.c)
    (hL : 1 < a.L 0) (hstep : ∀ n, a.L (n+1) = a.L n ^ (5/4 : ℝ))
    (v : StripSource.Family a T) (x : a.space) :
    ∃ B : ℝ, ∀ n, ‖gradient v x n‖ ≤ B := by
  obtain ⟨K,hK,ho⟩ := HeatBound.operator_bound hα h1
  obtain ⟨q,hq,_,he⟩ := v.passives x
  obtain ⟨B,hB⟩ := uniform_terminal (v.solves x) hq hc hL hstep h1 hK ho
  refine ⟨B, fun n => ?_⟩
  have hx := hB (Finset.range (n+1))
  rw [he n] at hx
  exact hx

/-- The strip outputs and gradient lower bounds at fixed points imply
failure of universal survival. -/
theorem witness_of_induction (hd : StripData.Conclusions a.enlarge)
    (hr : Ready a c D) (hα : 0 < a.α) (h1 : a.α < 1)
    (hc : 0 < a.c) (hL : 1 < a.L 0) (hstep : ∀ n, a.L (n+1) = a.L n ^ (5/4 : ℝ))
    (hT : 0 < T)
    (build : StripSource.Family a.enlarge T → Outputs a c D)
    (estimate : ∀ v : StripSource.Family a.enlarge T, ∀ x,
      IsFixedPt ((build v).selfmap hr) x →
      ∃ k : ℝ, 0 < k ∧ ∀ n, k * Scales.H (a.L 0) n ≤ ‖gradient v x n‖) :
    ∃ x : a.enlarge.space, ∃ t : ℝ, t ≤ T ∧
      BlowupAt a.α t (fun z => a.enlarge.series univ x z - mean (a.enlarge.series univ x)) := by
  apply hd.same_witness (LocalTheory.local_theory hα h1) hT
  intro regular
  obtain ⟨v⟩ := StripSource.Family.of_survival (a := a.enlarge) regular
  obtain ⟨x,hx,_⟩ := fixed_outputs hd hr (build v)
  obtain ⟨k,hk,grow⟩ := estimate v x hx
  exact Scales.no_uniform_bound hL hk grow (uniform_gradient (a := a.enlarge) hα h1 hc hL hstep v x)

end Gsqg.Outer
