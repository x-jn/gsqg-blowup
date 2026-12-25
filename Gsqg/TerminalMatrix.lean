module

public import Gsqg.Survival
public import Gsqg.StripMatrix

@[expose] public section

/-!
# From the assigned matrices to the obstruction at the terminal time

The comparisons here concern the prediction and the cutoff velocity.
A lower bound on the assigned matrix alone cannot replace a lower bound
on the true derivative. The entry, time and plateau tests are all used.
-/

noncomputable section
namespace Gsqg.Outer

open Set Function Projection StripSpace StripMap StripMatrix
open scoped NNReal

variable {a : Parameters} {T c D : ℝ}

/-- Inputs to the matrix retraction for one strip. A proof that the
prediction is trace free is required on the full data space. -/
structure Prediction (a : Parameters) (T : ℝ) where
  radius : Radius a T
  start : Icc 0 T
  tolerance : ℝ≥0
  lip : ℝ≥0
  predicted : C(a.space, Paths (Icc 0 T))
  trace : ∀ x, traceFree (predicted x)

namespace Prediction

variable (p : Prediction a T) (v : StripSource.Family a T) (j : ℕ)
    (hα : 0 < a.α) (h1 : a.α < 1) (hd : StripData.Conclusions a)

def projected (x : a.space) : Paths (Icc 0 T) :=
  assigned v j p.radius hα h1 hd p.start p.tolerance p.lip p.predicted x

theorem continuous_projected : Continuous (p.projected v j hα h1 hd) :=
  assigned_continuous v j p.radius hα h1 hd p.start p.tolerance p.lip p.predicted

theorem projected_trace (x : a.space) : traceFree (p.projected v j hα h1 hd x) :=
  assigned_trace v j p.radius hα h1 hd p.start p.tolerance p.lip p.predicted x (p.trace x)

/-- The two estimates in Step 4 of the final induction, with the two
Lipschitz constants budgeted separately. -/
structure Tests (x : a.space) : Prop where
  entries : ∀ i k t, |raw v j p.radius hα h1 hd x i k t - p.predicted x i k t| ≤ p.tolerance
  rates : ∃ K₀ Kh : ℝ≥0, K₀ + Kh ≤ p.lip ∧
    (∀ i k, LipschitzOnWith K₀ (raw v j p.radius hα h1 hd x i k) (Ici p.start)) ∧
    ∀ i k, LipschitzOnWith Kh (p.predicted x i k) (Ici p.start)
  plateau : ∀ t : Icc 0 T, ∀ z ∈ cell, Transport.square z < (p.radius.val (x,t))^2 →
    ∀ i ≤ j, v.strip i (x,t) z = 1

theorem actual (x : a.space) (ht : p.Tests v j hα h1 hd x) (t : Icc 0 T) :
    operator (p.projected v j hα h1 hd x) t =
      fderiv ℝ (Synthesis.velocity a.α (v.centeredSum j (x,t))) 0 := by
  obtain ⟨K₀,Kh,hK,hL,hM⟩ := ht.rates
  exact assigned_physical v j p.radius hα h1 hd p.start p.tolerance p.lip p.predicted
    x (p.trace x) ht.entries K₀ Kh hK hL hM t (ht.plateau t)

theorem terminal_eq (x : a.space) (ht : p.Tests v j hα h1 hd x) :
    operator (p.projected v j hα h1 hd x) (endpoint (v.solves x)) = gradient v x j :=
  p.actual v j hα h1 hd x ht _

end Prediction

/-- The three physical identities at a fixed point. Equality to a later
plane profile holds on the central cell only. -/
def Matches (o : Outputs a c D) (x : a.enlarge.space) : Prop :=
  Parameters.profile x 0 = o.first x ∧
  (∀ n z, z ∈ cell → Parameters.profile x (n+1) z = o.later x n z) ∧
  ∀ n, a.amplitude x (n+1) = imageAmplitude a n (o.stretch x n)

/-- The base case and induction step now need estimates on the cutoff
comparison only. Lower growth is required on the assigned matrices (M3),
as established independently of any fixed-point identities in the paper. -/
theorem witness_of_matrix_tests (hd : StripData.Conclusions a.enlarge)
    (hr : Ready a c D) (hα : 0 < a.α) (h1 : a.α < 1)
    (hc : 0 < a.c) (hL : 1 < a.L 0) (hstep : ∀ n, a.L (n+1) = a.L n ^ (5/4 : ℝ))
    (hT : 0 < T) (hk : 0 < c)
    (build : StripSource.Family a.enlarge T → Outputs a c D)
    (p : StripSource.Family a.enlarge T → ℕ → Prediction a.enlarge T)
    (m3 : ∀ v x j, c * Scales.H (a.L 0) j ≤
      ‖operator ((p v j).projected v j hα h1 hd x) (endpoint (v.solves x))‖)
    (first : ∀ v x, Matches (build v) x → (p v 0).Tests v 0 hα h1 hd x)
    (later : ∀ v x, Matches (build v) x → ∀ n,
      (∀ i ≤ n, (p v i).Tests v i hα h1 hd x) →
      (p v (n+1)).Tests v (n+1) hα h1 hd x) :
    ∃ x : a.enlarge.space, ∃ t : ℝ, t ≤ T ∧
      BlowupAt a.α t (fun z => a.enlarge.series univ x z - mean (a.enlarge.series univ x)) := by
  apply witness_of_induction hd hr hα h1 hc hL hstep hT build
  intro v x hfix
  have hm : Matches (build v) x := (build v).fixed_data hr hfix
  have tests (j : ℕ) : (p v j).Tests v j hα h1 hd x := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      cases j with
      | zero => exact first v x hm
      | succ n => exact later v x hm n fun i hi => ih i (Nat.lt_succ_of_le hi)
  refine ⟨c,hk,fun n => ?_⟩
  rw [← (p v n).terminal_eq v n hα h1 hd x (tests n)]
  exact m3 v x n

end Gsqg.Outer
