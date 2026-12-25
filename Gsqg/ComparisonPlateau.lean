module

public import Gsqg.RealizedComparison

@[expose] public section

/-!
# Closed plateaux and physical matrices in the outer induction

Index zero is the first strip.  At each subsequent index the comparison
uses tests only through the preceding index.  We retain the closed ball
of twice the mask radius, even though the mask itself needs a smaller ball.
-/

noncomputable section
namespace Gsqg.Outer

open Set Filter StripSpace StripSpace.Parameters StripSource StripMatrix StripMap
  MovingFrame FirstStretch OldWidths

set_option maxRecDepth 12000

variable {a : Parameters} {γ c C τ : ℝ} {ρ : ℝ → ℝ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}

namespace Construction

variable (d : Construction (a := a) v ha hu hd γ c C τ)
  (scale : ∀ i, a.L (i+1) = a.L i ^ (5 / 4 : ℝ))
  (x : a.enlarge.space)

/-- The paper's invariant I together with the two separate Lipschitz
budgets and the entry tests used in proving it. -/
structure Compared (n : ℕ) : Prop where
  tests : ∀ i ≤ n, (d.stage i).p.Tests v i ha hu hd x
  holds : PredictionInduction.Holds (b := a.L 0) v (fun i => (d.stage i).p) x ha hu hd n

/-- The tests can be recovered on every finite prefix from the proved
successor rule. Matrix equality by itself would not supply the separate
rates of the raw and predicted matrices. -/
theorem compared_iff (hf : d.Follows scale) (hx : Matches (d.outputs scale) x) (n : ℕ) :
    d.Compared x n ↔
      PredictionInduction.Holds (b := a.L 0) v (fun i => (d.stage i).p) x ha hu hd n := by
  refine ⟨fun h => h.holds, fun h => ⟨?_, h⟩⟩
  have tests (j : ℕ) : (d.stage j).p.Tests v j ha hu hd x := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      cases j with
      | zero => exact d.matches_first scale x hx
      | succ i => exact hf x hx i fun k hk => ih k (Nat.lt_succ_of_le hk)
  exact fun i _ => tests i

/-- Produce both invariants at once. The successor premise never asks
for tests or a plateau of the new strip. -/
theorem comparison_induction (hx : Matches (d.outputs scale) x)
    (h₀ : ∀ t : Icc 0 (time (a.L 0)), ∀ z : Point,
      Transport.square z ≤ (2 * (d.stage 0).p.radius.val (x,t))^2 → v.strip 0 (x,t) z = 1)
    (step : ∀ n, (∀ i ≤ n, (d.stage i).p.Tests v i ha hu hd x) →
      (d.stage (n+1)).p.Tests v (n+1) ha hu hd x ∧
      ∀ t : Icc 0 (time (a.L 0)),
        (∀ z : Point, Transport.square z ≤ (2 * (d.stage (n+1)).p.radius.val (x,t))^2 →
          v.strip (n+1) (x,t) z = 1) ∧
        operator ((d.stage (n+1)).p.projected v (n+1) ha hu hd x) t =
          StripMatrix.matrix v (n+1) (d.stage (n+1)).p.radius (x,t)) :
    ∀ n, d.Compared x n := by
  intro n
  induction n with
  | zero =>
    have ht := d.matches_first scale x hx
    refine ⟨?_,PredictionInduction.holds_first ht h₀⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact ht
  | succ n ih =>
    obtain ⟨ht,hp⟩ := step n ih.tests
    constructor
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|hlt
      · exact ht
      · exact ih.tests i (Nat.le_of_lt_succ hlt)
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|hlt
      · exact hp
      · exact ih.holds i (Nat.le_of_lt_succ hlt)

namespace Compared

variable {d x} {n : ℕ} (h : d.Compared x n)
include h

/-- The cutoff and the projection both disappear on every time slice. -/
theorem actual (i : ℕ) (hi : i ≤ n) (t : Icc 0 (time (a.L 0))) :
    operator ((d.stage i).p.projected v i ha hu hd x) t =
      fderiv ℝ (Synthesis.velocity a.α (v.centeredSum i (x,t))) 0 ∧
    StripMatrix.matrix v i (d.stage i).p.radius (x,t) =
      fderiv ℝ (Synthesis.velocity a.α (v.centeredSum i (x,t))) 0 := by
  have ht := (d.stage i).p.actual v i ha hu hd x (h.tests i hi) t
  exact ⟨ht,(h.holds i hi t).2.symm.trans ht⟩

/-- The lower bound (ou:big) is for the true derivative of the centered
partial sum at the endpoint of this same solution. -/
theorem growth : c * Scales.H (a.L 0) n ≤ ‖gradient v x n‖ :=
  ((d.stage n).final x).trans_eq
    (congrArg norm ((d.stage n).p.terminal_eq v n ha hu hd x (h.tests n le_rfl)))

/-- State the plateau at the physical widths, including the first strip. -/
theorem plateau {cA CA c₀ β lo hi : ℝ} (R : Regime a γ c C cA CA c₀ β lo hi τ)
    (i : ℕ) (hi : i ≤ n) (t : Icc 0 (time (a.L 0))) (z : Point)
    (hz : Transport.square z ≤
      (2 * (γ * physicalWidth (fun k => (d.stage k).frame x) a.δ t i))^2) :
    v.strip i (x,t) z = 1 := by
  exact (h.holds i hi t).1 z
    (hz.trans_eq (congrArg (fun r : ℝ => (2*r)^2) (d.radii R x i t).symm))

end Compared

/-- Fixed-point form of the lower bound needed in the contradiction.
The true gradients all use the same solution family and the same x. -/
theorem fixed_gradient (hr : Ready a c C)
    (h : ∀ y, Matches (d.outputs scale) y → ∀ n, d.Compared y n)
    (hx : Function.IsFixedPt ((d.outputs scale).selfmap hr) x) :
    ∀ n, c * Scales.H (a.L 0) n ≤ ‖gradient v x n‖ :=
  fun n => (h x ((d.outputs scale).fixed_data hr hx) n).growth

end Construction

set_option maxHeartbeats 1800000 in
/-- The simultaneous induction for every matched datum of the actual
recursive assignment. The threshold is uniform over all indices, solutions,
first stages and choices of the strip maps. -/
theorem realized_plateaux {α Cρ : ℝ} (hα : 0 < α) (h1 : α < 1)
    (hc : HeatCutoff.Cutoff ρ Cρ) (heven : ∀ t, ρ (-t) = ρ t)
    (hγ : 0 < γ) (hγ' : γ ≤ 1/16) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {CV d c C ζ Cw τ CA cA lo hi β c₀ : ℝ},
    C₀ ≤ CV → 0 < d → 1 ≤ C → 0 < ζ → 0 ≤ Cw →
    ∀ CN : ℝ, 0 < CA → 0 < τ → τ ≤ 1/2 →
      ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters}, a.L 0 = b → a.α = α → a.c = ζ →
    ∀ {N lam : ℝ}, 0 < N → N ≤ b ^ CN → d ≤ lam → a.δ = lam/N →
    ∀ (R : Regime a γ c C cA CA c₀ β lo hi τ) (_ : Ready a c C)
      {v : Family a.enlarge (time (a.L 0))}
      {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
      {f : ℝ} (z : FirstStage a v γ cA CA f τ) (hf : f ∈ Icc lo hi)
      (h : ∀ n (s : Stage (a := a) v ha hu hd c C τ n), Realized s γ c₀ β cA CA lo hi ρ CV Cw),
    let D := assemble R z hf h
    ∀ x, Matches (D.outputs R.scale) x → ∀ n, D.Compared x n := by
  obtain ⟨K,hK,hstep⟩ := ComparisonTests.successor hα h1 hc heven hγ hγ'
  refine ⟨K,hK,?_⟩
  intro CV d c C ζ Cw τ CA cA lo hi β c₀ hv hd' hC hζ hw CN hCA hτ hτ'
  filter_upwards [hstep (c := c) hv hd' hC hζ hw CN (PredictionRate.bound_nonneg hCA.le)
    hτ.le (show τ ≤ 1 by linarith)] with b hb
  intro a eb he ec N lam hN hN' hL hδ R hr v ha hu hd f z hf h D x hm
  subst b
  refine D.comparison_induction R.scale x hm ?_ ?_
  · have heq := (FirstPlateau.first_scalar v x ha hu hd R.initial (z.solution x)
      hm.1 R.large R.scale).1
    exact FirstPlateau.double_plateau v x R.initial (z.solution x)
      (D.stage 0).p (D.radius x) heq
  · intro n hold
    let p := h n (D.stage n)
    exact hb R.log R.pos he ec R.scales hN hN' hL hδ hr hm
      (fun i => (D.stage i).p) ha hu hd (Prediction.nonnegative _)
      (fun i => (D.stage i).bounds x) (fun i => D.ratio i x) (fun _ => rfl)
      n (fun i _ => D.radii R x i) hold p.packet.A p.packet.trace
      (Packet.cut R (D.stage n)) (p.packet.U x) rfl (p.packet.restrict x)
      (fun _ => rfl) (p.packet.transition R x).2.2
      p.exterior (p.strip x) (p.matrix x)

end Gsqg.Outer
