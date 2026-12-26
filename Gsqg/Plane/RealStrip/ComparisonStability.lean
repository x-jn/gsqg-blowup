module

public import Gsqg.Plane.RealStrip.EarlyGraph
public import Gsqg.Plane.RealStrip.ComparisonGeneral

@[expose] public section

/-!
# Common early and late bounds for the real family

The slow graph is restricted in time by restricting its derivatives.
No reflection property enters the background estimate or the late
gradient estimate.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.ComparisonStability

open Filter Set
open EarlyKernel (Domain)
open EarlyTensor (BddJet)
open Gsqg.ComparisonGeneral (Constants)
open Gsqg.Plane.RealStrip.ComparisonGeneral (Graph Scalar)
open scoped Topology ContDiff

set_option maxRecDepth 12000

variable {P : Weighted.Front} {α l : ℝ} {k : Constants} {m : ℕ}

structure Extra (P : Weighted.Front) (k : Constants) (α : ℝ) (m : ℕ) (l : ℝ) : Prop where
  order : 2 ≤ m
  nonneg : 0 ≤ l
  background : ∃ B : ℝ, ∀ {T : ℝ} {Y : LevelGraph.Point → ℝ} {lam ν χ r : ℝ → ℝ}
    {g : Point → Point} {V : Domain T → Point},
    Gsqg.Plane.RealStrip.EarlyGraph.Slow m P l k.Hs (Icc 0 T) Y lam ν χ r g V →
    BddJet m B (Gsqg.EarlyTrace.onTime (T := T) (LevelGraph.W (Weighted.p P) lam Y))
  late : ∀ {T τ d f : ℝ} {M : ℝ → MovingFrame.Mat} {F : MovingFrame.Frame T M} {ν : ℝ → ℝ}
      {Z : LevelGraph.Point → ℝ} {V : Velocity},
    0 < d → 0 < f → 0 < τ → τ < T → ContinuousOn M (Icc 0 T) →
    Graph P F τ α d f ν Z V → Scalar P F τ α d f (StripTimes.q l) ν Z V

theorem extra (P : Weighted.Front) (he : P.ε ≤ 1/10) (k : Constants)
    (hα : 0 < α) (h₁ : α < 1) (hm : 2 ≤ m) :
    ∀ᶠ l : ℝ in atTop, Extra P k α m l := by
  obtain ⟨B,_,hB⟩ := Gsqg.EarlyTrace.background_mixed P he (m+1) k.Hs k.slow
  filter_upwards [hB,ComparisonGeneral.graph P he,eventually_ge_atTop 0] with l hb hg hl
  refine ⟨hm,hl,⟨B,?_⟩,?_⟩
  · intro T Y lam ν χ r g V h
    have hs := hb h.sub Y lam h.slices h.size h.smooth.continuousOn
    exact EarlySmooth.restrict_order (Nat.le_succ _) hs.1
  · intro T τ d f M F ν Z V hd hf hτ hT hM h
    exact hg hα h₁ hd hf hτ hT hM h

/-- The slow graph is available through the final physical time.
Restrict it to the moving joining time without changing either of
the one-sided derivatives at that time. -/
theorem restrict_slow {T Hs : ℝ} {I : Set ℝ} {Y : LevelGraph.Point → ℝ}
    {lam ν χ r : ℝ → ℝ} {g : Point → Point} {V : Domain T → Point}
    (h : Gsqg.Plane.RealStrip.EarlyGraph.Slow m P l Hs I Y lam ν χ r g V) (hT : 0 < T) :
    Gsqg.Plane.RealStrip.EarlyGraph.Slow m P l Hs (Icc 0 T) Y lam ν χ r g V := by
  have hi := uniqueDiffOn_Icc hT
  have hs (J : Set ℝ) : LevelGraph.shape (Icc 0 T) J ⊆ LevelGraph.shape I J :=
    fun _ hp => ⟨⟨h.sub hp.1.1,hp.1.2⟩,hp.2⟩
  have hu := h.admissible
  have ha : LevelGraph.Admissible P.ε (Icc 0 T) (Weighted.p P) Y := by
    refine ⟨hu.positive,hu.narrow,hu.density,hu.odd,hu.support,hu.smooth.mono (hs _),
      fun z hz => hu.small _ (hs _ hz),?_⟩
    intro z hz
    rw [fderivWithin_subset (hs _) (LevelGraph.unique_shape hi
      (LevelGraph.unique_bands hu.positive) _ hz)
      (hu.smooth.differentiableOn one_ne_zero _ (hs _ hz))]
    exact hu.slope z (hs _ hz)
  have hs' : LevelGraph.cylinder (Icc 0 T) ⊆ LevelGraph.cylinder I := hs univ
  have hw := h.smooth.mono hs'
  refine ⟨Subset.rfl,hi,ha,h.initial,h.slices,h.size,hw,?_⟩
  intro t x
  have heq := h.equation t x
  dsimp only at heq ⊢
  rw [LevelVelocity.transport_differential h.smooth h.regular (h.sub t.property)] at heq
  rw [LevelVelocity.transport_differential hw hi t.property,
    fderivWithin_subset hs' (LevelGraph.unique_cylinder hi ((t,x.1),x.2) ⟨⟨t.property,trivial⟩,trivial⟩)
      (h.smooth.differentiableOn one_ne_zero _ ⟨⟨h.sub t.property,trivial⟩,trivial⟩)]
  exact heq

end Gsqg.Plane.RealStrip.ComparisonStability
