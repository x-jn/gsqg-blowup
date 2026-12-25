module

public import Gsqg.ComparisonExterior
public import Gsqg.ComparisonClock
public import Gsqg.EarlyLate

@[expose] public section

/-!
# Stability of the joined profiles in the assigned family

Use the order chosen before any input datum. The same finite-order
threshold controls the background jets, the two early exterior cutoffs,
and the first derivatives of the selected scalar in the late window.
The bounds for early transport therefore hold for a whole converging
sequence and for its limit.
-/

noncomputable section
namespace Gsqg.ComparisonStability

open Filter Set Real Scales ComparisonScales ComparisonAssembly
open StripSpace StripSource ComparisonExterior
open EarlyKernel (Domain)
open EarlyTensor (BddJet)
open ComparisonGeneral (Graph Scalar Constants scalar)
open scoped Topology ContDiff

set_option maxRecDepth 12000

variable {P : Weighted.Front} {α l : ℝ} {k : Constants} {m : ℕ}

structure Extra (P : Weighted.Front) (k : Constants) (α : ℝ) (m : ℕ) (l : ℝ) : Prop where
  order : 2 ≤ m
  nonneg : 0 ≤ l
  background : ∃ B : ℝ, ∀ {T : ℝ} {Y : LevelGraph.Point → ℝ} {lam ν χ r : ℝ → ℝ}
    {g : Point → Point} {V : Domain T → Point},
    EarlyGraph.Slow m P l k.Hs (Icc 0 T) Y lam ν χ r g V →
    BddJet m B (EarlyTrace.onTime (T := T) (LevelGraph.W (Weighted.p P) lam Y))
  bands : ∀ {T : ℝ} (V F : Domain T → Point),
    EarlyGraph.BandField m (EarlyGraph.coarse α l k.coarse k.loss) V →
    EarlyGraph.BandField m (EarlyGraph.rough α l k.rough k.c₁) F →
    BddJet m (StripTimes.epsilon l)
      (EarlyFinal.cut EarlyGraph.cutoff V + EarlyFinal.cut EarlyGraph.cutoff F)
  late : ∀ {T τ d f : ℝ} {M : ℝ → MovingFrame.Mat} {F : MovingFrame.Frame T M} {ν : ℝ → ℝ}
      {Z : LevelGraph.Point → ℝ} {V : Velocity},
    0 < d → 0 < f → 0 < τ → τ < T → ContinuousOn M (Icc 0 T) →
    Graph P F τ α d f ν Z V → Scalar P F τ α d f (StripTimes.q l) ν Z V

theorem extra (P : Weighted.Front) (he : P.ε ≤ 1/10) (k : Constants)
    (hα : 0 < α) (h₁ : α < 1) (hm : 2 ≤ m) :
    ∀ᶠ l : ℝ in atTop, Extra P k α m l := by
  have hc₁ : 0 < k.c₁ := by linarith [k.rate,k.perturbation]
  obtain ⟨B,_,hB⟩ := EarlyTrace.background_mixed P he (m+1) k.Hs k.slow
  obtain ⟨_,_,hV⟩ := EarlyGraph.of_bands m hα hc₁ k.coarse_nonneg k.loss k.rough_nonneg
  filter_upwards [hB,hV,ComparisonGeneral.graph P he,eventually_ge_atTop 0] with l hb hv hg hl
  refine ⟨hm,hl,⟨B,?_⟩,fun V F hV hF => (hv V F hV hF).exterior,?_⟩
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
    (h : EarlyGraph.Slow m P l Hs I Y lam ν χ r g V) (hT : 0 < T) :
    EarlyGraph.Slow m P l Hs (Icc 0 T) Y lam ν χ r g V := by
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
  refine ⟨Subset.rfl,hi,ha,h.odd,h.initial,h.slices,h.size,hw,?_⟩
  intro t x
  have heq := h.equation t x
  dsimp only at heq ⊢
  rw [LevelVelocity.transport_differential h.smooth h.regular (h.sub t.property)] at heq
  rw [LevelVelocity.transport_differential hw hi t.property,
    fderivWithin_subset hs' (LevelGraph.unique_cylinder hi ((t,x.1),x.2) ⟨⟨t.property,trivial⟩,trivial⟩)
      (h.smooth.differentiableOn one_ne_zero _ ⟨⟨h.sub t.property,trivial⟩,trivial⟩)]
  exact heq

variable {a : Parameters} {b C CV Cw γ f S : ℝ} {j : ℕ}
  {N : a.space → ℝ → MovingFrame.Mat} {F : ∀ x, MovingFrame.Frame (b^40) (N x)}
  {G : AssignedExterior.Geometry F j C γ} {v : Family a (b^40)}
  {E : Exterior G v GevreyBump.ρ CV Cw} {u : Assignment v G}
  {t : a.space → ℝ} {Z Y : a.space → LevelGraph.Point → ℝ} {b₀ : a.space → ℝ → ℝ}
  {w : ∀ x, Domain (t x) → ℝ} {he : P.ε ≤ 1/10}

theorem smoothPart_eq (E : Exterior G v GevreyBump.ρ CV Cw)
    (ht : ∀ x, t x ∈ Icc 0 (b^40)) (x : a.space) :
    EarlyData.smoothPart (depth b Cw j) E.V ht x =
      ComparisonGeneral.restrict (t x) (V₀ E x) :=
  (funext (V₀_restrict E x (ht x).2)).symm

theorem roughPart_eq (u : Assignment v G)
    (ht : ∀ x, t x ∈ Icc 0 (b^40)) (x : a.space) :
    EarlyData.roughPart a.α u.src ht x =
      ComparisonGeneral.restrict (t x) (V₁ u x) :=
  (funext (V₁_restrict u x (ht x).2)).symm

structure Matched (P : Weighted.Front) (he : P.ε ≤ 1/10) (k : Constants) (m : ℕ)
    (E : Exterior G v GevreyBump.ρ CV Cw) (u : Assignment v G)
    (t : a.space → ℝ) (b₀ : a.space → ℝ → ℝ) (S f : ℝ)
    (Z Y : a.space → LevelGraph.Point → ℝ) (w : ∀ x, Domain (t x) → ℝ) : Prop where
  data : ∀ x, ComparisonGeneral.Data P k m E x (t x) S f (b₀ x)
    (Z x) (Y x) (V₀ E x) (V₁ u x)
  output : ∀ x, ComparisonGeneral.Output P he k m E x (t x) f
    (Z x) (Y x) (V₀ E x) (V₁ u x) (w x)

namespace Matched

variable (h : Matched P he k m E u t b₀ S f Z Y w)
include h

theorem time (x : a.space) : t x ∈ Icc 0 (b^40) :=
  ⟨(h.data x).join.start.le,(h.data x).join.stop.le⟩

theorem even (x : a.space) (s : Icc 0 (t x)) (z : Point) :
    w x (s,-z) = w x (s,z) := by
  have hh := (h.output x).comparison.profile.even s ⟨s.property.1,s.property.2.trans (h.time x).2⟩ z
  rw [ComparisonResidual.joined_before] at hh
  exact hh


theorem solved (hx : Extra P k a.α m (Scales.L b j)) :
    ∃ B, EarlyData.Solved m (Scales.L b j) k.c B k.K (depth b Cw j) (H b (j+1)) f
      GevreyBump.ρ F E.V u.src h.time w := by
  obtain ⟨B,hB⟩ := hx.background
  refine ⟨B,hx.order,hx.nonneg,k.perturbation,fun x => (h.data x).join.early,?_,?_,h.even⟩
  · intro x
    dsimp only [EarlyData.state]
    rw [smoothPart_eq,roughPart_eq]
    exact hx.bands _ _ (h.data x).analytic (h.data x).rough
  · intro x
    rw [smoothPart_eq,roughPart_eq]
    exact ⟨_,_,hB (h.data x).slow,(h.output x).early⟩

theorem graphs (hx : Extra P k a.α m (Scales.L b j))
    (hd : 0 < cutoffLength a.α b Cw j) (hf : 0 < f) :
    EarlyLate.Graphs (τ := t) P F (depth b Cw j) (H b (j+1)) f (Q b (j+1)) E.V
      u.src Z w (fun x => V₀ E x + V₁ u x) := by
  refine ⟨fun x => ⟨(h.data x).join.start,(h.data x).join.stop⟩,
    ComparisonGeneral.matrix_cont G,hf,(Q_pos b (j+1)).le,?_,?_,?_⟩
  · intro x
    exact hx.late hd hf (h.data x).join.start (h.data x).join.stop
      (ComparisonGeneral.matrix_cont G x) (h.data x).graph
  · intro x
    exact ComparisonResidual.terminal (h.data x).join.start (h.output x).early
  · intro x r z
    rw [Pi.add_apply,Pi.add_apply,V₀_at,V₁_at,smul_add]
    rfl

end Matched



end Gsqg.ComparisonStability
