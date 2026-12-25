module

public import Gsqg.LateSourcePhysical
public import Gsqg.LateSourceSymmetry

@[expose] public section

/-!
# Physical identities for the shear and the linear waves

The fundamental shear mismatch belongs to r₁. The frozen tail and the
quadratic shear at zero belong to r₂. Differences of the full shear
give T₄ and T₅ evaluated on the same two physical graphs.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.LateSourceTransport
open Weighted (Front both)
open LateSourceScale
open LateSourcePhysical (Potential centered)
open LateSourceParts (joined shear_delivery)
open LateSourceAggregate (Cost)
open LateSpace (Params Space J)
open VerticalJet (coord coordCLM)
open LateContraction (ball)
open Mixed (mixed nonzero nonzero_apply)
open StarProduct (synth)
open SourceShearWindows (Whole Delivery row Profile resid diff graph)

set_option maxRecDepth 5500
set_option maxHeartbeats 680000

variable {F : Front} {p : Params} {lam e b B : ℝ → ℝ} {f g u z Z : Profile F}

def trace (p : Params) (f : Profile F) : LateSourceScale.Field F p :=
  fun t x y => coordCLM _ 1 0 y (f t x)

theorem realization {v j : Cost} (ht : -p.T ∈ Icc p.a 0) (hw : Whole p f g v j) :
    Realizes p (row g) (trace p f) := by
  have hi (t : Icc p.a 0) : Integrable (nonzero (g t)) mixed :=
    (hw.1 t t.property).1.indicator ((measurableSet_singleton (0:ℝ)).compl)
  refine ⟨?_,hi,?_⟩
  · refine LateSourceSymmetry.joint (p := p) (g := row g) ?_ ?_
    · intro t ht
      exact (hi ⟨t,ht⟩).aestronglyMeasurable
    filter_upwards [joined ht hw] with k hk
    by_cases he : k = 0
    · subst k
      have hzero : row g 0 = fun _ => 0 := funext fun t => Mixed.nonzero_zero (g t)
      rw [hzero]
      exact continuousOn_const
    exact hk he
  intro t x y
  change coordCLM _ 1 0 y (synth mixed (nonzero (g t)) x) -
    coordCLM _ 1 0 y (synth mixed (nonzero (g t)) 0) = _
  rw [← map_sub,centered (hw.1 t t.property).1,(hw.1 t t.property).2,map_sub]
  rfl

theorem physical (ht : -p.T ∈ Icc p.a 0) (hd : p.δ = StripLinearLow.tiny p.L)
    (h : Delivery p e b u z Z) (lam : ℝ → ℝ) :
    Initial p lam (trace p (resid F b u z Z)) ∧
    ∀ x y : Space F p, ‖x‖ ≤ ball p.Q → ‖y‖ ≤ ball p.Q →
      Change p lam (trace p (diff e b u z Z x y)) ‖x-y‖ := by
  obtain ⟨⟨_,_,_,h₀,h₁⟩,hD⟩ := shear_delivery hd h lam
  refine ⟨⟨_,realization ht h₀,h₁⟩,?_⟩
  intro x y hx hy
  obtain ⟨_,_,_,hf,hg⟩ := hD x y hx hy
  exact ⟨_,realization ht hf,hg⟩

def mismatch (p : Params) (e : ℝ → ℝ) (z : Profile F) : LateSourceScale.Field F p :=
  fun t x y => (e t : ℂ) * (y : ℂ) * trace p z t x y

def full (B b : ℝ → ℝ) (u z Z : Profile F) (a : Space F p) : LateSourceScale.Field F p :=
  fun t x y => (B t : ℂ) * (y : ℂ) * (trace p z t x y + trace p (graph a) t x y) -
    (b t : ℂ)/2 * (((y:ℂ) + (trace p u t x y + trace p z t x y + trace p Z t x y +
      trace p (graph a) t x y))^2 - ((y:ℂ) + trace p u t x y)^2)

theorem graph_zero : graph (0 : Space F p) = 0 := by
  simpa only [sub_self] using SourceShearWindows.graph_sub (0 : Space F p) 0

theorem axis (y : both F) :
    coord _ 1 0 (GraphFront.axis F 1) y = (y : ℂ) := rfl

theorem base (p : Params) (B b : ℝ → ℝ) (u z Z : Profile F) :
    full B b u z Z (0 : Space F p) =
      mismatch p (B-b) z + trace p (resid F b u z Z) := by
  funext t x y
  simp only [full,trace,mismatch,graph_zero,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,
    VerticalJet.coordCLM_apply,resid,SourceShear.residual_eq,axis,map_add,map_zero,
    add_apply,Complex.ofReal_sub]
  ring

theorem difference (B b : ℝ → ℝ) (u z Z : Profile F) (a c : Space F p) :
    full B b u z Z a - full B b u z Z c =
      trace p (diff (B-b) b u z Z a c) := by
  funext t x y
  have h := SourceShear.difference_eq (B-b) b (GraphFront.axis F 1) u (z+Z)
    (graph a) (graph c) t x y
  change full B b u z Z a t x y - full B b u z Z c t x y =
    coord _ 1 0 ((SourceShear.fourth (B-b) (GraphFront.axis F 1) (graph a-graph c) +
      SourceShear.fifth b u (z+Z) (graph a) (graph c) (graph a-graph c)) t x) y
  rw [h]
  simp only [full,trace,VerticalJet.coordCLM_apply,axis,Pi.add_apply,Pi.sub_apply,
    map_add,add_apply,Complex.ofReal_sub]
  ring

/-- Combine the varying symbols with the shear mismatch on the
fundamental wave in the first residual. -/
theorem transport {r₁ r₃ : LateSourceScale.Field F p}
    (P : Potential F p)
    (ht : -p.T ∈ Icc p.a 0) (hd : p.δ = StripLinearLow.tiny p.L)
    (h : Delivery p (B-b) b u z Z)
    (hlin : P.linear = r₁ + r₃) (hshear : P.shear = full B b u z Z)
    (h₁ : Initial p lam (r₁ + mismatch p (B-b) z)) (h₃ : Initial p lam r₃) :
    Potential.Transport p lam P := by
  obtain ⟨h₂,hD⟩ := physical ht hd h lam
  constructor
  · refine ⟨_,_,_,?_,h₁,h₂,h₃⟩
    rw [hlin,hshear,base]
    abel
  intro x y hx hy
  rw [hshear,difference]
  exact hD x y hx hy

section Scales
open StripTimes (q epsilon nextScale)
open FirstScale (duration)
open StripWave (amplitude)
open SourceShearWindows (Budget Numbers pairCost)
open SourceCutoffPrice (Matching fundamental)
open EvolutionPhysical (Slab)
open LateSourceParts (discrepancy)
open LateSourceAggregate (Residual Remainder)

def Shear (F : Front) (α C U lo c₀ V N : ℝ) (n₆ n₇ : ℕ) (l : ℝ) : Prop :=
  ∃ K H : ℝ,
    1 ≤ H ∧ Budget F (nextScale l) (q l) (epsilon l) K H (pairCost U V) N ∧
    ∀ f ∈ Icc lo U, 1 ≤ H*f ∧
      Numbers α C l f (duration c₀ f (nextScale l)) K
        (q l^n₆ * amplitude (nextScale l) f (-duration c₀ f (nextScale l))) n₇

theorem shear_atTop (F : Front) (α C U : ℝ) {lo c₀ V N : ℝ} (hlo : 0 < lo)
    (hc₀ : 0 < c₀) (hV : 0 ≤ V) (hN : 0 ≤ N) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop, Shear F α C U lo c₀ V N n₆ n₇ l :=
  SourceShearWindows.uniform F α C U hlo hc₀ hV hN n₆ n₇

def Cutoff {α : ℝ} (ha : 0 < α) (h1 : α < 1) (F : Front)
    (M U V lo : ℝ) (n : ℕ) (l : ℝ) : Prop :=
  ∃ hd : 8 ≤ SourceCutoff.length α M l,
      ∀ {p : Params} {f Λ C : ℝ} {lam B Bhat : ℝ → ℝ}, Matching p l f →
      p.n₇ = n → Slab p.a p.T p.Q Λ f lam B →
      (∀ s ∈ Icc p.a 0, |Bhat s - B s| ≤ epsilon l ^ 2) →
      ContinuousOn Bhat (Icc p.a 0) →
      ∀ {x v : J F} {X : ℝ → Weighted.Pair F} {z : ℝ → J F},
      WaveVarying.Graph F ha h1 C (q l) (nextScale l) p.T p.a f lam B x v X z →
      C + 1/5 ≤ p.n₆ → lo ≤ f → f ≤ U → ‖v‖ ≤ V →
      Residual p lam (fundamental ha h1 hd lam B Bhat z) ∧
      ∀ u y : Space F p, Remainder p lam
        (discrepancy ha h1 hd lam u - discrepancy ha h1 hd lam y) ‖u-y‖

theorem cutoff_atTop {α lo : ℝ} (ha : 0 < α) (h1 : α < 1)
    (F : Front) (M U V : ℝ) (hlo : 0 < lo) (n : ℕ) :
    ∀ᶠ l : ℝ in atTop, Cutoff ha h1 F M U V lo n l :=
  LateSourceParts.uniform_cutoff ha h1 F M U V hlo n

end Scales
end Gsqg.LateSourceTransport
