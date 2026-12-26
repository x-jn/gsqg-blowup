module

public import Gsqg.Plane.RealStrip.LateSourceParts

@[expose] public section

/-! # One cutoff estimate for all real corrections at the given scale -/

noncomputable section
open Set Filter
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateSourceTransport
open Weighted (Front)
open LateSpace (Params J)
open Correction (Space)
open StripTimes (q epsilon nextScale)
open Gsqg.SourceCutoffPrice (Matching fundamental)
open EvolutionPhysical (Slab)
open Gsqg.Plane.RealStrip.LateSourceParts (discrepancy)
open Gsqg.LateSourceAggregate (Residual Remainder)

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

end Gsqg.Plane.RealStrip.LateSourceTransport
