module

public import Gsqg.SourceCouplingInputs
public import Gsqg.Plane.RealStrip.SourceCouplingPrice
public import Gsqg.Plane.RealStrip.LateSourceParts

@[expose] public section

/-!
# Common wave packet for the three real-strip source terms

The slow graph and both wave components use the original packet.
Its quadratic base is the same sum of these three inputs.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.SourceCouplingInputs

open Weighted (Front both)
open VerticalJet (Jet)
open GraphLinear (Data)
open Mixed (mixed)
open LateSpace (Params)
open Correction (Space)
open SourceCoupling (Represents)
open Gsqg.Plane.RealStrip.SourceCouplingWindows (direction)
open Gsqg.Plane.RealStrip.SourceCouplingWindows.Background (tangent)
open Gsqg.SourceQuadraticWindows (Physical)
open StripTimes (nextScale)
open Gsqg.LateSourceAggregate (Leading Remainder Residual)
open Gsqg.SourceCouplingWindows.Background.Both (MixedPath rhs)
open Gsqg.SourceCouplingPrice (Rates bound)
open Gsqg.Plane.RealStrip.SourceQuadraticWindows (Coeff source residual)
open LateContraction (ball)

export Gsqg.SourceCouplingInputs
  (Slice FieldPath Regular Envelope Stage mainSize tailSize size Packet packet)

set_option maxHeartbeats 550000
set_option maxRecDepth 5000

variable {F : Front} {c₀ : ℝ}

/-- All three source terms on the same physical slab. The slowly
varying and wave coefficients in the packet are the original inputs. -/
theorem actual {lo : ℝ} (hc : 0 < c₀) (hlo : 0 < lo) (n₆ n₇ : ℕ) (Λ B : ℝ)
    (P₀ : Data (both F)) (hp : P₀.p = Weighted.p F) (M U V N : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {p : Params}, ∀ hL : p.L = nextScale l,
      ∀ {f : ℝ}, f ∈ Icc lo B → ∀ {lam shear : ℝ → ℝ},
      ∀ y : Physical p c₀ f Λ n₆ n₇ lam shear,
      ∀ (P : Data (both F)), P.α = P₀.α → P.c = P₀.c → P.ε = P₀.ε → P.p = P₀.p →
      ∀ {u : FieldPath F} {z : ℝ → Slice F} {Z : ℕ → ℤ → Jet (both F) 2}
        {v : Slice F} {C : ℝ} (h : Stage p lam u z Z v f M U V C N Λ l),
        let e := packet hL y h
        let d := e.background P
        (∃ b, MixedPath d b ∧ Residual p lam (rhs b)) ∧
        (∀ g j : Space F p, ‖g‖ ≤ ball p.Q → ‖j‖ ≤ ball p.Q →
          ∃ b, Represents mixed (tangent d (g-j)).diff b ∧
            Leading p lam (rhs b) (2*bound P₀ (size M U V N)) ‖g-j‖ (direction (g-j))) ∧
        (∃ r : Rates p Λ (size M U V N) 0,
          ∀ g j : Space F p, ‖g‖ ≤ ball p.Q → ‖j‖ ≤ ball p.Q →
          ∃ b : Coeff F p, Represents mixed
            (residual y.slab P (e.quadratic P y.slab.join r) g j) b ∧
            Remainder p lam (source b) ‖g-j‖) := by
  let m := size M U V N
  have hl : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [hl.eventually (SourceCouplingPrice.rates hc n₆ n₇ Λ m 0),
    SourceCouplingPrice.actual hc n₆ n₇ Λ B P₀ hp m,
    LateSourceParts.uniform_quadratic hc n₆ n₇ Λ P₀ hlo B] with l hr hb hq
  intro p hL f hf lam shear y P hα hc' hε hP u z Z v C h e d
  have hj := y.slab.join
  have r := hr hL y
  obtain ⟨h₄,h₁⟩ := hb hL hf.2 y P hα hc' hε hP d (fun _ => rfl) (e.masses P hj)
  exact ⟨h₄,h₁,r,hq hL hf y P hα hc' hP (e.quadratic P hj r)⟩

end Gsqg.Plane.RealStrip.SourceCouplingInputs
