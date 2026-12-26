module

public import Gsqg.Plane.RealStrip.SourceShearMixed
public import Gsqg.Plane.RealStrip.LateSourceTransport.Profile

@[expose] public section

/-!
# Cancellation of the two physical shear potentials

At fixed matrix, reference shear and correction, the two linear terms
agree. Subtracting the two squares cancels the pure wave and pure
background terms before estimation.
-/

noncomputable section
open Set MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.SourceShearWindows

open Weighted (Front)
open LateSpace (Params)
open Correction (Space)
open StripLinearLow (tiny)
open LateContraction (ball)
open Gsqg.LateSourceTransport (trace)
open Gsqg.Plane.RealStrip.LateSourceTransport (full)
open Gsqg.LateSourceScale (Realizes)
open Gsqg.LateSourceAggregate (Price)

set_option maxRecDepth 5500
set_option maxHeartbeats 650000

variable {F : Front} {p : Params} {K C D N ε : ℝ}
  {e b : ℝ → ℝ} {u z Z : Profile F}

/-- The representative of the zero slow solution need only vanish
almost everywhere in the Lebesgue frequency variable. -/
theorem slowGraph_zero (F : Front) {m : ℕ} {p₀ : SlowStrip.Scales} (hm : 1 ≤ m)
    (τ : ℝ → p₀.I) : slowGraph (p₀ := p₀) F hm 0 τ = 0 := by
  funext t x
  unfold slowGraph StarProduct.synth
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero C(p₀.I,VerticalJet.Jet (VerticalJet.domain F.ε) m)
    1 (volume : Measure ℝ)] with k hk
  simp only [SlowStrip.Scales.Symbol.raw,hk,Pi.zero_apply,zero_apply,smul_zero,
    map_zero]

theorem full_sub_zero (B b : ℝ → ℝ) (u z Z : Profile F) (x : Space F p) :
    full B b u z Z x - full B b 0 z Z x = trace p (cross b u z Z x) := by
  rw [cross_trace]
  funext t X y
  simp only [full,trace,Pi.sub_apply,Pi.zero_apply,map_zero]
  ring

theorem mixed_full_price (h : Clocks p ε K e b) (i : Inputs p ε C D N u z Z)
    (hd : p.δ = tiny p.L) (hb : ∀ t ∈ Icc p.a 0, |b t| ≤ K)
    (x : Space F p) (hx : ‖x‖ ≤ ball p.Q) (lam B : ℝ → ℝ) :
    let r := mixedCost K C D N ε
    ∃ f, Realizes p f (full B b u z Z x - full B b 0 z Z x) ∧
      Price p lam f (2*(tiny p.L)⁻¹*r) (2*r) := by
  intro r
  rw [full_sub_zero,cross_trace]
  exact mixed_price h i hd hb x hx lam

/-- The uniform polynomial obtained in uniform_mixed can be used directly
before the source terms are added. -/
theorem mixed_full_bound (h : Clocks p ε K e b) (i : Inputs p ε C D N u z Z)
    (hd : p.δ = tiny p.L) (hb : ∀ t ∈ Icc p.a 0, |b t| ≤ K)
    (x : Space F p) (hx : ‖x‖ ≤ ball p.Q) (lam B : ℝ → ℝ) {r : ℝ}
    (hr : mixedCost K C D N ε ≤ r) :
    ∃ f, Realizes p f (full B b u z Z x - full B b 0 z Z x) ∧
      Price p lam f (2*(tiny p.L)⁻¹*r) (2*r) := by
  obtain ⟨f,hf,hp⟩ := mixed_full_price h i hd hb x hx lam B
  have ht : 0 < tiny p.L := Real.exp_pos _
  exact ⟨f,hf,hp.raise (mul_le_mul_of_nonneg_left hr (by positivity))
    (mul_le_mul_of_nonneg_left hr (by norm_num))⟩

end Gsqg.Plane.RealStrip.SourceShearWindows
