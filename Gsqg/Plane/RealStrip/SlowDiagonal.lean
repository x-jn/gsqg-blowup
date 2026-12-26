module

public import Gsqg.SlowDiagonal
public import Gsqg.Plane.RealStrip.SlowSymmetry

@[expose] public section

/-!
# Finite-cutoff expansion of the real slow trajectory

Only the reality of the synthesized slice enters the kernel expansion.
The diagonal series and all its norm estimates remain unchanged.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ENNReal
namespace Gsqg.Plane.RealStrip.SlowDiagonal
open SlowStrip SlowSynthesis
open Gsqg.Plane.RealStrip.SlowSymmetry (Valid)
open VerticalJet AnalyticGraph GraphIncrement StarProduct
open Gsqg.SlowDiagonal (slice synth_slice linear graph_slice signed_bound mass_slice diagonal_sum)

variable {ε : ℝ} {m : ℕ} {p : Scales}

theorem real_slice (hm : 1 ≤ m) {f : p.Fourier (domain ε) m}
    (h : Valid f) (t : p.I) : RealGraph volume (slice hm f t) := by
  intro x y hy
  rw [synth_slice]
  rw [LevelVelocity.domain_eq] at hy
  exact h t x y hy

section Cutoff

open Weighted (Front)
open GevreyBump (ρ)
open GraphFront (signed)
open KernelInfinity (coeff)
open KernelExpansion (slab row form)
open KernelAssembly (finitePrimitive)

variable (B : Front) (he : B.ε ≤ 1/10) {α d : ℝ} (ha : 0 < α) (h₁ : α < 1)
    (hd : 8 ≤ d) (hm : 1 ≤ m) {R : ℝ} {f : p.Fourier (domain B.ε) m}

include he ha h₁ hd in
theorem expansion (hs : p.L * R ≤ 1/32) (hf : ‖f‖ ≤ R) (hv : Valid f)
    (t : p.I) (x y : ℝ) (hy : y ∈ domain B.ε) :
    let g := slice hm f t
    let D := finitePrimitive ρ d α (coeff α)
    let H := KernelAssembly.physical volume D (signed B) (p.scale t) x y g
    let F := linear B hm α d f t x y
    let A := form volume α (coeff α) (fun r => ρ (r/d)) (signed B) (p.scale t) x y g
    Integrable H (slab (domain B.ε)) ∧ Integrable F ∧ Summable (fun j => ‖A j‖) ∧
      (∫ z, H z ∂slab (domain B.ε)) =
        (∫ z, row D (signed B) y z ∂slab (domain B.ε)) + (∫ k, F k) + ∑' j, A j := by
  obtain ⟨_,hq⟩ := signed_bound B
  exact KernelAssembly.nl_N0_finite ha h₁ (HeatKernel.coefficient_pos ha h₁).le
    GevreyBump.cutoff.plateau GevreyBump.measurable GevreyBump.abs_le
    GevreyBump.cutoff.support hd (GraphFront.smooth_signed B).continuous hq
    (SlowInternal.signed_support B) he (graph_slice hm f t)
    ((p.bar_pos _).le.trans (p.lower _ t.property))
    ((mass_slice hm f t).trans
      (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hf p.L_pos.le).trans hs)))
    (real_slice hm hv t) hy x

open SlowInternal (series)

variable (ν : C(p.I,ℝ))

include hd in
/-- Identify the pushed series with the nonlinear part of the actual
finite cutoff expansion. The two subtracted terms are the unperturbed
primitive and the full linear Fourier multiplier, respectively. -/
theorem physical (hs : p.L * R ≤ 1/32) (hf : ‖f‖ ≤ R) (hv : Valid f)
    (t : p.I) (x y : ℝ) (hy : y ∈ domain B.ε) :
    let g := slice hm f t
    let D := finitePrimitive ρ d α (coeff α)
    let H := KernelAssembly.physical volume D (signed B) (p.scale t) x y g
    let F := linear B hm α d f t x y
    Integrable H (slab (domain B.ε)) ∧ Integrable F ∧
      coord (domain B.ε) m 0 (synthesis 0 ((series B he ha h₁ d hm ν).sum f) t x) ⟨y,hy⟩ =
        (ν t : ℂ) * ((∫ z, H z ∂slab (domain B.ε)) -
          (∫ z, row D (signed B) y z ∂slab (domain B.ε)) - (∫ k, F k)) := by
  obtain ⟨hi,hF,hA,heq⟩ := expansion B he ha h₁ hd hm hs hf hv t x y hy
  refine ⟨hi,hF,?_⟩
  have h := diagonal_sum B he (d := d) ha h₁ hm ν hs hf t x ⟨y,hy⟩
  rw [h.unique (hA.of_norm.hasSum.mul_left (ν t : ℂ)),heq]
  ring

end Cutoff
end Gsqg.Plane.RealStrip.SlowDiagonal
