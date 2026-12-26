module

public import Gsqg.SlowResponse
public import Gsqg.Plane.RealStrip.SlowSymmetry

@[expose] public section

/-!
# The slow physical response on the full real subspace

The primitive of the linear term uses the original finite-cutoff symbol.
The nonlinear identity is applied at every real graph in the small ball.
-/

noncomputable section
open Set Filter MeasureTheory
namespace Gsqg.Plane.RealStrip.SlowResponse
open VerticalJet SlowStrip SlowSynthesis
open SlowLinear (LinearPart)
open Gsqg.SlowResponse (identify response_eq primitive)
export Gsqg.SlowResponse (term nonlinear)

variable {p : Scales} {m : ℕ} {α C r : ℝ}
section RealGraph
open Weighted (Front)
open GraphIncrement (profile)
open Gsqg.Plane.RealStrip.SlowSymmetry (Valid Represents)
open SlowProfile (output)
open LevelGraph (graphOp bracket)
open GevreyBump (ρ)
open LevelVelocity (Gd)
open KernelInfinity (coeff)

variable {B : Front} {d R : ℝ} {ν β : ℝ → ℝ} {Ψ : ℝ → Point → ℝ}
    {a : LinearPart p (Jet (domain B.ε) m) α C}
    {P : p.Fourier (domain B.ε) m →L[ℝ] p.Fourier (domain B.ε) m}
    {Q : SlowStrip.Series (p.Fourier (domain B.ε) m)}
    {g : p.Fourier (domain B.ε) m}

theorem represents (hr : 0 < r) (hr₁ : r ≤ 1) (h : p.L ≤ p.c)
    {v b : C(p.I,ℝ)} (hs : Gsqg.SlowProjection.Symbol B d v b a)
    (hv : ∀ t : p.I, v t = ν t) (hb : ∀ t : p.I, b t = β t)
    (hn : ∀ f : p.Fourier (domain B.ε) m, Valid f → ‖f‖ ≤ R →
      ∀ t : p.I, ∀ y : domain B.ε, ∀ x : ℝ,
      Integrable (term B α d f t y x) ∧
      coord (domain B.ε) m 0 (synthesis 0 (P f + Q.sum f) t x) y =
        nonlinear B α d ν β Ψ f t y x)
    (hg : ∀ t : p.I, ∀ y : domain B.ε, ∀ x : ℝ,
      HasDerivAt (fun z => (Ψ t (z/p.scale t,y) : ℂ))
        ((p.scale t : ℂ)⁻¹ * coord (domain B.ε) m 0 (synthesis 0 g t x) y) x) :
    Represents B (Gd ρ α d) ν β Ψ (a.flux hr hr₁ P Q g) R := by
  intro f hf hR t x y hy
  let z : domain B.ε := ⟨y,Gsqg.SlowSymmetry.mem hy⟩
  have hi := identify f t z hs (fun s => (hn f hf hR t z s).1)
  let K : ℂ := (ν t : ℂ) * graphOp (Gd ρ α d) (Weighted.p B) p.scale 0 t 0 z -
    (β t : ℂ) / 2 * (z:ℂ)^2
  unfold Gsqg.SlowSymmetry.response profile
  rw [Compactness.rep_of_mem _ (Gsqg.SlowSymmetry.mem hy)]
  refine response_eq a hr hr₁ P Q g (coordCLM (domain B.ε) m 0 z) f t h
    (fun s => (hi s).1) (D := bracket (Gd ρ α d) (Weighted.p B) p.scale
      (output f) (ν t) (β t) (Ψ t) t z) (c := K) ?_ x (hg t z x)
  intro s
  have hval : coord (domain B.ε) m 0 (synthesis 0 f t s) z = (output f ((t,s),z) : ℂ) :=
    (Gsqg.SlowSymmetry.value_mem f _ _ (y := z.val) hy).symm.trans (hf.eq t s hy)
  rw [primitive,(hi s).2,hv,hb,coordCLM_apply,coordCLM_apply,hval,(hn f hf hR t z s).2]
  simp only [K,nonlinear,bracket,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  ring

end RealGraph


end Gsqg.Plane.RealStrip.SlowResponse
