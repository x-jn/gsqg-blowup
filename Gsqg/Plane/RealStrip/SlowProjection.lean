module

public import Gsqg.SlowProjection
public import Gsqg.Plane.RealStrip.SlowSymmetry

@[expose] public section

/-!
# Compatibility of real slow equations at distinct jet orders
-/

noncomputable section
open Set MeasureTheory
namespace Gsqg.Plane.RealStrip.SlowProjection
open VerticalJet SlowStrip
open Gsqg.Plane.RealStrip.SlowSymmetry (Valid Represents Equation)
open SlowProfile (output)
open Weighted (Front)
export Gsqg.SlowProjection (project project_bound output_project value_project
  equation_project Symbol)

variable {p : Scales} {m n : ℕ} {ε : ℝ}

theorem valid_project (h : n ≤ m) {f : p.Fourier (domain ε) m} (hf : Valid f) :
    Valid (project h f) := by
  intro t x y hy
  rw [value_project h f t]
  exact hf t x y hy

section Compatibility

variable {B : Front} {G : Point → ℝ} {ν β : ℝ → ℝ} {Ψ : ℝ → Point → ℝ}
    {R : ℝ} {a : p.Flux (Jet (domain B.ε) n)} {f : p.Fourier (domain B.ε) m}
    {g : p.Fourier (domain B.ε) n}

/-- Compatibility uses the lower-order contraction only. No assumption
about commuting two solution operators is needed. -/
theorem consistent (he : B.ε ≤ 1/10) (h : n ≤ m) (hl : p.L ≤ p.c)
    (hs : a.Small R) (ha : Represents B G ν β Ψ a R)
    (hf : Valid f) (hf' : ‖f‖ ≤ R) (hf'' : Equation B G ν β Ψ f)
    (hg : Valid g) (hg' : ‖g‖ ≤ R) (hg'' : Equation B G ν β Ψ g) :
    project h f = g ∧ output f = output g := by
  have hb := (project_bound h f).trans hf'
  have hu := ha.evolves he hl (valid_project h hf) hb (equation_project h hf'')
  have heq := (a.solve hs).unique ⟨hb,hu⟩ ⟨hg',ha.evolves he hl hg hg' hg''⟩
  exact ⟨heq,(output_project h f).symm.trans (congrArg output heq)⟩

end Compatibility
end Gsqg.Plane.RealStrip.SlowProjection
