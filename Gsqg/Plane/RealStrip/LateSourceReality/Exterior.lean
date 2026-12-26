module

public import Gsqg.LateExteriorSpectrum

@[expose] public section

/-!
# Reality of the two exterior paths

Only the real ordinates of the analytic discs are evaluated on a real
graph. The unsmoothed potential uses a real-valued density throughout.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate Gsqg.GraphFront Gsqg.CompositionCauchy
namespace Gsqg.Plane.RealStrip.LateSourceReality

open ExteriorJets (discs)
open LateExteriorSpectrum (Model)
open ExteriorSmooth (sharp)
open Mixed (mixed)

variable {I : Set ℝ} [CompactSpace I]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {α : ℝ} {D : Model X Y α}

def RealPath (P : LateExteriorLimit.Path I) : Prop :=
  ∀ (t : I) (x y : ℝ), (y:ℂ) ∈ discs →
    conj ((P.field t).value mixed x y) = (P.field t).value mixed x y

structure Balanced (D : Model X Y α) : Prop where
  smooth : ∀ w x (y : ℝ), conj (sharp D.N D.χ (D.U w) x y) = sharp D.N D.χ (D.U w) x y

theorem Balanced.background (hd : Balanced D) : Balanced D.smooth :=
  ⟨hd.smooth⟩

theorem Balanced.path [FirstCountableTopology X] [FirstCountableTopology Y] [Nonempty I]
    {a b c : ℝ} (hd : Balanced D) (τ : X × I → Y) (hτ : Continuous τ)
    (L : ClockCoefficients.Scale X I a b c) (u : X) :
    RealPath (D.path τ hτ L u) := by
  intro t x y hy
  rw [D.synthesis τ hτ L u t x hy]
  have hr := hd.smooth (u,τ (u,t)) (x/L.a (u,t)) y
  simp only [Complex.real_smul,map_mul,map_add,Complex.conj_ofReal,hr]

end Gsqg.Plane.RealStrip.LateSourceReality
