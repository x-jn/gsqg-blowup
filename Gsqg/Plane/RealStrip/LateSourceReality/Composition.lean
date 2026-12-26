module

public import Gsqg.Plane.RealStrip.LateLinearPotential
public import Gsqg.Plane.RealStrip.LateSourceReality.Exterior
public import Gsqg.LateShearLimit

@[expose] public section

/-!
# Reality of the graph shifts in the late potential

The same mixed-frequency representative enters the shear and both
compositions. Its value at a real label is real on each closed face.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateSourceReality

open Weighted (Front both)
open LateSpace (J)
open Gsqg.Plane.RealStrip.LateLinearPotential (Paired)
open LateExteriorLimit (eval)
open VerticalJet (coordCLM)
open StarProduct (synth)
open Mixed (mixed)

set_option maxHeartbeats 750000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 150000

variable {F : Front} {I : Set ℝ} [CompactSpace I]
  {u v : LateSymbolLimit.Space I (J F)}

theorem paired_eval (hu : Paired u) (x : ℝ) (t : I) (y : both F) :
    conj (eval x t y u) = eval x t y u := by
  let b (k : ℝ) := u k t
  have hb : Integrable b mixed :=
    (ContinuousMap.evalCLM ℂ (M := J F) t).integrable_comp (L1.integrable_coeFn u)
  have he : eval x t y u = coordCLM _ 1 0 y (synth mixed b x) := by
    rw [LateExteriorLimit.eval_eq]
    unfold CompositionFirst.part
    rw [StarProduct.synth_map _ hb]
    rfl
  rw [he]
  exact RealStrip.LateLinearPotential.synthesized hb (hu.mono fun _ h => h t) x y

theorem shear (B b : C(I,ℝ)) {w z : LateSymbolLimit.Space I (J F)}
    (hu : Paired u) (hv : Paired v) (hw : Paired w) (hz : Paired z)
    (x : ℝ) (s : I) (y : both F) :
    let A := LateShearLimit.joinedValue B b u v w z
    conj (A x s y) = A x s y := by
  intro A
  unfold A LateShearLimit.joinedValue
  simp only [map_add,map_sub,map_mul,map_div₀,map_pow,map_ofNat,Complex.conj_ofReal,
    paired_eval hu x s y,paired_eval hv x s y,paired_eval hz x s y,paired_eval hw x s y]

theorem on_graph (he : F.ε ≤ 1/10) {P : LateExteriorLimit.Path I}
    (hp : RealPath P) (hu : Paired u) (hs : ‖u‖ ≤ 1/32)
    (x : ℝ) (t : I) (y : both F) :
    let A := fun (x : ℝ) (y : both F) => (P.field t).value mixed x ((y:ℂ) + eval x t y u)
    conj (A x y) = A x y := by
  intro A
  let z := y.val + (eval x t y u).re
  have hv : (y:ℂ) + eval x t y u = (z:ℂ) := by
    unfold z
    rw [Complex.ofReal_add,Complex.conj_eq_iff_re.mp (paired_eval hu x t y)]
  have h := LateExteriorLimit.shifted_mem he u hs x t y
  rw [hv] at h
  unfold A
  rw [hv]
  exact hp t x z h

theorem exterior (he : F.ε ≤ 1/10) {P R : LateExteriorLimit.Path I}
    (hp : RealPath P) (hr : RealPath R) (hu : Paired u) (hv : Paired v)
    (hs : ‖u‖ ≤ 1/32) (hb : ‖v‖ ≤ 1/32) (x : ℝ) (t : I) (y : both F) :
    let A := LateExteriorLimit.physical P R u v
    conj (A x t y) = A x t y := by
  intro A
  unfold A LateExteriorLimit.physical
  rw [map_sub]
  exact congrArg₂ (·-·) (on_graph he hr hu hs x t y) (on_graph he hp hv hb x t y)

end Gsqg.Plane.RealStrip.LateSourceReality
