module

public import Gsqg.Plane.RealStrip.GeneralQuadraticSource
public import Gsqg.Plane.RealStrip.SourceCouplingMixed
public import Gsqg.Plane.RealStrip.LateSourceMixed

@[expose] public section

/-!
# The internal part of the source difference on a common clock

The comparison datum keeps the selected pair and the frozen tower.
Its slow input is zero for almost every mixed frequency simultaneously
at every time. Thus the frozen term cancels exactly, and the two
distinguished inputs of the mixed series are the slow density and
the full wave with the common correction.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralQuadratic

open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
open Weighted (Front both)
open VerticalJet (Jet)
open StripTimes (nextScale epsilon)
open Gsqg.ComparisonLateOn (Λ)
open Gsqg.ComparisonForcingQuadratic (finite)
open Gsqg.SourceCouplingInputs (Packet FieldPath Slice)
open Gsqg.SourceCouplingSlow (loss)
open Gsqg.SourceCouplingPaid (base frozen)
open Gsqg.SourceQuadraticWindows (Physical)
open Gsqg.Plane.RealStrip.SourceCouplingMixed (bare bare_eq inputs)
open Gsqg.Plane.RealStrip.LateSourceMixed (Piece)
open Correction (Space)
open LateContraction (ball)

set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

section Estimate

variable {α c₀ lo : ℝ}

/-- The scale threshold is independent of the datum and the horizontal cutoff. -/
def Mixed (ha : 0 < α) (hu : α < 1) (F : Front) (he : F.ε ≤ 1/10)
    (c₀ lo U V N : ℝ) (n₆ n₇ : ℕ) (C : ℝ) (n : ℕ) (l : ℝ) : Prop :=
  ∀ {p : LateSpace.Params}, p.L = nextScale l →
    ∀ {f : ℝ}, f ∈ Icc lo U → ∀ {lam shear : ℝ → ℝ},
    Physical p c₀ f (Λ α) n₆ n₇ lam shear →
    ∀ {u : FieldPath F} {v : ℝ → Slice F} {Z : ℕ → ℤ → Jet (both F) 2}
      (x : Packet p lam u v Z f (loss lo) U V N) (z : Space F p), ‖z‖ ≤ ball p.Q →
    ∀ (d : ℝ) (r : Gsqg.LateSourceScale.Field F p),
      let D := x.background (finite ha hu F he d)
      Piece p lam (RealStrip.SourceCouplingRealizes.quadratic D r z - bare D r z)
        (C * epsilon l ^ 3 * p.Q ^ n)

theorem uniform (ha : 0 < α) (hu : α < 1) (F : Front) (he : F.ε ≤ 1/10)
    (hc : 0 < c₀) (hlo : 0 < lo) (U V N : ℝ) (n₆ n₇ : ℕ) :
    ∃ C : ℝ, ∃ n : ℕ, 0 ≤ C ∧
      ∀ᶠ l : ℝ in atTop, Mixed ha hu F he c₀ lo U V N n₆ n₇ C n l := by
  obtain ⟨C,n,hC,h⟩ := RealStrip.SourceCouplingMixed.actual hc hlo n₆ n₇ (Λ α) U
    (base ha hu F he) (loss lo) U V N
  refine ⟨C,n,hC,?_⟩
  filter_upwards [h] with l hl
  intro p hp f hf lam shear hw u v Z x z hz d r
  exact hl hp hf hw (finite ha hu F he d) rfl rfl rfl rfl x z hz r

end Estimate

open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves params)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.Plane.RealStrip.GeneralForcingFamily (assigned)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields)
open Gsqg.Plane.RealStrip.GeneralExteriorIdentity (model path)
open Gsqg.Plane.RealStrip.GeneralCoupling (packet)
open Gsqg.Plane.RealStrip.GeneralScale (Data)

variable {s : Params} {lo f U D V N R Z C' K C : ℝ}
    {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {m n₆ n₇ k n : ℕ} {b : Clock s lo U f}
    {Y : Datum s → LevelGraph.Point → ℝ}
    (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
      lo s.c₁ s.CV s.CM n₆ n₇ k)
    (w : Waves F he b U D V N) (y : Family F m K b Y)
    (h : Fields s) (i : Datum s) (hd : 8 ≤ s.d)

abbrev background (i : Datum s) :=
  (packet A.scale.toData w y i).background (finite b.valid.alpha b.valid.upper F he s.d)

abbrev subtraction (i : Datum s) :=
  frozen (params A.scale.prepared w i) (w.trace i).κ w.tower

/-- The equality holds before removing the zero atom. -/
theorem assigned_formula :
    (RealStrip.LateSourceBridge.fields A.scale.prepared (w.trace i) hd (assigned w y h i)).quadratic =
      RealStrip.SourceCouplingRealizes.quadratic (background A w y i) (subtraction A w i) := by
  let r := A.scale.prepared
  let G := assigned w y h i
  obtain ⟨_,ht⟩ := RealStrip.GeneralCoupling.paid A.scale.toData w i
  refine RealStrip.ComparisonForcingQuadratic.formula (p := params r w i)
    (W := w.trace i) (u := G.slow) (e := G.ell) (v := G.tail)
    (G₀ := Gsqg.LateSourceLimit.frozenGraph G)
    (H := RealStrip.LateSourceBridge.fields r (w.trace i) hd G) (d := s.d) (r := w.tower)
    (ha := b.valid.alpha) (hu := b.valid.upper) (he := he) rfl rfl
    (Gsqg.LateClock.physical r (w.trace i)) (RealStrip.GeneralCoupling.stage A.scale.toData w y i)
    (slow_coeff r w y i) (leading_coeff r w i) (tail_coeff r w i) ?_ rfl
  intro t
  exact RealStrip.GeneralFrozenGraph.frozen_eq r w y (path b (model h).smooth)
    (path b (model h)) i t (ht.1.inf t t.property)

variable (z : Space F (params A.scale.prepared w i))

/-- Both fields live on the same clock, including at the joining time. -/
abbrev internalDifference : Gsqg.LateSourceScale.Field F (params A.scale.prepared w i) :=
  let j := ofSymmetric (i.base b.valid)
  let q₀ : Gsqg.LateSourceScale.Field F (params A.scale.prepared w i) :=
    (RealStrip.LateSourceBridge.fields A.scale.prepared (w.trace j) hd (assigned w y h j)).quadratic z
  (RealStrip.LateSourceBridge.fields A.scale.prepared (w.trace i) hd (assigned w y h i)).quadratic z - q₀

/-- After erasing both exteriors the actual slow graph disappears.
The same physical wave and correction remain. -/
theorem comparison_bare :
    internalDifference A w y h i hd z =
    RealStrip.SourceCouplingRealizes.quadratic (background A w y i) (subtraction A w i) z -
      bare (background A w y i) (subtraction A w i) z := by
  let j := ofSymmetric (i.base b.valid)
  unfold internalDifference
  dsimp only
  rw [assigned_formula A w y h i hd, assigned_formula A w y h j hd]
  exact congrArg (fun t : Gsqg.LateSourceScale.Field F (params A.scale.prepared w i) =>
    RealStrip.SourceCouplingRealizes.quadratic (background A w y i) (subtraction A w i) z - t)
    (bare_eq (packet A.scale.toData w y i) (packet A.scale.toData w y j)
      (y.slow_base i b.valid) (finite b.valid.alpha b.valid.upper F he s.d)
      (subtraction A w i) z).symm

/-- The three terms Q(b+F) - Q(b) - Q(F) in the internal difference. -/
theorem comparison :
    internalDifference A w y h i hd z =
    RealStrip.SourceQuadraticMixed.cross (inputs (background A w y i) z) :=
  (comparison_bare A w y h i hd z).trans
    (RealStrip.SourceCouplingMixed.difference (background A w y i) (subtraction A w i) z)

/-- The time-uniform price of the internal difference at the same
correction has the full factor ε³ before the second weight is paid. -/
theorem compare (hMix : Mixed b.valid.alpha b.valid.upper F he s.c₀ lo U V N n₆ n₇ C n s.l)
    (z : Space F (params A.scale.prepared w i)) (hz : ‖z‖ ≤ ball s.Q) :
    Piece (params A.scale.prepared w i) (w.trace i).κ (internalDifference A w y h i hd z)
      (C * epsilon s.l ^ 3 * s.Q ^ n) := by
  rw [comparison_bare A w y h i hd z]
  exact hMix rfl A.scale.frequency (Gsqg.LateClock.physical A.scale.prepared (w.trace i))
    (packet A.scale.toData w y i) z hz s.d (subtraction A w i)

end Gsqg.Plane.RealStrip.GeneralQuadratic
