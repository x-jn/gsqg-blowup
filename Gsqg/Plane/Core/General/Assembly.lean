module

public import Gsqg.Plane.Core.General.Launch
public import Gsqg.Plane.Core.General.Step
public import Gsqg.Plane.Core.Choose
public import Gsqg.Plane.Core.General.Offset.Ratio
public import Gsqg.Plane.Core.General.Offset.Force
public import Gsqg.Plane.RealStrip.GeneralClock
public import Gsqg.Plane.RealStrip.GeneralEarly

/-!
# One ordinary planar strip with all moving-point samples

The physical scalar and the path of sampling points are kept separate.
The shifted initial datum, sampled derivative and applied force always
use the same displacement.
-/

@[expose] public section
noncomputable section

open Set Filter

namespace Gsqg.Plane.Core.General

open StripSpace (Parameters)
open OuterProfile (Schedule)
open Scales (L Q H)
open FirstScale (duration)
open RealStrip (sampleMatrix)

set_option maxHeartbeats 1100000
set_option maxRecDepth 16000

/-- Ordinary steps are required only on closed sets with the current
amplitude already assigned. -/
def Later (p : Plan) (a : Parameters) (K : ℝ) : Prop :=
  ∀ d : Scene p a, d.K = K → d.JointM →
    ∀ n (B : Set (Space p a)), IsClosed B → B.Nonempty → ∀ s : d.Stage n B,
      s.Matched → Nonempty s.Output

/-- The strip data used before restriction to a closed amplitude set. -/
structure Selected (p : Plan) (a : Parameters) (n : ℕ) where
  f : ℝ
  range : f ∈ Icc p.lo p.hi
  scale : Offset.Scale a.α p.τ p.c₀ p.β p.cA p.CA p.lo p.hi p.c p.C (L p.b n)
  W : RealStrip.Datum (p.params a n) → Path
  E : ℝ
  readout : RealStrip.Readout (p.params a n) E W
  force : ForceSmall (p.params a n) E 100
  q : RealStrip.Datum (p.params a n) → RealStrip.Offset p.T (L p.b n) → profiles a n
  value : ∀ z : Point, Continuous fun x : RealStrip.Datum (p.params a n) × RealStrip.Offset p.T (L p.b n) =>
    StripSpace.value (q x.1 x.2).val z
  scalar : ∀ u : RealStrip.Datum (p.params a n), ∃ (V₀ V₁ : Velocity) (q₀ : Field) (m : ℕ) (D : ℕ → ℝ),
    RealStrip.GeneralEarly.Result u.frame a.α (p.Cw+6) (L p.b n) (H p.b n) p.γ (a.width n)
      (fun t => RealStrip.coord (u.p t) []) u.θ V₀ V₁ (W u) q₀ m D ∧
    ∀ h : RealStrip.Offset p.T (L p.b n),
      RealStrip.StripMollify.S3 (p.params a n).R (a.width n) (p.params a n).M m D
        (fun z => W u 0 (z + Compactness.rep h.val 0)) (StripSpace.value (q u h).val)
  strip : ∀ (u : RealStrip.Datum (p.params a n)) (h : RealStrip.Offset p.T (L p.b n)),
    Matrix.Strip p.T (Q p.b (n+1)) (L p.b (n+1))
      (duration p.c₀ f (L p.b (n+1))) p.β p.cA p.CA f p.τ
      (RealStrip.GeneralClock.rate u) (sampleMatrix a.α (p.params a n).d (W u) h)

/-- Uniform ordinary selection with a common compact storage space. -/
def OrdinaryStatement (α : ℝ) : Prop :=
  ∃ β cₐ Cₐ lₐ uₐ : ℝ, 0 ≤ β ∧ 0 < cₐ ∧ cₐ ≤ Cₐ ∧ 0 < lₐ ∧ lₐ ≤ uₐ ∧
  ∀ {cA CA lo hi c C τ γ CV Cw : ℝ}, cA ≤ cₐ → Cₐ ≤ CA → lo ≤ lₐ → uₐ ≤ hi →
    0 < cA → 0 < CA → 0 < lo → lo ≤ hi →
    0 < c → c ≤ 1 → 1 ≤ C → 0 < τ → 0 < γ → 1 ≤ CV → 2 ≤ Cw →
    ∃ (s : Schedule) (D : ℕ → ℝ), ∀ᶠ b : ℝ in atTop,
      let p := Plan.mk b τ γ c C cA CA lo hi β (((α*c/2)/2)/16) CV Cw
      let a := p.store α s D
      p.Ready a → ∀ n, Nonempty (Selected p a n)

end Gsqg.Plane.Core.General
