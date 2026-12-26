module

public import Gsqg.Plane.RealStrip.GeneralEarlyModes
public import Gsqg.Plane.RealStrip.ExteriorFields
public import Gsqg.Plane.RealStrip.ComparisonProfiles
public import Gsqg.Plane.RealStrip.LateSpectralLimit

@[expose] public section

/-!
# Selection on the entire admissible space of the general strip

Each physical datum has its own initial rescaled time. We solve on
that actual interval. The stability conclusion compares constant
extensions to the common interval in the integrated sup norm.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralSolved

open Set Filter MeasureTheory
open Weighted (Front)
open Gsqg.EarlySpectral (Primed)
open Mixed (mixed)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves params graph spectrum)
open Gsqg.Plane.RealStrip.ComparisonProfiles (Late)
open TimeChange (freq transverse)
open ComparisonLateOn (Λ)
open Gsqg.Plane.RealStrip.GeneralExterior (potential)
open scoped Topology

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {s : Params} {lo hi f U D V N : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {b : Clock s lo hi f} {w : Waves F he b U D V N}
  {ha : 0 < s.α} {hu : s.α < 1} {hf : CriticalBand.Thin s.α F}
  {R Z₀ C' A lo' B : ℝ} {n₆ n₇ : ℕ}
  {r : Gsqg.LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇}

abbrev Forcing (r : Gsqg.LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) :=
  ∀ x : Datum s, LateSpectralLimit.Data r (w.trace x)

namespace Forcing
variable (E : Forcing r w)

def solution : GeneralWaves.Correction r w := fun x => (E x).solution

theorem bound (x : Datum s) :
    ‖E.solution x‖ ≤ LateContraction.ball s.Q :=
  (E x).equation.1

/-- The same selected source is used at every nonzero frequency, including
the cutoff scalar before applying the signed selector. -/
theorem fixed (x : Datum s) :
    ‖E.solution x‖ ≤ LateContraction.ball s.Q ∧
    Correction.Regular (params r w x) ((E x).f (E.solution x)) ∧
    Correction.rep (E.solution x) =ᵐ[mixed]
      (r.problem (w.trace x)).result ((E x).f (E.solution x)) :=
  ⟨E.bound x,(E x).strip.regular (E x).strip.solution,(E x).equation.2.1⟩

theorem unique (x : Datum s) (z : Correction.Space F (params r w x))
    (hz : ‖z‖ ≤ LateContraction.ball s.Q)
    (heq : Correction.rep z =ᵐ[mixed] (r.problem (w.trace x)).result ((E x).f z)) :
    z = E.solution x := by
  have h := Correction.fixed (r.scale (w.trace x)) (E x).estimates r.budget (E x).input r.small
  exact h.unique ⟨hz,heq⟩ ⟨E.bound x,(E.fixed x).2.2⟩

/-- Erasing the exterior paths keeps the entire linear selection,
including the initial slab and the frequency-dependent endpoint. -/
theorem fixed_base (x : Datum s) :
    let x₀ := ofSymmetric (x.base b.valid)
    let source := (E x₀).f (E.solution x₀)
    ‖E.solution x₀‖ ≤ LateContraction.ball s.Q ∧
    Correction.Regular (params r w x) source ∧
    Correction.rep (E.solution x₀) =ᵐ[mixed] (r.problem (w.trace x)).result source :=
  E.fixed (ofSymmetric (x.base b.valid))

theorem selected (x : Datum s) :
    ‖E.solution x‖ ≤ LateContraction.ball s.Q ∧
    ∃ source, Correction.Regular (params r w x) source ∧
      Correction.rep (E.solution x) =ᵐ[mixed] (r.problem (w.trace x)).result source :=
  ⟨E.bound x,(E x).f (E.solution x),(E.fixed x).2⟩

theorem data (x : Datum s) :
    LateTime.Data ha hu hf (w.trace x).data (StripLinearLow.tiny s.L)
      (E.solution x) ((E x).f (E.solution x)) :=
  (E x).equation.2.2

def Converges : Prop :=
  ∀ (x : Datum s) (u : ℕ → Datum s), Tendsto u atTop (𝓝 x) →
    LateSpectralLimit.Sources (p := params r w x)
      (a := LateSpectralLimit.starts (P := r) (w.trace) x) (LateSpectralLimit.datum E x) x u

theorem limit (h : E.Converges) :
    ∀ (u : ℕ → Datum s) x, Tendsto u atTop (𝓝 x) →
      Primed (spectrum w E.solution) x u :=
  (LateSpectralLimit.prepared_output E (fun _ _ => w.trace_limit) h).limit

def Evolves (Y : Datum s → LevelGraph.Point → ℝ) : Prop :=
  ∀ i, Late F s.T (b.joining i) s.α s.d
    (freq f s.T i.frame.g) (rate i) (transverse i.frame) (potential i) (graph w Y E.solution i)

end Forcing

end Gsqg.Plane.RealStrip.GeneralSolved
