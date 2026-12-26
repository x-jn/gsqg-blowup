module

public import Gsqg.ComparisonForcingQuadratic
public import Gsqg.Plane.RealStrip.SourceCouplingPaid
public import Gsqg.Plane.RealStrip.LateSourceLimit.Input

@[expose] public section

/-!
# The full quadratic potential on the real ball

The comparison of a single nonlinear form only uses its values
on the two bands. Reconstruct the real tangent direction first,
then use that comparison for both terms of the finite difference.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.ComparisonForcingQuadratic

open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
open Weighted (Front both)
open GraphLinear (Data)
open Mixed (mixed)
open Gsqg.SlowProjection (front)
open LateSpace (Params)
open Correction (Space)
open Gsqg.EarlySpectral (Scale)
open Gsqg.LateQuadraticLimit (Input potential expression)
open Gsqg.SourceCouplingWindows (Background)
open Gsqg.Plane.RealStrip.SourceCouplingRealizes (quadratic)
open LateSymbolLimit (clock ratio)
open Gsqg.ComparisonForcingQuadratic (Reads value finite)
open Gsqg.Plane.RealStrip.SourceCouplingWindows.Background (tangent tangent_ae)
set_option synthInstance.maxHeartbeats 120000

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {F : Front} {p : Params} {P : Data (both F)} {α d f T Λ : ℝ}
  {W : WaveTrace.Strip T p.Q Λ f}
  {u e v : Input (Scale p.Q) F.ε}
  {D : Background p P}

abbrev correction (z : Space F p) : Input (Scale p.Q) F.ε :=
  RealStrip.LateSourceLimit.input z

theorem total (hu : Reads p u (fun t => (D.pair.x t).val))
    (he : Reads p e D.main) (hv : Reads p v D.tail)
    (z : Space F p) (t : Icc p.a 0) :
    ∀ᵐ k ∂mixed, front F 1
      ((D.pair.x t + D.pair.z t + (tangent D z).z t).val k) =
        (u + e + v + correction z) k (p.clamp t) := by
  filter_upwards [hu.ae t,he.ae t,hv.ae t,tangent_ae z D t,
    Lp.coeFn_add u e,Lp.coeFn_add (u+e) v,Lp.coeFn_add (u+e+v) (correction z),
    (RealStrip.LateSynthesis.integrable z).coeFn_toL1] with k h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  change correction z k = RealStrip.LateSynthesis.U z k at h₇
  simp only [Submodule.coe_add,Pi.add_apply,D.wave,h₃,map_add,h₀,h₁,h₂,h₆,h₅,h₄,h₇,
    add_apply,← RealStrip.LateSynthesis.row_clamp,RealStrip.LateSynthesis.row]
  simp only [add_assoc]

theorem identify (hα : P.α = α) (hc : P.c = HeatKernel.coefficient α)
    (hp : P.p = Weighted.p F) (hχ : P.χ = fun r => GevreyBump.ρ (r/d))
    (hscale : ∀ t : Icc p.a 0, D.l t = (clock W).val (p.clamp t))
    (hu : Reads p u (fun t => (D.pair.x t).val))
    (he : Reads p e D.main) (hv : Reads p v D.tail)
    {g : Input (Scale p.Q) F.ε} {frozen : Gsqg.LateSourceScale.Field F p}
    (hf : ∀ (t : Icc p.a 0) (x : ℝ) (y : both F),
      (ratio W (p.clamp t) : ℂ) *
        potential F α (fun _ => 1) (Gsqg.LateQuadraticLimit.frozen p.Q f) g x (p.clamp t) y =
      frozen t x y) :
    (fun (z : Space F p) (t : Icc p.a 0) x y =>
      expression F α d W (u + e + v + correction z) u g x (p.clamp t) y) =
      quadratic D frozen := by
  funext z t x y
  unfold quadratic expression
  rw [value hα hc hp hχ hscale t _ (total hu he hv z t),
    value hα hc hp hχ hscale t _ (hu.ae t),hf]

open Gsqg.SourceCouplingInputs (Stage packet FieldPath)
open Gsqg.SourceQuadraticWindows (Physical)
open WaveAssembly (seed)
open StripWaveTail (coeff)
open StripWave (mu)
open SourceTailInitial (Paid)
open Gsqg.SourceCouplingPaid (A frozen)
open Gsqg.Plane.RealStrip.SourceCouplingPaid (Actual)
open Gsqg.SourceCouplingSlow (loss)
open Gsqg.Plane.RealStrip.LateSourcePhysical (Potential)

variable {ha : 0 < α} {hu : α < 1} {he : F.ε ≤ 1/10} {hd : 8 ≤ d}
  {K G lo c₀ U V C N l : ℝ} {n₆ n₇ : ℕ} {hl : 0 ≤ f}
  {g : WaveCone.Frozen F ha hu f (mu p.L) K G (WaveAssembly.pair F ha hu f)}
  {r : WaveHigh.Series F he ha hu f (mu p.L) hl (seed g 0)}
  {z : ℝ → Gsqg.SourceCouplingInputs.Slice F} {a : FieldPath F}
  {G₀ : Input (Scale p.Q) F.ε} {H : Potential F p}

/-- Identify the two physical potentials before estimating either one. -/
theorem formula
    (hL : p.L = StripTimes.nextScale l)
    (hstart : p.a = W.start)
    (y : Physical p c₀ f Λ n₆ n₇ W.κ W.B)
    (hx : Stage p W.κ a z (coeff r) (seed g 1) f (loss lo) U V C N Λ l)
    (hs : Reads p u (fun t => a t))
    (hm : Reads p e (fun t => WaveVarying.modes z t))
    (hv : Reads p v (fun t => StripWaveAssembly.mode p.L f (coeff r) t))
    (hfr : ∀ (t : Icc p.a 0) (x : ℝ) (y : both F),
      (ratio W (p.clamp t) : ℂ) *
        potential F α (fun _ => 1) (Gsqg.LateQuadraticLimit.frozen p.Q f) G₀ x (p.clamp t) y =
      frozen p W.κ r t x y)
    (hq : H.quadratic = fun z (t : Icc p.a 0) x y =>
      expression F α d W (u + e + v + correction z) u G₀ x (p.clamp t) y) :
    H.quadratic = quadratic ((packet hL y hx).background (finite ha hu F he d))
      (frozen p W.κ r) := by
  let P := finite ha hu F he d
  apply hq.trans
  refine identify (P := P) (D := (packet hL y hx).background P) rfl rfl rfl rfl ?_ hs hm hv hfr
  intro t
  change W.κ t = W.κ (max W.start (p.clamp t).val)
  simp only [LateSpace.Params.clamp,min_eq_left t.property.2,max_eq_right t.property.1,
    ← hstart]

theorem paid (h : Actual ha hu F he lo c₀ U V N Λ n₆ n₇ l)
    (hL : p.L = StripTimes.nextScale l) (hf : f ∈ Icc lo U)
    (hstart : p.a = W.start)
    (y : Physical p c₀ f Λ n₆ n₇ W.κ W.B)
    (ht : Paid hd W.κ r p z)
    (hx : Stage p W.κ a z (coeff r) (seed g 1) f (loss lo) U V C N Λ l)
    (hs : Reads p u (fun t => a t))
    (hm : Reads p e (fun t => WaveVarying.modes z t))
    (hv : Reads p v (fun t => StripWaveAssembly.mode p.L f (coeff r) t))
    (hfr : ∀ (t : Icc p.a 0) (x : ℝ) (y : both F),
      (ratio W (p.clamp t) : ℂ) *
        potential F α (fun _ => 1) (Gsqg.LateQuadraticLimit.frozen p.Q f) G₀ x (p.clamp t) y =
      frozen p W.κ r t x y)
    (hq : H.quadratic = fun z (t : Icc p.a 0) x y =>
      expression F α d W (u + e + v + correction z) u G₀ x (p.clamp t) y) :
    Potential.Quadratic p W.κ (A ha hu F he lo U V N) H := by
  let P := finite ha hu F he d
  apply h hL hf y P rfl rfl rfl rfl (hd := hd) rfl ht hx H
  exact formula (r := r) (W := W) (H := H) (d := d) hL hstart y hx hs hm hv hfr hq

end Gsqg.Plane.RealStrip.ComparisonForcingQuadratic
