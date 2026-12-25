module

public import Gsqg.LateQuadraticLimit
public import Gsqg.LateExteriorBounds
public import Gsqg.SourceCouplingPaid
public import Gsqg.SourceCouplingDomain
public import Gsqg.LateSynthesis

@[expose] public section

/-!
# Identifying the nonlinear potential of the assigned correction

The series in the mixed norm and the series in the coupling estimates
agree term by term. This comparison uses the representatives on the
original slab, without a smallness assumption on the variable correction.
-/

noncomputable section
namespace Gsqg.ComparisonForcingQuadratic

open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
open Weighted (Front both)
open GraphLinear (Data)
open GraphLinearJet (space)
open Mixed (mixed)
open SlowProjection (front)
open LateExteriorBounds (sample)
open LateSpace (Params Space)
open EarlySpectral (Scale)
open LateQuadraticLimit (Input backward backward_ae potential expression)
open SourceCouplingWindows (Background)
open SourceCouplingRealizes (quadratic)
open LateSymbolLimit (clock ratio)
open SourceCoupling (Q)
set_option synthInstance.maxHeartbeats 120000

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {F : Front} {p : Params} {P : Data (both F)} {α d f T Λ : ℝ}
  {W : WaveTrace.Strip T p.Q Λ f}
  {u e v : Input (Scale p.Q) F.ε}
  {D : Background p P}

def Reads (p : Params) (u : Input (Scale p.Q) F.ε)
    (a : Icc p.a 0 → ℝ → LateSpace.J F) :=
  ∀ t : Icc p.a 0, (fun k => sample p (backward (I := Scale p.Q) F u) k t) =ᵐ[mixed] a t

theorem Reads.ae {a : Icc p.a 0 → ℝ → LateSpace.J F}
    (h : Reads p u a) (t : Icc p.a 0) :
    ∀ᵐ k ∂mixed, front F 1 (a t k) = u k (p.clamp t) := by
  filter_upwards [h t,backward_ae (I := Scale p.Q) F u] with k hk hbk
  change backward (I := Scale p.Q) F u k (p.clamp t) = a t k at hk
  rw [← hk,hbk,LinearIsometryEquiv.apply_symm_apply]

theorem value (hα : P.α = α) (hc : P.c = HeatKernel.coefficient α)
    (hp : P.p = Weighted.p F) (hχ : P.χ = fun r => GevreyBump.ρ (r/d))
    (hscale : ∀ t : Icc p.a 0, D.l t = (clock W).val (p.clamp t))
    (t : Icc p.a 0) (v : space mixed (D.K t).L (both F))
    (ha : ∀ᵐ k ∂mixed, front F 1 (v.val k) = u k (p.clamp t))
    (x : ℝ) (y : both F) :
    Q (D.K t) v x y =
      potential F α (fun r => GevreyBump.ρ (r/d)) (clock W).val u x (p.clamp t) y := by
  rw [SourceCouplingDomain.expand_signed (D.K t) v
    (u := fun k => u k (p.clamp t)) ha x y hp]
  simp only [Background.K,SourceCoupling.atScale,hα,hc,hχ,hscale,potential]

def correction (z : Space F p) : Input (Scale p.Q) F.ε :=
  (LateSynthesis.integrable z).toL1 (LateSynthesis.U z)

theorem total (hu : Reads p u (fun t => (D.pair.x t).val))
    (he : Reads p e D.main) (hv : Reads p v D.tail)
    (z : Space F p) (t : Icc p.a 0) :
    ∀ᵐ k ∂mixed, front F 1
      ((D.pair.x t + D.pair.z t + (D.tangent z).z t).val k) =
        (u + e + v + correction z) k (p.clamp t) := by
  filter_upwards [hu.ae t,he.ae t,hv.ae t,D.tangent_ae z t,
    Lp.coeFn_add u e,Lp.coeFn_add (u+e) v,Lp.coeFn_add (u+e+v) (correction z),
    (LateSynthesis.integrable z).coeFn_toL1] with k h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  change correction z k = LateSynthesis.U z k at h₇
  simp only [Submodule.coe_add,Pi.add_apply,D.wave,h₃,map_add,h₀,h₁,h₂,h₆,h₅,h₄,h₇,
    add_apply,← LateSynthesis.row_clamp,LateSynthesis.row]
  simp only [add_assoc]

theorem identify (hα : P.α = α) (hc : P.c = HeatKernel.coefficient α)
    (hp : P.p = Weighted.p F) (hχ : P.χ = fun r => GevreyBump.ρ (r/d))
    (hscale : ∀ t : Icc p.a 0, D.l t = (clock W).val (p.clamp t))
    (hu : Reads p u (fun t => (D.pair.x t).val))
    (he : Reads p e D.main) (hv : Reads p v D.tail)
    {g : Input (Scale p.Q) F.ε} {frozen : LateSourceScale.Field F p}
    (hf : ∀ (t : Icc p.a 0) (x : ℝ) (y : both F),
      (ratio W (p.clamp t) : ℂ) *
        potential F α (fun _ => 1) (LateQuadraticLimit.frozen p.Q f) g x (p.clamp t) y =
      frozen t x y) :
    (fun (z : Space F p) (t : Icc p.a 0) x y =>
      expression F α d W (u + e + v + correction z) u g x (p.clamp t) y) =
      quadratic D frozen := by
  funext z t x y
  unfold quadratic expression
  rw [value hα hc hp hχ hscale t _ (total hu he hv z t),
    value hα hc hp hχ hscale t _ (hu.ae t),hf]

def finite (ha : 0 < α) (hu : α < 1) (F : Front) (he : F.ε ≤ 1/10)
    (d : ℝ) : Data (both F) :=
  { SourceCouplingPaid.base ha hu F he with
    χ := fun t => GevreyBump.ρ (t/d)
    cutoff := SourceTuple.cut_measurable d GevreyBump.measurable
    bounded := fun _ => GevreyBump.abs_le _ }

open SourceCouplingInputs (Stage packet FieldPath)
open SourceQuadraticWindows (Physical)
open WaveAssembly (seed)
open StripWaveTail (coeff)
open StripWave (mu)
open SourceTailInitial (Paid)
open SourceCouplingPaid (Actual A frozen)
open SourceCouplingSlow (loss)
open LateSourcePhysical (Potential)

variable {ha : 0 < α} {hu : α < 1} {he : F.ε ≤ 1/10} {hd : 8 ≤ d}
  {K G lo c₀ U V C N l : ℝ} {n₆ n₇ : ℕ} {hl : 0 ≤ f}
  {g : WaveCone.Frozen F ha hu f (mu p.L) K G (WaveAssembly.pair F ha hu f)}
  {r : WaveHigh.Series F he ha hu f (mu p.L) hl (seed g 0)}
  {z : ℝ → SourceCouplingInputs.Slice F} {a : FieldPath F}
  {G₀ : Input (Scale p.Q) F.ε} {H : Potential F p}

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
        potential F α (fun _ => 1) (LateQuadraticLimit.frozen p.Q f) G₀ x (p.clamp t) y =
      frozen p W.κ r t x y)
    (hq : H.quadratic = fun z (t : Icc p.a 0) x y =>
      expression F α d W (u + e + v + correction z) u G₀ x (p.clamp t) y) :
    Potential.Quadratic p W.κ (A ha hu F he lo U V N) H := by
  let P := finite ha hu F he d
  apply h hL hf y P rfl rfl rfl rfl (hd := hd) rfl ht hx H
  apply hq.trans
  refine identify (P := P) (D := (packet hL y hx).background P) rfl rfl rfl rfl ?_ hs hm hv hfr
  intro t
  change W.κ t = W.κ (max W.start (p.clamp t).val)
  simp only [LateSpace.Params.clamp,min_eq_left t.property.2,max_eq_right t.property.1,
    ← hstart]

end Gsqg.ComparisonForcingQuadratic
