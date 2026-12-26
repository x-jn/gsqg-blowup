module

public import Gsqg.LateSourceBridge
public import Gsqg.LateSourceReality
public import Gsqg.Plane.RealStrip.LateSourceLimit.Input

@[expose] public section

/-!
# Restricting the real forcing to the odd subspace

The correction spaces choose representatives independently. Their Fourier
paths agree almost everywhere for the mixed measure, including its atoms.
The regular source therefore uses the very same element of the common
spectrum. Only the pointwise cutoff term needs a change of representative.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.GeneralSymmetryZero

open Weighted (Front)
open Mixed (mixed)
open LateSpace (Params Space)
open LateSelection (Source Input)
open Gsqg.LateSpectralLimit (Frame Disc)
open LateParameters (Prepared)
open Gsqg.LateSourceLimit (Background SmallAt AnalyticAt residue)
open LateContraction (ball)
open StripTimes (q)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000

variable {F : Front} {p : Params}

theorem input_embed (u : Space F p) :
    LateSourceLimit.input (Correction.embed u) = Gsqg.LateSourceLimit.input u := by
  apply Lp.ext
  filter_upwards [(LateSynthesis.integrable (Correction.embed u)).coeFn_toL1,
    (Gsqg.LateSynthesis.integrable u).coeFn_toL1,Correction.rep_embed u] with k h₁ h₂ hk
  rw [LateSourceLimit.input,Gsqg.LateSourceLimit.input,h₁,h₂,LateSynthesis.U,
    Gsqg.LateSynthesis.U,hk]

theorem input_congr {N M : Source F} (h : Input p N) (he : M =ᵐ[mixed] N) :
    Input p M := by
  refine ⟨h.joint.congr ?_,?_,?_⟩
  · have hx : ∀ᵐ z ∂mixed.prod (volume.restrict (Ioc p.a 0)), M z.1 = N z.1 :=
      Measure.quasiMeasurePreserving_fst.ae he
    filter_upwards [hx] with z hz
    exact congrFun hz.symm z.2
  · filter_upwards [he,LateSpace.ae_neg he,h.real] with k hk hn hr
    intro hne
    rw [hk,hn]
    exact hr hne
  · filter_upwards [he,h.even] with k hk hev
    intro hpos
    rw [hk]
    exact hev hpos

variable {α d R x l Z C A b c₀ Λ B K ρ : ℝ}
    {n₆ n₇ : ℕ} {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F}
    (P : Prepared ha h1 hf R x l Z C A b c₀ Λ B n₆ n₇)
    (w : Frame x l c₀ Λ) (he : F.ε ≤ 1/10) (hd : 8 ≤ d)
    (h : Background (q x) F)

/-- The forcing written directly in the common spectrum. -/
abbrev source (v : Correction.Space F (P.params w)) : Source F :=
  (fun k t => SourceCutoff.discrepancy ha h1 hd F (w.κ t*k) (Correction.raw v k t)) +
    Gsqg.LateSpectralInput.read (p := P.params w)
      (residue he ha h1 hd w h (LateSourceLimit.input v))

theorem input (b : Gsqg.LateSourceReality.Laws h)
    (hr : Gsqg.LateSynthesis.radiusOK (P.params w) ρ) (ah : AnalyticAt ρ K h)
    (u : Space F (P.params w)) (hu : ‖u‖ ≤ ball (P.params w).Q)
    (hs : SmallAt w h (LateSourceLimit.input (Correction.embed u))) :
    Input (P.params w) (source P w he hd h (Correction.embed u)) := by
  let z : Disc F (P.params w) := ⟨u,mem_closedBall_zero_iff.mpr hu⟩
  rw [input_embed] at hs
  have hs' : SmallAt w h (Gsqg.LateSourceLimit.input z.val) := hs
  have hR := Gsqg.LateSourceRealizes.realizes_disc (P.params w) he ha h1 hd w h z hr ah hs'
  have hS := Gsqg.LateSourceReality.symmetric he ha h1 hd w b z hr ah hs'
  have hin := Gsqg.LateSpectralInput.input P w hd (Gsqg.LateSourceBridge.path P w he hd h)
    u hR (fun t x y => (hS t x y).1) (fun t x y => (hS t x y).2)
  apply input_congr hin
  unfold source Gsqg.LateSourceBridge.path
  rw [input_embed]
  filter_upwards [Correction.rep_embed u] with k hk
  funext t
  simp only [Pi.add_apply,Correction.raw,Gsqg.LateSourceParts.discrepancy,LateSpace.raw,hk]

end Gsqg.Plane.RealStrip.GeneralSymmetryZero
