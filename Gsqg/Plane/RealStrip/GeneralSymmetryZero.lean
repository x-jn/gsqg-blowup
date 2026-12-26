module

public import Gsqg.GeneralInputsOdd
public import Gsqg.Plane.RealStrip.GeneralSymmetryZero.Transfer
public import Gsqg.Plane.RealStrip.GeneralExteriorIdentity.Zero
public import Gsqg.Plane.RealStrip.GeneralForcingFamily

@[expose] public section

/-!
# The source at zero exterior input preserves the odd subspace

At the base point both exterior paths and the slow spectrum vanish.
The three wave spectra retain the reflection laws of the frozen family.
This restores the extra reflection of the source for every odd correction
in the closed ball, without imposing it on any other input.
-/
noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralSymmetryZero
open Set MeasureTheory Filter
open scoped Gsqg.GraphFront Gsqg.CompositionCauchy
open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves params)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields)
open Gsqg.Plane.RealStrip.GeneralExteriorIdentity (path model base_zero base_smooth_zero)
open Gsqg.Plane.RealStrip.GeneralForcingFamily (assigned)
open Gsqg.Plane.RealStrip.LateSpectralLimit (Disc)
open Gsqg.LateSourceReality (Laws EvenPath)
open Gsqg.LateSourceLimit (SmallAt)
open Gsqg.LateParameters (Prepared)
open LateContraction (ball)
open ComparisonLateOn (Λ)
open ExteriorJets (discs)
open Mixed (mixed)

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo f U D V N R Z C' A K B lo' : ℝ}
    {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {m n₆ n₇ : ℕ} {b : Clock s lo U f}
    {Y : Datum s → LevelGraph.Point → ℝ}
    {ha : 0 < s.α} {hu : s.α < 1}

private theorem odd_zero {I : Set ℝ} [CompactSpace I] :
    Gsqg.LateLinearPotential.Odd (0 : LateSymbolLimit.Space I (LateSpace.J F)) := by
  have hz := Lp.coeFn_zero C(I,LateSpace.J F) 1 mixed
  filter_upwards [hz,LateSpace.ae_neg hz] with k hk hn
  intro t
  rw [hk,hn]
  simp

private theorem even_zero {I : Set ℝ} [CompactSpace I] {P : LateExteriorLimit.Path I}
    (hz : ∀ (t : I) (u y : ℝ), (y:ℂ) ∈ discs → (P.field t).value mixed u y = 0) :
    EvenPath P := by
  intro t u y hy hy'
  rw [← Complex.ofReal_neg] at hy' ⊢
  rw [hz t u y hy,hz t (-u) (-y) hy',map_zero]
  exact ⟨rfl,rfl⟩

theorem laws (w : Waves F he b U D V N) (y : Family F m K b Y) (h : Fields s)
    (x : Datum s) : Laws (assigned w y h (ofSymmetric (x.base b.valid))) := by
  let i := ofSymmetric (x.base b.valid)
  have hz : (assigned w y h i).slow = 0 :=
    y.fb_base_toL1 x b.valid (y.spectrum.represents.member i)
  refine ⟨?_,Gsqg.GeneralInputsOdd.varying w.original (i.base b.valid),
    Gsqg.GeneralInputsOdd.tower w.original (i.base b.valid),
    Gsqg.GeneralInputsOdd.frozen w.original (i.base b.valid),
    even_zero (P := path b (model h).smooth i) (base_smooth_zero h b x),
    even_zero (P := path b (model h) i) (base_zero h b x)⟩
  rw [hz,map_zero]
  exact odd_zero

variable (r : Prepared ha hu hf R s.l f Z C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) (y : Family F m K b Y) (h : Fields s)
    (hd : 8 ≤ s.d) (x : Datum s)

/-- This source is definitionally the full forcing, with its singular term. -/
theorem selected_input
    (hsmall : let i := ofSymmetric (x.base b.valid)
      ∀ z : Disc F (params r w i),
        SmallAt (w.trace i) (assigned w y h i) (LateSourceLimit.input z.val)) :
    let i := ofSymmetric (x.base b.valid)
    ∀ u : LateSpace.Space F (params r w i), ‖u‖ ≤ ball (params r w i).Q →
      LateSelection.Input (params r w i)
        (source r (w.trace i) he hd (assigned w y h i) (Correction.embed u)) := by
  obtain ⟨ρ,hρ,hr,C,hC⟩ := RealStrip.GeneralForcingFamily.analytic w y
    (path b (model h).smooth) (path b (model h))
  intro i u hu
  have hR : Gsqg.LateSynthesis.radiusOK (params r w i) ρ :=
    ⟨hρ,fun t => hr.trans ((r.radius_lower (w.trace i)).2 t)⟩
  exact input r (w.trace i) he hd (assigned w y h i) (laws w y h x) hR (hC i) u hu
    (hsmall ⟨Correction.embed u,mem_closedBall_zero_iff.mpr hu⟩)

end Gsqg.Plane.RealStrip.GeneralSymmetryZero
