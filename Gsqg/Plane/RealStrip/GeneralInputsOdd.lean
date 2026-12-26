module

public import Gsqg.GeneralInputsOdd
public import Gsqg.Plane.RealStrip.LateInputsOdd
public import Gsqg.Plane.RealStrip.GeneralForcingFamily

@[expose] public section

/-!
# Reality of all four input paths on the common clock

The slow graph is recovered from its actual real trace. The three
atomic wave rows use the original symmetric waves at exactly the same
matrix and reference paths, with the same constant left extensions.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.GeneralInputsOdd

open Weighted (Front both)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves start)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.EarlySpectral (Scale)
open LateQuadraticLimit (backward)
open Gsqg.LateInputsOdd (identify)
open Gsqg.Plane.RealStrip.LateInputsOdd (transferred)
open Gsqg.SlowProjection (front project)
open SlowFixedContinuous (retime forget_eq)
open Mixed (mixed)
open StarProduct (synth)
open GraphIncrement (profile)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo hi f U D V N K : ℝ} {m : ℕ} {F : Front} {he : F.ε ≤ 1/10}
  {b : Clock s lo hi f} {Y : Datum s → LevelGraph.Point → ℝ}

def read (b : Clock s lo hi f) (x : Datum s) :=
  SlowRetime.path b.coefficients.change (fun y => (b.join y).start.le) x

def reduced (y : Family F m K b Y) (x : Datum s) :=
  project (p := retime (y.p x)) (show 1 ≤ m+2 by omega) (y.u x)

theorem slow_profile (y : Family F m K b Y) (x : Datum s) (t : Scale s.Q) (r v : ℝ) :
    profile (synth mixed (fun k => y.fb x k t) r) v =
      Gsqg.SlowSymmetry.value (reduced y x) (read b x t) r v := by
  let H := reduced y x
  have h := SlowRetime.recover (v := H) (forget_eq H) (read b x t) r
  exact congrArg (fun U => profile U v)
    ((SlowRetime.synthesis (SlowFixedContinuous.forget H) (read b x) t r).trans h)

theorem slow (y : Family F m K b Y) (x : Datum s) :
    LateLinearPotential.Paired (backward (I := Scale s.Q) F
      ((y.spectrum.represents.member x).toL1 (y.fb x))) := by
  have hv : RealStrip.SlowSymmetry.Valid (reduced y x) :=
    RealStrip.SlowProjection.valid_project _ (y.witness x).result.solution.1
  refine transferred (F := F) (y.spectrum.represents.member x)
    (fun t => Gsqg.SlowSymmetry.value (reduced y x) (read b x t))
    (fun t r v _ => slow_profile y x t r v) ?_
  intro t r v hv'
  have h := hv (read b x t) r v ((LevelVelocity.both_eq F).le hv')
  exact Complex.conj_eq_iff_im.mpr h

theorem varying (w : Waves F he b U D V N) (x : Datum s) :
    LateLinearPotential.Paired (backward (I := Scale s.Q) F
      ((w.leading_part.integrable x).toL1 (w.leading x))) :=
  (Gsqg.GeneralInputsOdd.varying w.original (x.base b.valid)).mono
    fun _ h t => (h t).1

theorem tower (w : Waves F he b U D V N) (x : Datum s) :
    LateLinearPotential.Paired (backward (I := Scale s.Q) F
      ((w.tail_part.integrable x).toL1 (w.tail x))) :=
  (Gsqg.GeneralInputsOdd.tower w.original (x.base b.valid)).mono
    fun _ h t => (h t).1

/-- The common exceptional set is independent of time and the integer
coefficients are exactly zero, including the atom at zero. -/
theorem slow_rows (y : Family F m K b Y) (x : Datum s) :
    ∀ᵐ k ∂mixed, ∀ t : Scale s.Q,
      backward (I := Scale s.Q) F ((y.spectrum.represents.member x).toL1 (y.fb x)) k t =
        (front F 1).symm (Mixed.ofDensity (fun r => SlowStrip.Scales.Symbol.raw
          (reduced y x) r (read b x t)) k) := by
  have hi := identify (F := F) (y.spectrum.represents.member x)
  rw [Mixed.ae_mixed_iff] at hi ⊢
  constructor
  · let H := reduced y x
    filter_upwards [hi.1,(countable_range Mixed.integers).ae_notMem volume,
      SlowRetime.values (SlowFixedContinuous.forget H) (read b x),
      forget_eq H] with k hk hm hv hr
    intro t
    rw [hk,Mixed.ofDensity,Mixed.assemble,dite_eq_right hm]
    exact congrArg ((front F 1).symm) ((hv t).trans (hr (read b x t)))
  intro j t
  simp only [hi.2 j,y.spectrum.atoms x,Mixed.ofDensity_int,zero_apply]

theorem ell_rows (w : Waves F he b U D V N) (x : Datum s) :
    ∀ᵐ k ∂mixed, ∀ t : Scale s.Q,
      backward (I := Scale s.Q) F ((w.leading_part.integrable x).toL1 (w.leading x)) k t =
        WaveVarying.modes (w.z x) (max (start b x) t.val) k :=
  Gsqg.GeneralInputsOdd.ell_rows w.original (x.base b.valid)

theorem tail_rows (w : Waves F he b U D V N) (x : Datum s) :
    ∀ᵐ k ∂mixed, ∀ t : Scale s.Q,
      backward (I := Scale s.Q) F ((w.tail_part.integrable x).toL1 (w.tail x)) k t =
        StripWaveAssembly.mode s.L f (StripWaveTail.coeff w.tower)
          (max t.val (start b x)) k :=
  Gsqg.GeneralInputsOdd.tail_rows w.original (x.base b.valid)

open Gsqg.Plane.RealStrip.GeneralForcingFamily (first first_part firstPath)

/-- The frozen row is `-r e₊`. This sign is retained before evaluating
the vertical jet and forming the pair of conjugate frequencies. -/
theorem first_symmetry (w : Waves F he b U D V N) (t : ℝ) :
    WavePhase.Symmetric F (firstPath w t) :=
  Gsqg.GeneralInputsOdd.first_symmetry w.original t

theorem frozen (w : Waves F he b U D V N) (x : Datum s) :
    LateLinearPotential.Paired (backward (I := Scale s.Q) F
      (((first_part w).integrable x).toL1 (first w x))) :=
  (Gsqg.GeneralInputsOdd.frozen w.original (x.base b.valid)).mono
    fun _ h t => (h t).1

theorem first_rows (w : Waves F he b U D V N) (x : Datum s) :
    ∀ᵐ k ∂mixed, ∀ t : Scale s.Q,
      backward (I := Scale s.Q) F (((first_part w).integrable x).toL1 (first w x)) k t =
        WaveVarying.modes (firstPath w) (max (start b x) t.val) k :=
  Gsqg.GeneralInputsOdd.first_rows w.original (x.base b.valid)

/-- Conjugate pairing of all four paths in the mixed-frequency space. -/
theorem assigned (w : Waves F he b U D V N) (y : Family F m K b Y)
    (h : RealStrip.GeneralExterior.Fields s) (x : Datum s) :
    let a := RealStrip.GeneralForcingFamily.assigned w y h x
    let back := backward (I := Scale s.Q) F
    LateLinearPotential.Paired (back a.slow) ∧ LateLinearPotential.Paired (back a.ell) ∧
      LateLinearPotential.Paired (back a.tail) ∧ LateLinearPotential.Paired (back a.first) :=
  ⟨slow y x,varying w x,tower w x,frozen w x⟩

theorem slow_ae (w : Waves F he b U D V N) (y : Family F m K b Y)
    (h : RealStrip.GeneralExterior.Fields s) (x : Datum s) :
    ∀ᵐ k ∂mixed, ∀ t : Scale s.Q,
      backward (I := Scale s.Q) F (RealStrip.GeneralForcingFamily.assigned w y h x).slow k t =
        (front F 1).symm (Mixed.ofDensity (fun r => SlowStrip.Scales.Symbol.raw
          (reduced y x) r (read b x t)) k) :=
  slow_rows y x

/-- A single full-measure set of frequencies for the complete signed
background. Every atom is retained, and all four rows are evaluated at
the common physical or rescaled time associated to t. -/
theorem rows (w : Waves F he b U D V N) (y : Family F m K b Y)
    (h : RealStrip.GeneralExterior.Fields s) (x : Datum s) :
    let a := RealStrip.GeneralForcingFamily.assigned w y h x
    let back := backward (I := Scale s.Q) F
    ∀ᵐ k ∂mixed, ∀ t : Scale s.Q,
      let r := max (start b x) t.val
      back a.slow k t = (front F 1).symm (Mixed.ofDensity (fun ξ =>
        SlowStrip.Scales.Symbol.raw (reduced y x) ξ (read b x t)) k) ∧
      back a.ell k t = WaveVarying.modes (w.z x) r k ∧
      back a.tail k t = StripWaveAssembly.mode s.L f (StripWaveTail.coeff w.tower) r k ∧
      back a.first k t = WaveVarying.modes (firstPath w) r k := by
  intro a back
  filter_upwards [slow_rows y x,ell_rows w x,tail_rows w x,first_rows w x] with k hs hl ht hf
  intro t r
  have ht' := ht t
  rw [max_comm] at ht'
  exact ⟨hs t,hl t,ht',hf t⟩

end Gsqg.Plane.RealStrip.GeneralInputsOdd
