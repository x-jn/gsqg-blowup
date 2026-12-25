module

public import Gsqg.LateInputsOdd
public import Gsqg.GeneralForcingFamily

@[expose] public section

/-!
# Reflection laws of the signed ordinary-strip data in st:N

All four paths live on the full common clock interval. Their values
before the left endpoint are the respective joining values. The proof
works for every datum satisfying the ordinary-strip hypotheses. It uses
the odd physical traces and Fourier uniqueness rather than a sign
condition on the imposed field.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate Gsqg.GraphFront
namespace Gsqg.GeneralInputsOdd

open Weighted (Front both)
open GeneralInputs (Params)
open GeneralClock (Clock)
open GeneralWaves (Waves start start_nonpos)
open GeneralSlowPath (Family)
open EarlySpectral (Scale)
open LateQuadraticLimit (backward)
open LateInputsOdd (identify transferred)
open SlowProjection (front project)
open SlowFixedContinuous (retime forget_eq)
open Mixed (mixed)
open StarProduct (synth)
open GraphIncrement (profile)
open WaveVarying (ell)
open StripWaveTail (zeta)
open StripWave (amplitude)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo hi f U D V N K : ℝ} {m : ℕ} {F : Front} {he : F.ε ≤ 1/10}
  {b : Clock s lo hi f} {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}

def read (b : Clock s lo hi f) (x : GeneralInputs.Datum s) :=
  SlowRetime.path b.coefficients.change (fun y => (b.join y).start.le) x

def reduced (y : Family F m K b Y) (x : GeneralInputs.Datum s) :=
  project (p := retime (y.p x)) (show 1 ≤ m+2 by omega) (y.u x)

theorem slow_profile (y : Family F m K b Y) (x : GeneralInputs.Datum s) (t : Scale s.Q) (r v : ℝ) :
    profile (synth mixed (fun k => y.fb x k t) r) v =
      SlowSymmetry.value (reduced y x) (read b x t) r v := by
  let H := reduced y x
  have h := SlowRetime.recover (v := H) (forget_eq H) (read b x t) r
  exact congrArg (fun U => profile U v)
    ((SlowRetime.synthesis (SlowFixedContinuous.forget H) (read b x) t r).trans h)

theorem slow (y : Family F m K b Y) (x : GeneralInputs.Datum s) :
    LateLinearPotential.Odd (backward (I := Scale s.Q) F
      ((y.spectrum.represents.member x).toL1 (y.fb x))) := by
  have hv : SlowSymmetry.Valid (reduced y x) :=
    SlowProjection.valid_project _ (y.witness x).result.solution.1
  refine transferred (F := F) (y.spectrum.represents.member x)
    (fun t => SlowSymmetry.value (reduced y x) (read b x t))
    (fun t r v _ => slow_profile y x t r v) ?_
  intro t r v hv'
  have h := hv (read b x t) r v ((LevelVelocity.both_eq F).le hv')
  exact ⟨Complex.conj_eq_iff_im.mpr h.1,h.2⟩

theorem varying (w : Waves F he b U D V N) (x : GeneralInputs.Datum s) :
    LateLinearPotential.Odd (backward (I := Scale s.Q) F
      ((w.leading_part.integrable x).toL1 (w.leading x))) := by
  obtain ⟨_,_,_,_,_,hz⟩ := w.mode x
  refine transferred (F := F) (w.leading_part.integrable x)
    (fun t => ell (w.z x) (max (start b x) t.val)) ?_ ?_
  · intro t r y hy
    have eq : (fun k => w.leading x k t) =
        LateLeadingPiece.modesAt (w.z x) (max (start b x) t.val) := by
      funext k
      change front F 1 (WaveVarying.modes (fun _ => w.z x (max (start b x) t.val)) 0 k) = _
      rfl
    rw [eq]
    exact (LateLeadingPiece.synthesis (w.z x) (max (start b x) t.val) r y hy).trans
      (Complex.conj_eq_iff_re.mp (StripWave.pair_real ..))
  intro t r y hy
  exact hz.symmetry (max (start b x) t.val)
    ⟨le_max_left _ _,max_le (start_nonpos b x) t.property.2⟩ r y hy

theorem tower (w : Waves F he b U D V N) (x : GeneralInputs.Datum s) :
    LateLinearPotential.Odd (backward (I := Scale s.Q) F
      ((w.tail_part.integrable x).toL1 (w.tail x))) := by
  refine transferred (F := F) (w.tail_part.integrable x)
    (fun t => zeta w.tower s.L (max t.val (start b x))) ?_ ?_
  · intro t r y hy
    have ht := max_le t.property.2 (start_nonpos b x)
    exact (LateTailPiece.entry_profile w.tower w.large w.positive w.frozen.tail ht r hy).trans
      (Complex.conj_eq_iff_re.mp (w.frozen.tail.parity _ ht r y).1)
  intro t r y _
  exact w.frozen.tail.parity _ (max_le t.property.2 (start_nonpos b x)) r y

/-- The common exceptional set is independent of time and the integer
coefficients are exactly zero, including the atom at zero. -/
theorem slow_rows (y : Family F m K b Y) (x : GeneralInputs.Datum s) :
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

theorem ell_rows (w : Waves F he b U D V N) (x : GeneralInputs.Datum s) :
    ∀ᵐ k ∂mixed, ∀ t : Scale s.Q,
      backward (I := Scale s.Q) F ((w.leading_part.integrable x).toL1 (w.leading x)) k t =
        WaveVarying.modes (w.z x) (max (start b x) t.val) k := by
  filter_upwards [identify (F := F) (w.leading_part.integrable x)] with k hk
  intro t
  exact (hk t).trans ((front F 1).symm_apply_apply _)

theorem tail_rows (w : Waves F he b U D V N) (x : GeneralInputs.Datum s) :
    ∀ᵐ k ∂mixed, ∀ t : Scale s.Q,
      backward (I := Scale s.Q) F ((w.tail_part.integrable x).toL1 (w.tail x)) k t =
        StripWaveAssembly.mode s.L f (StripWaveTail.coeff w.tower)
          (max t.val (start b x)) k := by
  filter_upwards [identify (F := F) (w.tail_part.integrable x)] with k hk
  intro t
  exact (hk t).trans ((front F 1).symm_apply_apply _)

open GeneralForcingFamily (first first_part firstPath)

/-- The frozen row is `-r e₊`. This sign is retained before evaluating
the vertical jet and forming the pair of conjugate frequencies. -/
theorem first_symmetry (w : Waves F he b U D V N) (t : ℝ) :
    WavePhase.Symmetric F (firstPath w t) := by
  have hs : WavePhase.Symmetric F (WaveAssembly.seed w.g 1) := by
    rw [← w.frozen.lifts 0]
    exact WavePhase.lift_symmetry F (w.tower.lift 0) w.frozen.symmetry
  intro y hy
  have h := hs y hy
  simp only [← StripWave.evalJet_apply] at h
  simp only [← StripWave.evalJet_apply,firstPath,map_neg,map_smul,Complex.real_smul,
    h,map_mul,Complex.conj_ofReal,mul_neg,neg_neg]

theorem frozen (w : Waves F he b U D V N) (x : GeneralInputs.Datum s) :
    LateLinearPotential.Odd (backward (I := Scale s.Q) F
      (((first_part w).integrable x).toL1 (first w x))) := by
  refine transferred (F := F) ((first_part w).integrable x)
    (fun t => ell (firstPath w) (max (start b x) t.val)) ?_ ?_
  · intro t r y hy
    have eq : (fun k => first w x k t) =
        LateLeadingPiece.modesAt (firstPath w) (max (start b x) t.val) := by
      funext k
      change front F 1 (WaveVarying.modes (fun _ => firstPath w (max (start b x) t.val)) 0 k) = _
      rfl
    rw [eq]
    exact (LateLeadingPiece.synthesis (firstPath w) (max (start b x) t.val) r y hy).trans
      (Complex.conj_eq_iff_re.mp (StripWave.pair_real ..))
  intro t r y hy
  exact ⟨StripWave.pair_real ..,StripWave.pair_odd_at _ _ _ (first_symmetry w _ y hy)⟩

theorem first_rows (w : Waves F he b U D V N) (x : GeneralInputs.Datum s) :
    ∀ᵐ k ∂mixed, ∀ t : Scale s.Q,
      backward (I := Scale s.Q) F (((first_part w).integrable x).toL1 (first w x)) k t =
        WaveVarying.modes (firstPath w) (max (start b x) t.val) k := by
  filter_upwards [identify (F := F) ((first_part w).integrable x)] with k hk
  intro t
  exact (hk t).trans ((front F 1).symm_apply_apply _)

/-- Both symmetries for all four paths used in the signed residual,
as elements of the actual mixed-frequency space. -/
theorem assigned (w : Waves F he b U D V N) (y : Family F m K b Y)
    (h : GeneralExterior.Fields s) (x : GeneralInputs.Datum s) :
    let a := GeneralForcingFamily.assigned w y h x
    let back := backward (I := Scale s.Q) F
    LateLinearPotential.Odd (back a.slow) ∧ LateLinearPotential.Odd (back a.ell) ∧
      LateLinearPotential.Odd (back a.tail) ∧ LateLinearPotential.Odd (back a.first) :=
  ⟨slow y x,varying w x,tower w x,frozen w x⟩

theorem slow_ae (w : Waves F he b U D V N) (y : Family F m K b Y)
    (h : GeneralExterior.Fields s) (x : GeneralInputs.Datum s) :
    ∀ᵐ k ∂mixed, ∀ t : Scale s.Q,
      backward (I := Scale s.Q) F (GeneralForcingFamily.assigned w y h x).slow k t =
        (front F 1).symm (Mixed.ofDensity (fun r => SlowStrip.Scales.Symbol.raw
          (reduced y x) r (read b x t)) k) :=
  slow_rows y x


/-- A single full-measure set of frequencies for the complete signed
background. Every atom is retained, and all four rows are evaluated at
the common physical or rescaled time associated to t. -/
theorem rows (w : Waves F he b U D V N) (y : Family F m K b Y)
    (h : GeneralExterior.Fields s) (x : GeneralInputs.Datum s) :
    let a := GeneralForcingFamily.assigned w y h x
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

end Gsqg.GeneralInputsOdd
