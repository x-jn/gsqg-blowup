module

public import Gsqg.LateSpectralLimit
public import Gsqg.LateExteriorBounds
public import Gsqg.ComparisonTail
public import Gsqg.EarlyModes
public import Gsqg.SlowSpectral

@[expose] public section

/-!
# Full coefficient identification for the three inputs of (st:N)

Recover the mixed paths on the original two bands by the inverse of
the isometry used in the comparison argument. On the slow path both
vertical projection and the analytic weight removal are accounted for.
This identifies the whole first jet at once, including all integer
frequencies. The formulas hold at the initial point of the late slab.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.LateShearProfiles

open Weighted (Front both)
open Mixed (mixed ofDensity)
open EarlySpectral (Scale Fourier)
open LateSpace (Params J)
open LateExteriorBounds (sample)
open SlowProjection (front project)
open SourceShearWindows (slowMap)
open VerticalJet (Jet domain)
open SlowStrip.Scales.Symbol (raw)
open SlowFixedContinuous (forget forget_eq)

set_option maxRecDepth 6500
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000

variable {F : Front} {Q : ℝ} {p : Params}

/-- Inverse reindexing on the Bochner quotient. -/
def row (F : Front) (u : Fourier Q F.ε) (h : Integrable u mixed) :
    LateExteriorLimit.Space (Scale Q) (both F) :=
  ((front F 1).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLeftContinuous ℂ
    (Scale Q)).compLpL 1 mixed (h.toL1 u)

theorem row_ae (F : Front) (u : Fourier Q F.ε) (h : Integrable u mixed) :
    ∀ᵐ k ∂mixed, ∀ t : Scale Q, row F u h k t = (front F 1).symm (u k t) := by
  let A := (front F 1).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLeftContinuous
    ℂ (Scale Q)
  filter_upwards [A.coeFn_compLpL (h.toL1 u),h.coeFn_toL1] with k hk h'
  intro t
  change A.compLpL 1 mixed (h.toL1 u) k t = _
  rw [hk,h']
  rfl

theorem correction (a : LateSpace.Space F p) :
    row F (LateSynthesis.U a) (LateSynthesis.integrable a) = LateSpectralLimit.embed a := by
  apply Lp.ext
  filter_upwards [row_ae F (LateSynthesis.U a) (LateSynthesis.integrable a),
    LateSpectralLimit.embed_ae a] with k hk hz
  refine ContinuousMap.ext fun t => ?_
  rw [hk,hz]
  exact (front F 1).symm_apply_apply _

theorem clamped (p : Params) (t : Icc p.a (0:ℝ)) : (p.clamp t).val = t := by
  exact (show max p.a (min (t:ℝ) 0) = (t:ℝ) by
    rw [min_eq_left t.property.2,max_eq_right t.property.1])

section Wave
variable {X : Type*} {a : X → ℝ} {z : X → ℝ → J F}
    (ha : ∀ x, a x ≤ 0) (x : X)

theorem leading (hz : ∀ x, ContinuousOn (z x) (Icc (a x) 0))
    (h : Integrable (EarlyModes.wave p.Q ha hz x) mixed)
    (hs : a x = p.a) (t : Icc p.a 0) :
    (fun k => sample p (row F (EarlyModes.wave p.Q ha hz x) h) k t) =ᵐ[mixed]
      WaveVarying.modes (z x) t := by
  filter_upwards [row_ae F _ h] with k hk
  rw [sample,hk]
  change (front F 1).symm (front F 1
      (WaveVarying.modes (z x) (max (a x) (p.clamp t).val) k)) = _
  rw [LinearIsometryEquiv.symm_apply_apply,hs,clamped,max_eq_right t.property.1]

theorem tail {L f N : ℝ} {Z : ℕ → ℤ → Jet (both F) 2} (hz : StripWaveTail.Estimate L f N Z)
    (h : Integrable (EarlyWave.wave p.Q hz ha x) mixed)
    (hs : a x = p.a) (t : Icc p.a 0) :
    (fun k => sample p (row F (EarlyWave.wave p.Q hz ha x) h) k t) =ᵐ[mixed]
      StripWaveAssembly.mode L f Z t := by
  filter_upwards [row_ae F _ h] with k hk
  rw [sample,hk]
  change (front F 1).symm (front F 1
      (StripWaveAssembly.mode L f Z (max (p.clamp t).val (a x)) k)) = _
  rw [LinearIsometryEquiv.symm_apply_apply,hs,clamped,max_eq_left t.property.1]

end Wave

section Slow
variable {r : SlowStrip.Scales} {m : ℕ}

theorem lower (hm : 1 ≤ m) (v : Jet (domain F.ε) m) :
    (front F 1).symm (SlowProjection.lower hm v) = slowMap F hm v := by
  apply (front F 1).injective
  change front F 1 ((front F 1).symm _) = front F 1
    (GraphFront.lower F hm ((front F m).symm v))
  rw [LinearIsometryEquiv.apply_symm_apply,← ComparisonTail.lower_front,
    LinearIsometryEquiv.apply_symm_apply]

theorem slow (hm : 1 ≤ m) (u : r.Fourier (domain F.ε) m) (τ : C(p.I,r.I))
    (h : Integrable (SlowRetime.pull (forget (p := r) (project (p := r) hm u)) τ) mixed)
    (t : Icc p.a 0) :
    (fun k => sample p (row F _ h) k t) =ᵐ[mixed]
      ofDensity (fun k => slowMap F hm (raw u k (τ (p.clamp t)))) := by
  let v := forget (p := r) (project (p := r) hm u)
  have hv := row_ae F (Q := p.Q) (SlowRetime.pull v τ) h
  apply Mixed.ae_mixed_iff.mpr
  constructor
  · filter_upwards [(Mixed.ae_mixed_iff.mp hv).1,SlowRetime.values v τ,
      forget_eq (p := r) (project (p := r) hm u),
      SlowProjection.lift_raw (p := r) (SlowProjection.lower hm) u,
      Mixed.assemble_ae (fun k => slowMap F hm (raw u k (τ (p.clamp t)))) 0] with
      k hk hw hu hr hd
    rw [sample,hk,hw,ofDensity,hd]
    unfold v
    rw [hu,SlowProjection.project,hr,lower]
  intro n
  refine ((Mixed.ae_mixed_iff.mp hv).2 n (p.clamp t)).trans ?_
  rw [SlowRetime.atoms,zero_apply,map_zero,Mixed.ofDensity_int]

end Slow

end Gsqg.LateShearProfiles
