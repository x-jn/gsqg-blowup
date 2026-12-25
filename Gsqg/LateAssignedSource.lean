module

public import Gsqg.LateAssignedTransport
public import Gsqg.LateFrozenPotential
public import Gsqg.LateShearPhysical
public import Gsqg.LateSourceRealizes
public import Gsqg.ComparisonSourceScale
public import Gsqg.ComparisonForcingFamily

@[expose] public section

/-!
# Lemma 5.8 for the assigned strip, linear and transport terms

The varying mode and tail are read from the very two spectra used
for continuity of the solution map. The mismatch in the first mode
is paid jointly with the linear cutoff before the shear is expanded.
-/

noncomputable section
namespace Gsqg.LateAssignedSource
open Set
open scoped Gsqg.GraphFront
open Weighted (Front)
open LateSpace (Space)
open LateSourcePhysical (Potential)
open LateSourceParts (discrepancy)
open LateSourceAggregate (Remainder)
open ComparisonWaves (Waves)
open StripSpace StripSource Outer FirstStretch Scales
open ComparisonLateOn (params strip Λ)
open ComparisonSpectral (WeightedSpace)
open ComparisonForcingParts (Selected Slow weighted)
open ComparisonForcingFamily (family Paths)
open LateAssignedTransport (follows cut_continuous cut delivery cutoff paid)
open LateQuadraticLimit (backward)
open LateSourceRealizes (potential)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable {F : Front} {R Z₀ C' B : ℝ} {n₆ n₇ : ℕ}
  {a : Parameters} {c C τ c₀ lo f U D V N γ CV Cw K : ℝ} {n m : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin a.α F}
  {b : ComparisonClock.Clock s c₀ lo U f}
  {Y : a.enlarge.space → LevelGraph.Point → ℝ}
  {Z : a.enlarge.space → ComparisonSpectral.Clock (time (a.L 0))}
  {u : a.enlarge.space → WeightedSpace F m (time (a.L 0))}

theorem actual
    (A : ComparisonSourceScale.Data ha hu hf he (L (a.L 0) n) f c₀ c C τ U D V N R Z₀ C' lo
      B (Cw+6) n₆ n₇ m)
    (w : Waves F he b U D V N) (x : a.enlarge.space)
    (h : 8 ≤ SourceCutoff.length a.α (Cw+6) (L (a.L 0) n))
    (hb : 2 ≤ a.L 0) (hlog : 8 ≤ Real.log (a.L 0)) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (hc : 0 < c) (hy : Selected F m K I b Y Z u)
    (hs : Slow (P := F) b Y (weighted Z u b)) (V₀ V₁ : Paths a n) :
    Potential.Transport (params A.prepared w x) (strip w x).κ
      (potential (params A.prepared w x) ha hu h (strip w x) (family w hs V₀ V₁ x)) ∧
    ∀ z z' : Space F (params A.prepared w x),
      Remainder (params A.prepared w x) (strip w x).κ
        (discrepancy ha hu h (strip w x).κ z - discrepancy ha hu h (strip w x).κ z') ‖z-z'‖ := by
  let P := A.prepared
  obtain ⟨_,hr,h₂⟩ := cutoff P w x A.cutoff A.prices.mode A.frequency.2
  refine ⟨?_,h₂⟩
  obtain ⟨_,hp⟩ := paid P w x A.price A.prices.mode A.frequency.2
  have hdv := delivery P w x hb hlog hτ hτ' hc A.shear A.prices.mode A.frequency.2 A.pos.le hy
  let p := params P w x
  let H := family w hs V₀ V₁ x
  let X := backward (I := p.I) F H.ell
  let T := backward (I := p.I) F H.tail
  have hX : LateLinearPotential.Matches p X (w.z x) := LateShearFamily.leading_coeff P w x
  have hT : LateFrozenPotential.Matches p T w.tower := LateShearFamily.tail_coeff P w x
  have hlin := LateFrozenPotential.linear w.frozen h (strip w x).data.frequency le_rfl
    (LateSymbolLimit.clock (strip w x)) X T (follows P w x) hT
  have h₁ := LateLinearPotential.initial ha hu h (strip w x).data.frequency (follows P w x)
    hX (strip w x).data.lip.choose_spec.continuousOn
    (fun t ht => (strip w x).data.frequency.trans_le
      (SourceCutoffPrice.lower (p := p) (strip w x).data le_rfl t ht))
    (strip w x).data.lipB.choose_spec.continuousOn (cut_continuous b x)
    (w.mode x).continuous hr
  exact LateSourceTransport.transport (potential p ha hu h (strip w x) H)
    (strip w x).data.join rfl hdv hlin (LateShearPhysical.formula P w x hs) h₁ hp.2.1

end Gsqg.LateAssignedSource
