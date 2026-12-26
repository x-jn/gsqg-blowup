module

public import Gsqg.LateInputsOdd
public import Gsqg.Plane.RealStrip.LateLinearPotential

@[expose] public section

/-!
# Conjugate pairing for real late inputs

The synthesis at each time determines every atomic coefficient.
Continuity extends the common full-measure set from a dense set of
times to the whole closed interval.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateInputsOdd

open Weighted (Front both)
open LateSpace (J)
open LateQuadraticLimit (backward)
open Mixed (mixed)
open StarProduct (synth synth_injective_ae)
open Gsqg.LateSourceSymmetry (flip_integrable synth_jet)
open Gsqg.LateInputsOdd (identify_synthesis)
open WaveKernel (value)
open GraphNegative (jet)
open GraphIncrement (profile)
open VerticalJet (Jet domain)
open LevelGraph (bands)

set_option maxRecDepth 16000
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 150000

section Transfer
variable {F : Front} {I : Set ℝ} [CompactSpace I] {z : ℝ → J F}
    {H : ℝ → C(I,Jet (domain F.ε) 1)}

theorem coefficients (hi : Integrable z mixed)
    (h : ∀ x, ∀ y ∈ both F, conj (value F 1 (synth mixed z x) y) =
      value F 1 (synth mixed z x) y) :
    ∀ᵐ k ∂mixed, jet (both F) 1 (z (-k)) = z k := by
  change (fun k => jet (both F) 1 (z (-k))) =ᵐ[mixed] z
  apply synth_injective_ae ((jet (both F) 1).integrable_comp (flip_integrable hi)) hi
  funext x
  rw [synth_jet hi]
  apply WaveSymmetry.ext
  intro y hy
  rw [WaveSymmetry.jet_apply]
  exact h x y hy

theorem at_all_times {X : LateQuadraticLimit.Output I F}
    (h : ∀ t : I, ∀ᵐ k ∂mixed,
      jet (both F) 1 (X (-k) t) = X k t) :
    LateLinearPotential.Paired X := by
  rcases isEmpty_or_nonempty I with hI|hI
  · exact Eventually.of_forall fun _ t => isEmptyElim t
  filter_upwards [ae_all_iff.mpr fun n => h (TopologicalSpace.denseSeq I n)] with k hk
  have hr := (TopologicalSpace.denseRange_denseSeq I).equalizer
    ((jet (both F) 1).continuous.comp (X (-k)).continuous) (X k).continuous
    (funext hk)
  exact fun t => congrFun hr t

theorem paired_of_trace (X : LateQuadraticLimit.Output I F)
    (z : I → ℝ → ℝ → ℂ)
    (hs : ∀ s x, ∀ y ∈ both F, value F 1 (synth mixed (fun k => X k s) x) y = z s x y)
    (hz : ∀ s x, ∀ y ∈ both F, conj (z s x y) = z s x y) :
    LateLinearPotential.Paired X := by
  refine at_all_times (X := X) ?_
  intro s
  refine coefficients (F := F) (z := fun k => X k s)
    (EarlySpectral.evaluated (L1.integrable_coeFn X) s) ?_
  intro x y hy
  rw [hs s x y hy,hz s x y hy]

theorem transferred (hH : Integrable H mixed)
    (z : I → ℝ → ℝ → ℂ)
    (hs : ∀ s x, ∀ y ∈ bands F.ε,
      profile (synth mixed (fun k => H k s) x) y = z s x y)
    (hz : ∀ s x, ∀ y ∈ both F, conj (z s x y) = z s x y) :
    LateLinearPotential.Paired (backward (I := I) F (hH.toL1 H)) := by
  exact paired_of_trace (F := F) (I := I) (backward (I := I) F (hH.toL1 H)) z
    (fun s x y hy => (identify_synthesis (F := F) (I := I) hH s x y).trans
      (hs s x y ((LevelVelocity.both_eq F).le hy))) hz

end Transfer

end Gsqg.Plane.RealStrip.LateInputsOdd
