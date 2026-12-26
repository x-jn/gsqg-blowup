module

public import Gsqg.LateAssignedInputs
public import Gsqg.Plane.RealStrip.SlowSymmetry

@[expose] public section

/-!
# Real slow backgrounds for the exterior terms

The travelling modes retain the original symmetry. Only the identification
of the slow background uses the new reality constraint.
-/
noncomputable section

open Set MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateSourceExteriorData
open Weighted (Front both)
open Mixed (mixed)
open StarProduct (synth)
open VerticalJet (coordCLM)
open StripSourceResidual (start)
open StripSourceSix (LateData)
open StripSourceAverage (value)
open ModeLeibniz (profile)

export Gsqg.LateSourceExteriorData (lift background cap cap_measurable bound budget
  lift_integrable lift_value continuous_transform continuous_synthesis waveCost wave_bound
  wave_cont wave_value wave_real plus External background_continuous travel_continuous
  combine price time_bound before of_stage)

variable {F : Front} {α C c₁ lo m l : ℝ}

open SourceCouplingSlow (path)
open SourceShearWindows (slowMap slowGraph)
open SlowStrip (Scales)
variable {p₀ : Scales} {j : ℕ} {b : p₀.Fourier (VerticalJet.domain F.ε) j}

theorem slow_value (D : LateData α C c₁ lo m l) (hm : 1 ≤ j)
    (hu : SlowSymmetry.Valid b) (τ : ℝ → p₀.I)
    (s : Icc (start D) 0) (X : ℝ) (y : profile F.ε) :
    value (background D (path F hm b τ) s) X y =
      (SlowProfile.output b ((τ s,X),y) : ℂ) := by
  have hy : (y:ℝ) ∈ both F := by rw [KernelProfile.both_eq]; exact y.property
  have hv := SlowSynthesis.raw_integrable b (τ s)
  have ht := (slowMap F hm).integrable_comp hv
  have hi : Integrable (path F hm b τ s) mixed :=
    Mixed.integrable_ofDensity_iff.mpr ht
  have hband : (y:ℝ) ∈ LevelGraph.bands F.ε := by rw [← LevelVelocity.both_eq F]; exact hy
  rw [background,lift_value hi,SourceCouplingSlow.path_eq,
    slowGraph,StarProduct.synth_map _ hv,← hu.eq _ _ hband,SlowSymmetry.value_mem _ _ _ hband]
  simp only [SlowSynthesis.synthesis,SlowSynthesis.wave,SlowSynthesis.factor,
    pow_zero,mul_one,p₀.clamp_eq]
  let v := synth volume (fun k => Scales.Symbol.raw b k (τ s)) X
  change WaveKernel.value F 1 (GraphFront.lower F hm ((SlowProjection.front F j).symm v)) y =
    coordCLM _ j 0 _ v
  rw [WaveKernel.value,GraphFront.lower_zero,Compactness.rep_of_mem _ hy,
    ← SlowProjection.front_eq _ _ _ hy, LinearIsometryEquiv.apply_symm_apply]
  rfl

end Gsqg.Plane.RealStrip.LateSourceExteriorData
