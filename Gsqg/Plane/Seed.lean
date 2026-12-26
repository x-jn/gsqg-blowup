module

public import Gsqg.Plane.Seed.Assemble
public import Gsqg.Plane.Seed.WaveReference
public import Gsqg.Plane.Seed.Window

/-!
# First strip for the planar insertion

The nonlinear wave on the whole horizontal line is synthesized before
the initial scalar is cut off. The scale and reference matrix do not
depend on the subsequent flow.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory

namespace Gsqg.Plane.Seed

variable {α c A L f : ℝ} {W : Path}

/-- The spatial cost of the initial truncation at every fixed order. -/
theorem ReferenceWave.window_energy (h : ReferenceWave α c A L f W) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ} {q : Field}, Launch δ q (W 0) →
      Real.sqrt (∑ i ∈ Finset.range (m+1), ∫ z, ‖iteratedFDeriv ℝ i q z‖ ^ 2)
        ≤ C * Real.sqrt δ⁻¹ := by
  apply launch_energy h.initial _ m
  intro n
  obtain ⟨K,hK⟩ := h.smooth.bounded n
  exact ⟨K,hK 0 (left_mem_Icc.mpr (by unfold FirstStretch.time; positivity))⟩

/-- Existence of an isolated horizontal wave for every interior exponent. -/
theorem horizontal (ha : 0 < α) (hu : α < 1) : HasWave α := by
  obtain ⟨c,A,lo,hi,hc,hA,hlo,hhi,h⟩ := reference_wave ha hu
  refine ⟨c,A,lo,hi,hc,hA,hlo,hhi,?_⟩
  filter_upwards [h] with L hL
  obtain ⟨f,hf,W,m⟩ := hL
  exact ⟨f,hf,W,m.toWaveControl⟩

/-- The first physical profile, plateau and matrix estimates, with the
quantifiers used by the even planar core. -/
theorem statement (ha : 0 < α) (hu : α < 1) : Core.SeedStatement α := by
  obtain ⟨C,k⟩ := kernel_control ha hu
  exact of_wave ha hu k (horizontal ha hu)

end Gsqg.Plane.Seed
