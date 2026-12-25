module

public import Gsqg.FrameComparison
public import Gsqg.FirstStretch

@[expose] public section

/-!
# Moving aspect ratio in ou:Blem

The aspect is available before a residual field is selected. Only the two
(M1) bounds on the preceding matrix and the length ratio enter the proof.
-/

noncomputable section
namespace Gsqg.StripAspect
open MovingFrame FrameComparison Set Filter

theorem chi_bound (M : Mat) {e : Point} (he : dot e e = 1) :
    |chi M e| ≤ 2 * ‖M‖ := by
  have hu := FirstStretch.unit_norm he
  exact (FirstStretch.dot_matrix M e e).trans
    ((mul_le_of_le_one_right (by positivity) hu).trans (mul_le_of_le_one_right (by positivity) hu))

/-- Lemma 6.12 on the actual moving frame, simultaneously for every index.
The norm on matrices here is the operator norm for the maximum norm. -/
theorem aspect_of_M1 (CH : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ, ∀ {M : ℝ → Mat} (F : Frame (b^40) M),
      (∀ t ∈ Icc 0 (b^40), ‖M t‖ ≤ CH * Scales.H b n) →
      (∀ t ∈ Icc 0 (b^40), ∀ s ∈ Icc t (b^40), F.g t ≤ Scales.p b n * F.g s) →
      ∀ t ∈ Icc 0 (b^40), 1 ≤ aspect F (Scales.Q b (n+1)) t ∧
        aspect F (Scales.Q b (n+1)) t ≤ Scales.Q b (n+1)^4 := by
  filter_upwards [Box.ou_Blem (2*CH)] with b h n M F hM hg
  apply h n F.g (fun t => chi (M t) (F.e t)) _ F.positive F.dg _ hg
    (aspect_solves F _ (by positivity))
  intro t ht
  linarith only [chi_bound (M t) (F.unit _ ht),hM t ht]

end Gsqg.StripAspect
