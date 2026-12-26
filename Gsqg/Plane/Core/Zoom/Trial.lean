module

public import Gsqg.Plane.Core.Zoom
public import Gsqg.Plane.Core.Terminal

/-!
# The normalized trial family and the first plateau

All fields in the normalized family reduce to their conjugates without
transport along an equality of scalar data. The scalar of its first wave
has height σ^(-α) and its transported plateau has radius 2γ/σ.
-/

@[expose] public section
noncomputable section

open Set Metric
open scoped ContDiff Topology

namespace Gsqg.Plane.Core

variable {a : StripSpace.Parameters} {q : Field} {C η T R σ γ : ℝ}

theorem Seed.compact (h : Seed R q) : HasCompactSupport q :=
  HasCompactSupport.intro (isCompact_closedBall 0 R) (fun z hz =>
    h.support z (le_of_not_ge (fun h => hz (mem_closedBall_zero_iff.mpr h))))

theorem Seed.scaled_support (h : Seed R q) (α : ℝ) (hσ : 0 < σ)
    (z : Point) (hz : R / σ ≤ ‖z‖) : scaledSeed α σ q z = 0 := by
  have hs : R ≤ ‖σ • z‖ := by
    rw [norm_smul_of_nonneg hσ.le, mul_comm]
    exact (div_le_iff₀ hσ).mp hz
  rw [scaledSeed, h.support _ hs, mul_zero]

theorem Seed.scaled_even (h : Seed R q) (α σ : ℝ) (z : Point) :
    scaledSeed α σ q (-z) = scaledSeed α σ q z := by
  simp only [scaledSeed, smul_neg, h.even]

theorem Seed.scaled_range (h : Seed R q) (α : ℝ) (hσ : 0 < σ) (z : Point) :
    scaledSeed α σ q z ∈ Icc (0 : ℝ) (σ ^ (-α)) := by
  have hp := (Real.rpow_pos_of_pos hσ (-α)).le
  exact ⟨mul_nonneg hp (h.range _).1, mul_le_of_le_one_right hp (h.range _).2⟩

theorem Seed.scaled_center (h : Seed R q) (α σ : ℝ) :
    scaledSeed α σ q 0 = σ ^ (-α) := by
  rw [scaledSeed, smul_zero, h.plateau.self_of_nhds, mul_one]

theorem prefixField_zero (a : StripSpace.Parameters) (q : Field) (σ : ℝ)
    (x : a.enlarge.space) : prefixField a q σ x 0 = scaledSeed a.α σ q := by
  funext z
  simp [prefixField, block]

/-- Exact normalization of the flow, velocity and background of a trial. -/
def Family.zoomTrial (F : Family a.α C η T (trial a q σ))
    (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    Family a.α C η T (fun x => scaledSeed a.α σ q + rest a x 0) where
  v x := Core.zoom σ (F.v x)
  V x := Core.zoom σ (F.V x)
  Φ x := Core.zoom σ (F.Φ x)
  Ψ x := Core.zoom σ (F.Ψ x)
  flow := (F.zoom hσ hσ').flow
  background := (F.zoom hσ hσ').background
  law x t ht := by
    rw [← scaledSeed_trial a hσ q x]
    exact (F.zoom hσ hσ').law x t ht
  continuous_V := (F.zoom hσ hσ').continuous_V
  continuous_Φ := (F.zoom hσ hσ').continuous_Φ
  continuous_Ψ := (F.zoom hσ hσ').continuous_Ψ
  continuous_DV := (F.zoom hσ hσ').continuous_DV

/-- Normalization increases the radius of the physical first plateau by
the inverse length factor. No upper bound on σ is needed for this step. -/
theorem scaledSeed_plateau (α : ℝ) (hσ : 0 < σ) {Ψ : Velocity}
    (h : ∀ t ∈ Icc 0 T, ∀ z : Point, ‖z‖ ≤ 2 * γ → q (Ψ t z) = 1) :
    ∀ t ∈ Icc 0 T, ∀ z : Point, ‖z‖ ≤ 2 * (γ / σ) →
      scaledSeed α σ q (zoom σ Ψ t z) = σ ^ (-α) := by
  intro t ht z hz
  have hs : ‖σ • z‖ ≤ 2 * γ := by
    rw [norm_smul_of_nonneg hσ.le, mul_comm]
    rw [← mul_div_assoc] at hz
    exact (le_div_iff₀ hσ).mp hz
  rw [scaledSeed, zoom, smul_inv_smul₀ hσ.ne', h t ht _ hs, mul_one]

theorem Family.prefixField_zero_plateau (F : Family a.α C η T (trial a q σ))
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (x : a.enlarge.space)
    (h : ∀ t ∈ Icc 0 T, ∀ z : Point, ‖z‖ ≤ 2 * γ → q (F.Ψ x t z) = 1) :
    ∀ t ∈ Icc 0 T, ∀ z : Point, ‖z‖ ≤ 2 * (γ / σ) →
      prefixField a q σ x 0 ((F.zoomTrial hσ hσ').Ψ x t z) = σ ^ (-a.α) := by
  rw [prefixField_zero]
  exact scaledSeed_plateau a.α hσ h

theorem Family.observe_zero (F : Family a.α C η T (trial a q σ))
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (x : a.enlarge.space) :
    observe a.α (prefixField a q σ x 0) ((F.zoomTrial hσ hσ').Ψ x)
        ((F.zoomTrial hσ hσ').V x) = observe a.α q (F.Ψ x) (F.V x) := by
  rw [prefixField_zero]
  exact observe_scaledSeed a.α hσ q (F.Ψ x) (F.V x)

/-- At every level the finite sum and its remaining tail describe the same datum. -/
theorem Box.prefixField_rest (h : Box a) (q : Field) (σ : ℝ)
    (x : a.enlarge.space) (n : ℕ) :
    scaledSeed a.α σ q + rest a x 0 = prefixField a q σ x n + rest a x n := by
  funext z
  rw [Pi.add_apply, Pi.add_apply, h.rest_block x n z, prefixField, add_assoc]

theorem Family.zoomTrial_law (F : Family a.α C η T (trial a q σ))
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (h : Box a) (x : a.enlarge.space) (n : ℕ)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    let G := F.zoomTrial hσ hσ'
    G.v x t = Local.K a.α ((prefixField a q σ x n + rest a x n) ∘ G.Ψ x t) + G.V x t := by
  rw [← h.prefixField_rest]
  exact (F.zoomTrial hσ hσ').law x t ht

end Gsqg.Plane.Core
