module

public import Gsqg.Plane.Core.Basic

/-!
# Choosing the box of physical trial data

At one threshold on the first scale, all ordinary profiles fit inside
half a period cell and their combined amplitude is at most one. These
bounds hold for the entire enlarged compact set.
-/

@[expose] public section
noncomputable section

open Filter Real
open scoped Topology

namespace Gsqg.Plane.Core.Box

variable {α c C : ℝ}

/-- The physical box and all amplitude assignments are admissible with the
same choices of threshold, independently of all derivative budgets. -/
theorem scales_and_data {l : ℝ} (hα : 0 < α) (hα' : α < 1)
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 1 ≤ C) (hl : 0 < l) (u : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ lam, l ≤ lam → lam ≤ u → ∀ (threshold : ℕ → ℝ),
      threshold 0 = 0 → ∀ R B,
        let a := StripData.baseParameters α (α*c/2) (2*α*C) b lam
          (FirstScale.waveCount α b) threshold R B
        Box a ∧ StripMap.Ready a c C := by
  have hp : 0 < α*c/2 := by positivity
  obtain ⟨l₁,h₁⟩ := eventually_atTop.mp
    ((Plateau.horizontal_tendsto hα').eventually (gt_mem_nhds (half_pos pi_pos)))
  obtain ⟨l₂,h₂⟩ := eventually_atTop.mp
    (Plateau.vertical_tendsto.eventually (gt_mem_nhds (half_pos pi_pos)))
  filter_upwards [StripMap.scales_and_data hα hα' hc hc' hC hl u,
    eventually_gt_atTop 1, eventually_ge_atTop l₁, eventually_ge_atTop l₂,
    Widths.first_tail zero_lt_one hp 0] with b hd hb hb₁ hb₂ ht
  intro lam hlow hhigh threshold hz R B
  obtain ⟨hs,hr⟩ := hd lam hlow hhigh threshold hz R B
  refine ⟨⟨hs,?_,hα,hα',hb,Scales.L_succ b,?_,hp⟩,hr⟩
  · intro n
    have hs' := Scales.initial_le_L hb.le n
    exact max_le (h₁ _ (hb₁.trans hs')).le (h₂ _ (hb₂.trans hs')).le
  · intro x
    have h := (hs.tails x 0).2.1.trans (ht 1 (by simp))
    simpa only [Nat.zero_add,Nat.add_comm 1,StripSpace.Parameters.amplitude] using h

/-- The auxiliary frequency only parametrizes the unused first coordinate.
Fix it to one, with the standard integer period count. -/
theorem chosen (hα : 0 < α) (hα' : α < 1)
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 1 ≤ C) :
    ∀ᶠ b : ℝ in atTop, ∀ (threshold : ℕ → ℝ), threshold 0 = 0 → ∀ R B,
      let a := StripData.baseParameters α (α*c/2) (2*α*C) b 1
        (FirstScale.waveCount α b) threshold R B
      Box a ∧ StripMap.Ready a c C := by
  filter_upwards [scales_and_data hα hα' hc hc' hC zero_lt_one 1] with b hb
  exact hb 1 le_rfl le_rfl

end Gsqg.Plane.Core.Box
