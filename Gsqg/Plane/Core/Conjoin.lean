module

public import Gsqg.Plane.Core.Choose
public import Gsqg.Plane.Core.Selected

/-!
# Matching the three scale thresholds

The first wave, ordinary selection and comparison may have different
constant ranges. The stretching constants are chosen for their common
bounds. The physical contraction is performed only after all three
thresholds have been met.
-/

@[expose] public section
noncomputable section

open Set Filter

namespace Gsqg.Plane.Core

open OuterProfile (Schedule)

/-- Uniform ordinary selection with a common compact storage space. -/
def OrdinaryStatement (α : ℝ) : Prop :=
  ∃ β cₐ Cₐ lₐ uₐ : ℝ, 0 ≤ β ∧ 0 < cₐ ∧ cₐ ≤ Cₐ ∧ 0 < lₐ ∧ lₐ ≤ uₐ ∧
  ∀ {cA CA lo hi c C τ γ CV Cw : ℝ}, cA ≤ cₐ → Cₐ ≤ CA → lo ≤ lₐ → uₐ ≤ hi →
    0 < c → c ≤ 1 → 1 ≤ C → 0 < τ → 0 < γ → 1 ≤ CV → 2 ≤ Cw →
    ∃ (s : Schedule) (D : ℕ → ℝ), ∀ᶠ b : ℝ in atTop,
      let p := Plan.mk b τ γ c C cA CA lo hi β (((α*c/2)/2)/16) CV Cw
      let a := p.store α s D
      p.Ready a → ∀ n, Nonempty (Selected p a n)

/-- Uniformity over the physical plans for the given exponent. -/
def RecoveryStatement (α : ℝ) : Prop :=
  ∀ {γ K : ℝ}, 0 < γ → γ ≤ 1/16 → 1 ≤ K →
    ∃ CV₀ : ℝ, 1 ≤ CV₀ ∧ ∀ {CV Cw c C : ℝ},
      CV₀ ≤ CV → 2 ≤ Cw → 0 < c → 1 ≤ C →
      ∀ᶠ b : ℝ in atTop, ∀ p : Plan,
        p.b = b → p.γ = γ → p.CV = CV → p.Cw = Cw → p.c = c → p.C = C →
        Recovery.Ready α K p

set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

theorem core_of_strips {α K : ℝ} (ha : 0 < α) (hu : α < 1) (hK : 1 ≤ K)
    (hs : SeedStatement α) (ho : OrdinaryStatement α)
    (hr : RecoveryStatement α) : Nonempty (EvenCore α K) := by
  obtain ⟨c₁,C₁,l₁,u₁,τ₀,γ,hc₁,hC₁,hl₁,hu₁,ht₀,hg,hg',hseed⟩ := hs
  obtain ⟨β,c₂,C₂,l₂,u₂,hβ,hc₂,hC₂,hl₂,hu₂,hselect⟩ := ho
  let cA := min c₁ c₂
  let CA := max C₁ C₂
  let lo := min l₁ l₂
  let hi := max u₁ u₂
  have hcA : 0 < cA := lt_min hc₁ hc₂
  have hCA : 0 < CA := (hc₁.trans_le hC₁).trans_le (le_max_left _ _)
  have hlo : 0 < lo := lt_min hl₁ hl₂
  have hlh : lo ≤ hi := (min_le_left _ _).trans (hu₁.trans (le_max_left _ _))
  have hhi := hlo.trans_le hlh
  let τ := min τ₀ (Stretch.window hi)
  have ht : 0 < τ := lt_min ht₀ (by unfold Stretch.window; positivity)
  obtain ⟨c,C,hc,hc',hC,hplan⟩ := Plan.choose ha hu hcA hCA hlo hlh hβ
  let c₀ := ((α*c/2)/2)/16
  have h₀ : 0 < c₀ := by unfold c₀; positivity
  obtain ⟨CV,hv,hrec⟩ := hr hg hg' hK
  obtain ⟨s,D,hord⟩ := hselect (cA := cA) (CA := CA) (lo := lo) (hi := hi)
    (min_le_right _ _) (le_max_right _ _) (min_le_right _ _) (le_max_right _ _)
    hc hc' hC ht hg hv le_rfl
  have hp := hplan ht (min_le_right _ _) hg hg' h₀ le_rfl hv le_rfl
  have hs := hseed τ ⟨ht,min_le_left _ _⟩ K hK
  have hr := hrec le_rfl le_rfl hc hC
  obtain ⟨b,hd,hstrip,hfirst,hrecover⟩ := (hp.and (hord.and (hs.and hr))).exists
  let p := Plan.mk b τ γ c C cA CA lo hi β c₀ CV 2
  let a := p.store α s D
  have hready : p.Ready a := hd s D
  obtain ⟨η,ε,hη,hη',he,⟨r⟩⟩ := hfirst
  refine core_of_plan hready hK r ⟨hη,hη'⟩ he (min_le_left _ _) (le_max_left _ _)
    (min_le_left _ _) (le_max_left _ _) ?_
  exact Later.of_selected hready (hrecover p rfl rfl rfl rfl rfl rfl) (hstrip hready)

end Gsqg.Plane.Core
