module

public import Gsqg.Plane.Exterior.Assembly
public import Gsqg.Plane.Exterior.General
public import Gsqg.Plane.Exterior.Locality

/-!
# The selected trial also satisfies spatial separation

The derivative bound may depend on the selected initial profiles. It is
uniform over all times covered by any shorter smooth solution. All radii
refer to the initial normalization.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Exterior
open Local

variable {α : ℝ}

def LocalizedTransfer (α C : ℝ) : Prop :=
  ∀ A : Core.EvenCore α C, ∃ R₁ ε : ℝ, 0 < R₁ ∧ 0 < ε ∧
    ∀ R : ℝ, R₁ ≤ R → ∀ G₁ G₂ : A.X → Data,
      Continuous G₁ → Continuous G₂ →
      (∀ x, Ready α R ε (G₁ x)) → (∀ x, Ready α R ε (G₂ x)) →
      ∃ x, (¬ ExistsThrough α (A.f x + G₁ x + G₂ x) A.T) ∧
        ∃ B : ℝ, 0 < B ∧ ∀ S θ u, S ≤ A.T → Solves α (A.f x + G₁ x + G₂ x) S θ u →
          Separated S (A.f x) (G₁ x + G₂ x) (R/2) (R/2) B 0 u

theorem exists_localized_transfer (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ LocalizedTransfer α C := by
  obtain ⟨C,hC,hA⟩ := exists_spatial ha hu
  obtain ⟨B,_,hB⟩ := exists_temporal ha hu
  refine ⟨C,hC,?_⟩
  intro A
  obtain ⟨R₁,ε,D,hr,he,hw⟩ := choose_parameters (T := A.T) ha A.small.1 A.R B
  refine ⟨R₁,ε,hr,he,?_⟩
  intro R hR G J hg hj hG hJ
  obtain ⟨hs,w⟩ := hw R hR
  obtain ⟨x,hx⟩ := failed_trial ha hu hC hA hB A hs w G J hg hj hG hJ
  obtain ⟨m,l,n,k,a⟩ := inputs_of_ready A x hs (hG x) (hJ x)
  have hl := a.first.lpos
  have hk := a.second.lpos
  exact ⟨x,hx,4*l+4*k,by positivity,fun _ _ _ => a.separated ha hu w.toWindow⟩

namespace General

def LocalizedTransfer (α C : ℝ) : Prop :=
  ∀ A : Core.General.Bundle α C, ∃ R₁ ε : ℝ, 0 < R₁ ∧ 0 < ε ∧
    ∀ R : ℝ, R₁ ≤ R → ∀ G₁ G₂ : A.X → Data,
      Continuous G₁ → Continuous G₂ →
      (∀ x, Ready α R ε (G₁ x)) → (∀ x, Ready α R ε (G₂ x)) →
      ∃ x, (¬ ExistsThrough α (A.f x + G₁ x + G₂ x) A.T) ∧
        ∃ B : ℝ, 0 < B ∧ ∀ S θ u, S ≤ A.T → Solves α (A.f x + G₁ x + G₂ x) S θ u →
          Separated S (A.f x) (G₁ x + G₂ x) (R/2) (R/2) B 0 u

theorem exists_localized_transfer (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ LocalizedTransfer α C := by
  obtain ⟨C,hC,hA⟩ := exists_spatial ha hu
  obtain ⟨B,_,hB⟩ := exists_temporal ha hu
  refine ⟨C,hC,?_⟩
  intro A
  obtain ⟨R₁,ε,D,hr,he,hw⟩ := choose_parameters (T := A.T) ha A.small.1 A.R B
  refine ⟨R₁,ε,hr,he,?_⟩
  intro R hR G J hg hj hG hJ
  obtain ⟨hs,w⟩ := hw R hR
  obtain ⟨x,hx⟩ := failed_trial ha hu hC hA hB A hs w G J hg hj hG hJ
  obtain ⟨m,l,n,k,a⟩ := inputs_of_ready A x hs (hG x) (hJ x)
  have hl := a.first.lpos
  have hk := a.second.lpos
  exact ⟨x,hx,4*l+4*k,by positivity,fun _ _ _ => a.separated ha hu w.toWindow⟩

end General
end Gsqg.Plane.Exterior
