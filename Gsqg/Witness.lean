module

public import Gsqg.Plateau
public import Gsqg.Shift
public import Gsqg.Lifetime

@[expose] public section

/-!
# The same witness in the outer argument and the conclusion

Section 7 combines the local theory with failure of universal survival.
The same element of the admissible set supplies all the initial properties.
-/

namespace Gsqg

open Set Plateau

/-- Negating universal survival yields a *single* element of the admissible
set. The lifespan bound survives subtraction of the mean of its own series.
In particular x need not be a fixed point of any map. -/
theorem witness_of_not_all_survive {X : Type*} {admissible : Set X}
    {α δ c C T : ℝ} {L threshold : ℕ → ℝ} (a : X → ℕ → ℝ) (q : X → ℕ → Field)
    (ht : LocalTheory α) (hα : α < 1) (hδ : 0 < δ) (hc : 0 < c)
    (hL : 1 < L 0) (hstep : ∀ n, L (n+1) = L n ^ (5 / 4 : ℝ))
    (hs : ∀ x ∈ admissible, StripBounds α δ c C L threshold (a x) (q x))
    (hT : 0 < T)
    (h : ¬∀ x ∈ admissible, ExistsThrough α (raw (a x) (q x)) T) :
    ∃ x ∈ admissible, ∃ t : ℝ, t ≤ T ∧
      BlowupAt α t (fun z => raw (a x) (q x) z - mean (raw (a x) (q x))) := by
  obtain ⟨x, hx, hle⟩ := Lifetime.failing_datum (fun x => raw (a x) (q x)) hT h
  refine ⟨x, hx, Lifetime.blowup_at_of_le ht
    (datum_of_strips hα hδ hc hL hstep (hs x hx)) ?_⟩
  rw [Shift.lifetime_centered]
  exact hle

end Gsqg
