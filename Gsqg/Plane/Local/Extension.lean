module

public import Gsqg.Plane.Local.Solution

/-!
# Continuation by a weighted first derivative bound

The solution can be restarted at a point strictly to the left of a
proposed terminal time. A bound along any cofinal sequence suffices.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ENNReal

namespace Gsqg.Plane.Local

variable {α T M : ℝ} {f : Data} {θ : ScalarPath} {u : VectorPath}

def RegularBefore (α : ℝ) (f : Data) (T : ℝ) (θ : ScalarPath) (u : VectorPath) : Prop :=
  ∀ S : ℝ, 0 < S → S < T → Solves α f S θ u

theorem regular_before (h : Maximal α f θ u) (hT : 0 < T)
    (he : lifetime α f = ENNReal.ofReal T) : RegularBefore α f T θ u :=
  fun S hS hST => h.solves S hS ((ENNReal.ofReal_lt_ofReal_iff hT).mpr hST |>.trans_eq he.symm)

/-- A positive closed lifetime can be prolonged from any restart time
sufficiently close to the right endpoint. -/
theorem continue_of_cofinal_weight (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : RegularBefore α f T θ u) (hM : 0 ≤ M)
    (hbnd : ∀ r < T, ∃ s, r < s ∧ s < T ∧ AtMost 2 1 (pull (θ s)) M) :
    ∃ R, T < R ∧ ExistsThrough α f R := by
  obtain ⟨C, hC, ho⟩ := K_bound ha hb
  have hc := zero_le_one.trans hC
  have hδ := duration_pos hc hM
  obtain ⟨s, hs, hst, hsM⟩ := hbnd _ (max_lt hT (sub_lt_self T hδ))
  obtain ⟨hs0, hδs⟩ := max_lt_iff.mp hs
  obtain ⟨S, hsS, hST⟩ := exists_between hst
  have he := exists_through ha hb hc ho hM hδ le_rfl hsM
  exact ⟨s + duration C M, by linarith,
    extend_from_interior (fun a b => unique_closed ha hb a b)
      (h S (hs0.trans hsS) hST) hs0.le hsS (by linarith) he⟩

theorem continue_of_weight (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : RegularBefore α f T θ u) (hM : 0 ≤ M)
    (hbnd : ∀ s : ℝ, 0 < s → s < T → AtMost 2 1 (pull (θ s)) M) :
    ∃ R, T < R ∧ ExistsThrough α f R := by
  apply continue_of_cofinal_weight ha hb hT h hM
  intro r hr
  obtain ⟨s, hs, hst⟩ := exists_between (max_lt hr hT)
  obtain ⟨hrs, hs0⟩ := max_lt_iff.mp hs
  exact ⟨s,hrs,hst,hbnd _ hs0 hst⟩

theorem no_continuation (h : Maximal α f θ u)
    (he : lifetime α f = ENNReal.ofReal T) :
    ¬ ∃ R, T < R ∧ ExistsThrough α f R := by
  rintro ⟨R,hTR,hR⟩
  exact (h.extendible R hR).not_ge (he.le.trans (ENNReal.ofReal_le_ofReal hTR.le))

/-- In particular the first weighted norm eventually exceeds every
fixed finite level at a finite maximal time. -/
theorem weight_exceeds (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) (he : lifetime α f = ENNReal.ofReal T)
    (hM : 0 ≤ M) : ∃ r < T, ∀ s ∈ Ioo r T, ¬ AtMost 2 1 (pull (θ s)) M := by
  by_contra! h'
  apply no_continuation h he
  refine continue_of_cofinal_weight ha hb hT (regular_before h hT he) hM ?_
  intro r hr
  obtain ⟨s, hs, hsM⟩ := h' r hr
  exact ⟨s, hs.1, hs.2, hsM⟩

end Gsqg.Plane.Local
