module

public import Gsqg.SmoothTopology
public import Gsqg.FlowTorus
public import Gsqg.Reflection

@[expose] public section

/-!
# Smooth local well-posedness and passive transport (ou:local)

The topology on D is induced by all ordered spatial derivatives on the
closed period cell. The output topology is the compact-open topology on
paths with values in D. Positive horizons use the full closed solution
predicate. For horizon zero we use the trace of a positive solution.
-/

namespace Gsqg

open Set SmoothTopology

/-- One statement for the three parts of Lemma 6.3. -/
theorem ou_local {α : ℝ} (hα : 0 < α) (h1 : α < 1) :
    LocalTheory α ∧
    (∀ S : ℝ, 0 < S → IsOpen (domain α S) ∧
      ∃ F : C(Input α S, Output S), ∀ z y, Represents z y ↔ y = F z) ∧
    (domain α 0 = univ ∧ ∃ F : C(Input α 0, Output 0),
      ∀ z, ∃ S : ℝ, ∃ θ v q, Solves α z.1.val.val S θ v ∧
        PicardEnergy.Step α S z.2.val θ q v ∧
        ∀ t : Icc (0 : ℝ) 0, ((F z).1 t).val = θ t ∧ ((F z).2 t).val = q t) ∧
    (∀ (S : ℝ) (f g : Field) (θ q : Path) (u : Velocity) (h : Solves α f S θ u),
      PicardEnergy.Step α S g θ q u →
      (∀ x, f (-x) = f x) → (∀ x, g (-x) = g x) →
      (∀ t ∈ Icc 0 S, ∀ x, θ t (-x) = θ t x ∧ q t (-x) = q t x ∧ u t (-x) = -u t x) ∧
      ∀ a b : Icc 0 S, Transport.flow h a b 0 = 0) := by
  refine ⟨LocalTheory.local_theory hα h1, fun _ hS => solution_map hα h1 hS,
    solution_map_zero hα h1, ?_⟩
  intro S f g θ q u h hp hf hg
  refine ⟨?_, Reflection.origin_fixed h1.le h hf⟩
  intro t ht x
  obtain ⟨he,ho⟩ := Reflection.symmetry h1.le h hf ht x
  exact ⟨he, Reflection.passive_even h1.le h hf hp.smooth hp.transport
    (hp.initial.symm ▸ hg) ht x, ho⟩

end Gsqg
