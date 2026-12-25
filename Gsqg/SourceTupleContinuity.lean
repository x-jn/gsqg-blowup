module

public import Gsqg.SourceTail
public import Gsqg.SlowContinuous

@[expose] public section

/-!
# Time dependence of the source multipliers in Lemma 5.8

At fixed integer frequencies use the joint continuity of the integrated
jets, with the same cutoff for all times. This keeps the top derivative
on the input jet and treats zero slots before any output projection.
-/

noncomputable section
open Set
open scoped Gsqg.GraphFront

namespace Gsqg.SourceTupleContinuity
open SourceTail (J)
open Weighted (Front both)

variable {α : ℝ} (ha : 0 < α) (h1 : α < 1) (F : Front) (he : F.ε ≤ 1/10)

/-- Both the truncated and the full multiplier are jointly continuous in the
scale and in all input jets, including at a zero input frequency. -/
theorem atom_apply {X : Type*} [TopologicalSpace X] {κ : X → ℝ}
    (hk : Continuous κ) (hp : ∀ s, 0 ≤ κ s)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hb : ∀ r, |χ r| ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (t : Fin n → ℤ) {A : X → Fin n → J F 1}
    (hA : Continuous A) :
    Continuous fun s => SourceTuple.atom F he ha h1 (κ s) (hp s) χ hχ hb n t (A s) := by
  let P := fun s => SourceTuple.family F he ha h1 (κ s) (hp s) χ hχ hb hn (A s)
  let k : X → Fin n → ℝ := fun _ i => (t i : ℝ)
  apply (SlowContinuous.continuous (α := α) (χ := χ) (c := HeatKernel.coefficient α)
    (q := GraphFront.signed F) P k (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) hk continuous_const (fun i => (continuous_apply i).comp hA)).congr
  intro s
  exact (SourceTuple.atom_eq F he ha h1 (κ s) (hp s) χ hχ hb hn t (A s)).symm

/-- The actual finite-strip tuple in the first nonlinear term of r₅. -/
theorem finite_apply (d : ℝ) {κ : ℝ → ℝ} {a : ℝ}
    (hk : ContinuousOn κ (Icc a 0)) (hp : ∀ s ∈ Icc a 0, 0 < κ s)
    {n : ℕ} (hn : 2 ≤ n) (t : Fin n → ℤ) {A : ℝ → Fin n → J F 1}
    (hA : ContinuousOn A (Icc a 0)) :
    ContinuousOn (fun s => SourceTail.finite ha h1 F he d (κ s) n t (A s)) (Icc a 0) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (atom_apply ha h1 F he (continuousOn_iff_continuous_domRestrict.mp hk)
    (fun s => (hp s s.property).le) (fun r => GevreyBump.ρ (r/d))
    (SourceTuple.cut_measurable d GevreyBump.measurable)
    (SourceTuple.cut_bound d GevreyBump.range) hn t
    (continuousOn_iff_continuous_domRestrict.mp hA)).congr
  intro s
  simp only [domRestrict_apply, SourceTail.finite, dite_eq_left (hp s s.property).le]
  rfl

/-- At a tuple of arbitrary length the arguments are sampled at their
own signed frequencies. No hypothesis on the summed output is needed. -/
theorem finite_symbol (d : ℝ) {κ : ℝ → ℝ} {a : ℝ}
    (hk : ContinuousOn κ (Icc a 0)) (hp : ∀ s ∈ Icc a 0, 0 < κ s)
    {u : ℝ → ℤ → J F 1} (hu : ∀ k, ContinuousOn (fun s => u s k) (Icc a 0))
    (i : SourceTail.Index) :
    ContinuousOn (fun s => SourceTail.symbol (SourceTail.finite ha h1 F he d (κ s))
      (u s) i) (Icc a 0) := by
  exact finite_apply ha h1 F he d hk hp (Nat.le_add_left 2 i.1) i.2
    (A := fun s j => u s (i.2 j)) (continuousOn_pi.mpr (fun j => hu (i.2 j)))

end Gsqg.SourceTupleContinuity
