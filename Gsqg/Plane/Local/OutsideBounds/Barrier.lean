module

public import Gsqg.Plane.Local.Weighted
public import Gsqg.Plane.Local.Dependence

/-!
# A weighted derivative bound for the exterior component

An individual Schwartz path gives a finite discounted bound. If `M` is the
least such bound, the characteristic argument can be applied with threshold
`max D (M / 2)`. At this threshold the global jets cost at most twice the
value on the current characteristic. This lets the top derivative of the
nonlocal velocity enter the estimate linearly.
-/

@[expose] public section
noncomputable section

open Set Gsqg.MixedDeriv
open scoped ContDiff

namespace Gsqg.Plane.Local.Outside

variable {S B C D L T M : ℝ} {k m : ℕ} {a b : Path} {v : Velocity} {f : Field}

private def Admissible (S B : ℝ) (k m : ℕ) (b : Path) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ t ∈ Icc 0 S, ∀ p : Word, p.length ≤ m → ∀ x,
    W k x * |J p b t x| * Real.exp (-B * t) ≤ M

private theorem least_bound (hB : 0 ≤ B)
    (hm : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 S, AtMost k m (b t) M) :
    ∃ M : ℝ, Admissible S B k m b M ∧ ∀ E, Admissible S B k m b E → M ≤ E := by
  let P := {M : ℝ | Admissible S B k m b M}
  have hn : P.Nonempty := by
    obtain ⟨M,hM,h⟩ := hm
    refine ⟨M,hM,fun t ht p hp x => ?_⟩
    have he := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) ht.1)
    exact (mul_le_of_le_one_right (mul_nonneg (W_nonneg _ _) (abs_nonneg _)) he).trans
      (h t ht p hp x)
  have h₀ : ∀ y ∈ P, (0 : ℝ) ≤ y := fun _ h => h.1
  refine ⟨sInf P, ⟨le_csInf hn h₀, ?_⟩, fun _ h => csInf_le ⟨0,h₀⟩ h⟩
  exact fun t ht p hp x => le_csInf hn fun _ h => h.2 t ht p hp x

/-- Growth rate used for the weighted transport comparison. -/
def growth (k m : ℕ) (L : ℝ) : ℝ := 2 * (k : ℝ) * L + 2 ^ (m+1) * L + 1

theorem growth_nonneg (k m : ℕ) (hL : 0 ≤ L) : 0 ≤ growth k m L := by
  unfold growth
  positivity

private theorem remove_discount (hB : 0 ≤ B) (hS : S ≤ T)
    (h : Admissible S B k m b D) :
    ∀ t ∈ Icc 0 S, AtMost k m (b t) (D * Real.exp (B * T)) := by
  intro t ht p hp x
  have hx := h.2 t ht p hp x
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv] at hx
  exact ((div_le_iff₀ (Real.exp_pos _)).mp hx).trans (mul_le_mul_of_nonneg_left
    (Real.exp_monotone (mul_le_mul_of_nonneg_left (ht.2.trans hS) hB)) h.1)

/-- At a possible excess we use the local estimate `R` on this trajectory
and the global unweighted estimate `2 * R` over the entire plane. -/
theorem absorb (h : Step C S f a b v) (hS : S ≤ T) (hL : 0 ≤ L)
    (hv : ∀ t ∈ Icc 0 S, ∀ x, ‖v t x‖ ≤ L)
    (hD : 1 ≤ D) (hf : AtMost k m f D)
    (hm : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 S, AtMost k m (b t) M)
    (hprod : ∀ t ∈ Icc 0 S, ∀ x, ∀ R : ℝ, 1 ≤ R → AtMost 0 m (b t) (2*R) →
      (∀ q : Word, q.length ≤ m → W k x * |J q b t x| ≤ R) →
      ∀ i j : Word, i.length + j.length ≤ m + 1 → 0 < i.length → 0 < j.length →
        W k x * |J i b t x| * ‖jet j (v t) x‖ ≤ L * R) :
    ∀ t ∈ Icc 0 S, AtMost k m (b t) (D * Real.exp (growth k m L * T)) := by
  let B := growth k m L
  have hB : 0 ≤ B := growth_nonneg _ _ hL
  obtain ⟨M,hM,hmin⟩ := least_bound hB hm
  let E := max D (M / 2)
  have hDE : D ≤ E := le_max_left _ _
  have hE := (zero_le_one.trans hD).trans hDE
  have hF : AtMost k m f E := fun p hp x => (hf p hp x).trans hDE
  have hnew : Admissible S B k m b E := by
    refine ⟨hE,h.weighted_jets hL hE hF hv rfl ?_⟩
    intro t ht x R hR htop hnow
    have he := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) ht.1)
    have h₁ := ((hD.trans hDE).trans htop).trans (mul_le_of_le_one_right hR he)
    refine hprod t ht x R h₁ ?_ hnow
    intro p hp y
    refine (mul_le_mul_of_nonneg_right (W_mono (Nat.zero_le k) y) (abs_nonneg _)).trans ?_
    apply le_of_mul_le_mul_right _ (Real.exp_pos (-B * t))
    have hhalf : M / 2 ≤ R * Real.exp (-B * t) := (le_max_right _ _).trans htop
    exact (hM.2 t ht p hp y).trans (by linarith only [hhalf])
  have hMD : M ≤ D := by
    rcases le_max_iff.mp (hmin E hnew) with hu | hu
    · exact hu
    · linarith only [hu,hD]
  exact remove_discount hB hS
    ⟨zero_le_one.trans hD, fun t ht p hp x => (hM.2 t ht p hp x).trans hMD⟩

end Gsqg.Plane.Local.Outside
