module

public import Gsqg.Plane.Recovery.TimeMaterial

/-!
# Sums of spatial increments and matrix differences

The center subtraction distributes over the whole finite prefix. The
spatial estimate is first order in H, whereas the matrix estimate has
one power of H from transport and one from the weighted mass.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Recovery.Time

open Core MovingFrame Scales

variable {α b C D : ℝ} {n : ℕ}

theorem finite_increment {m : ℕ → ℝ} {q : ℕ → Field} {f : Field}
    (hb : 0 < b) (hlog : 8 ≤ Real.log b) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hs : Local.K α f = ∑ i ∈ Finset.range (n+1), m i • Local.K α (q i))
    (z : Point) (hg : ∀ i ≤ n, ‖m i • relativeK α (q i) z‖ ≤ C * (D * H b i) * ‖z‖) :
    ‖relativeK α f z‖ ≤ 2 * C * (D * H b n) * ‖z‖ := by
  have he : relativeK α f z =
      ∑ i ∈ Finset.range (n+1), m i • relativeK α (q i) z := by
    rw [relativeK, hs, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      (smul_sub (m i) (Local.K α (q i) z) (Local.K α (q i) 0)).symm
  rw [he]
  have h (i : ℕ) (hi : i ≤ n) :
      ‖m i • relativeK α (q i) z‖ ≤ (C * D * ‖z‖) * H b i ^ 1 :=
    (hg i hi).trans_eq (by ring)
  exact (scale_sum (g := fun i => m i • relativeK α (q i) z)
    hb hlog (k := 1) le_rfl (by positivity : 0 ≤ C * D * ‖z‖) h).trans_eq (by ring)

/-- The source beyond the current index is a single tail. -/
theorem speed_with_tail {f g : Field} {V : Point → Point} {z : Point} {η : ℝ}
    (hη : η ≤ 1) (hV : ‖V z‖ ≤ η * ‖z‖)
    (hp : ‖relativeK α f z‖ ≤ 2 * C * (D * H b n) * ‖z‖)
    (ht : ‖relativeK α g z‖ ≤ C * (D * H b n) * ‖z‖) :
    ‖(relativeK α f + V + relativeK α g) z‖ ≤ (3 * (C * D) + 1) * H b n * ‖z‖ := by
  have hv : ‖V z‖ ≤ H b n * ‖z‖ := hV.trans
    (mul_le_mul_of_nonneg_right (hη.trans (one_le_H b n)) (norm_nonneg _))
  rw [Pi.add_apply, Pi.add_apply]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  exact (add_le_add (add_le_add hp hv) ht).trans_eq (by ring)

/-- Sum the material estimates and the rate of the exterior gradient. -/
theorem finite_rate {B η : ℝ} {t s : ℝ} {A E : Mat} {U W : ℕ → Mat}
    (hb : 0 < b) (hlog : 8 ≤ Real.log b) (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hη : η ≤ 1) (hV : ‖A-E‖ ≤ η * |t-s|)
    (hg : ∀ i ≤ n, ‖U i - W i‖ ≤ C * (B * H b i) * (D * H b i) * |t-s|) :
    ‖(A + ∑ i ∈ Finset.range (n+1), U i) - (E + ∑ i ∈ Finset.range (n+1), W i)‖ ≤
      (2 * (C * B * D) + 1) * H b n ^ 2 * |t-s| := by
  have h (i : ℕ) (hi : i ≤ n) :
      ‖U i - W i‖ ≤ (C * B * D * |t-s|) * H b i ^ 2 :=
    (hg i hi).trans_eq (by ring)
  have hsum := scale_sum (g := fun i => U i - W i) hb hlog (k := 2) (by norm_num)
    (by positivity : 0 ≤ C * B * D * |t-s|) h
  have hv : ‖A - E‖ ≤ H b n ^ 2 * |t-s| := hV.trans (mul_le_mul_of_nonneg_right
    (hη.trans (one_le_pow₀ (one_le_H b n))) (abs_nonneg _))
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  exact (norm_add_le _ _).trans ((add_le_add hv hsum).trans_eq (by ring))

end Gsqg.Plane.Recovery.Time
