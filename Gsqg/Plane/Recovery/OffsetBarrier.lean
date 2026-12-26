module

public import Gsqg.Recurrence

/-!
# A pointwise comparison barrier on the moving layers

A single barrier controls both the error and the escaped scalar after
multiplication by the vertical weight. Its prefactor pays for the size
of the first rectangle and the inhomogeneous strip error.
-/

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Gsqg.Plane.Recovery.Offset

def barrier (S D E Λ : ℝ) (i : ℕ) (t : ℝ) :=
  ((1 + S) * (1 + 2*D)) * exp (exp 2 * Λ * t - 2 * min (i:ℝ) E)

namespace barrier

variable {S D E Λ t γ c : ℝ} {i : ℕ}

theorem nonneg (hs : 0 ≤ S) (hd : 0 ≤ D) :
    0 ≤ barrier S D E Λ i t := by unfold barrier; positivity

theorem continuous (S D E Λ : ℝ) (i : ℕ) : Continuous (barrier S D E Λ i) := by
  unfold barrier
  fun_prop

theorem base (hs : 0 ≤ S) (hd : 0 ≤ D) (he : 0 ≤ E) (hl : 0 ≤ Λ) (ht : 0 ≤ t) :
    1 + 2*D ≤ barrier S D E Λ 0 t := by
  rw [barrier,Nat.cast_zero,min_eq_left he,mul_zero,sub_zero]
  refine le_trans (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 1+S))
    (le_mul_of_one_le_right (by positivity) ?_)
  exact one_le_exp_iff.mpr (by positivity)

theorem step (hd : 0 ≤ D) (hl : 0 ≤ Λ) (ht : t ∈ Icc 0 S) (i : ℕ) :
    (1+t) * ((1+2*D)*exp (-2*E)) + Λ * (∫ r in (0:ℝ)..t, barrier S D E Λ i r) ≤
      barrier S D E Λ (i+1) t := by
  have hs := ht.1.trans ht.2
  let a := fun r : ℝ => exp (exp 2 * Λ * r - 2 * min (i:ℝ) E)
  have ha : Continuous a := by unfold a; fun_prop
  have h := Recurrence.step ht.1 hl rfl (Recurrence.penalty_step E i)
    (mul_le_mul_of_nonneg_left (min_le_right _ E) zero_le_two)
    (ha.intervalIntegrable 0 t) (fun _ _ => le_rfl)
  unfold barrier
  rw [intervalIntegral.integral_const_mul]
  calc
    _ ≤ (1+S) * ((1+2*D)*exp (-2*E)) + Λ * (((1+S)*(1+2*D)) *
        (∫ r in (0:ℝ)..t, a r)) :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith [ht.2]) (by positivity)) le_rfl
    _ = ((1+S)*(1+2*D)) * (exp (-2*E) + Λ * (∫ r in (0:ℝ)..t, a r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem final_bound (hl : 0 ≤ Λ)
    (horizon : exp 2 * Λ * S ≤ E) (hsize : (1+S)*(1+2*D) ≤ exp (E/2))
    (ht : t ≤ S) : barrier S D E Λ ⌈E⌉₊ t ≤ exp (-E/2) := by
  rw [barrier,min_eq_right (Nat.le_ceil E)]
  refine (mul_le_mul_of_nonneg_right hsize (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [horizon,mul_le_mul_of_nonneg_left ht (show 0 ≤ exp 2 * Λ by positivity)]

theorem final_cost (hs : 0 ≤ S) (hγ : 0 < γ)
    (hscale : 2*c ≤ γ*Λ) (horizon : exp 2 * Λ * S ≤ E) :
    S * (c * exp (-E/2)) < γ/2 := by
  have he : 2 * S * c < γ * exp (E/2) := by
    calc
      _ ≤ γ * (Λ*S) := by linarith only [mul_le_mul_of_nonneg_left hscale hs]
      _ < γ * exp (E/2) := by
        apply mul_lt_mul_of_pos_left _ hγ
        by_cases h : 0 ≤ Λ*S
        · linarith only [add_one_le_exp (E/2),horizon,
            mul_le_mul_of_nonneg_right (show 2 ≤ exp 2 by linarith [add_one_le_exp 2]) h]
        · exact (lt_of_not_ge h).trans (exp_pos _)
  rw [neg_div,exp_neg,← mul_assoc,← div_eq_mul_inv]
  exact (div_lt_iff₀ (exp_pos _)).mpr (by linarith only [he])

end barrier

end Gsqg.Plane.Recovery.Offset
