module

public import Gsqg.Plane.Local.Basic
public import Gsqg.Transport
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A smooth weight transported by a velocity field
-/

@[expose] public section
noncomputable section
open Set
namespace Gsqg.Plane.Local

theorem Q_eq (x : Point) : Q x = 1 + ‖L x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg
    (fun i _ => sq_nonneg _)), Fin.sum_univ_two]
  simp [Q, add_assoc]

theorem Q_bounds (x : Point) : 1 + ‖x‖ ^ 2 ≤ Q x ∧ Q x ≤ 1 + 2 * ‖x‖ ^ 2 := by
  rw [Q, add_assoc]
  exact ⟨add_le_add_right (Transport.square_bounds x).1 _,
    add_le_add_right (Transport.square_bounds x).2 _⟩

theorem Q_triangle (x h : Point) : Q x ≤ (2 * Q h) * Q (x+h) := by
  have ht : ‖L x‖ ≤ ‖L (x+h)‖ + ‖L h‖ := by
    simpa only [map_add, add_sub_cancel_right] using norm_sub_le (L (x+h)) (L h)
  simp only [Q_eq]
  nlinarith [sq_nonneg (‖L (x+h)‖ - ‖L h‖), mul_nonneg (sq_nonneg ‖L (x+h)‖)
    (sq_nonneg ‖L h‖), pow_le_pow_left₀ (norm_nonneg _) ht 2]

theorem W_triangle (k : ℕ) (x h : Point) :
    W k x ≤ (2 * Q h) ^ k * W k (x+h) := by
  rw [W, W, ← mul_pow]
  exact pow_le_pow_left₀ (Q_pos x).le (Q_triangle x h) _

private theorem Q_rate (x v : Point) :
    |2 * x.1 * v.1 + 2 * x.2 * v.2| ≤ 2 * ‖v‖ * Q x := by
  have aux (a b : ℝ) (hb : ‖b‖ ≤ ‖v‖) : |2 * a * b| ≤ (1 + a ^ 2) * ‖v‖ := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ha : 2 * |a| ≤ 1 + a ^ 2 := by nlinarith [sq_nonneg (|a|-1), sq_abs a]
    exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add (aux _ _ (norm_fst_le v))
    (aux _ _ (norm_snd_le v))).trans ?_)
  rw [← add_mul, mul_comm (2 * ‖v‖), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold Q
  nlinarith [sq_nonneg x.1, sq_nonneg x.2]

/-- The same bound holds at both faces of the closed interval. -/
theorem W_along {S t : ℝ} {X : ℝ → Point} {v : Point} (k : ℕ)
    (hX : HasDerivWithinAt X v (Icc 0 S) t) :
    ∃ d : ℝ, HasDerivWithinAt (fun s => W k (X s)) d (Icc 0 S) t ∧
      |d| ≤ 2 * (k:ℝ) * ‖v‖ * W k (X t) := by
  have hf : HasDerivWithinAt (fun r => (X r).1) v.1 (Icc 0 S) t := by
    simpa using hX.hasFDerivWithinAt.fst.hasDerivWithinAt
  have hs : HasDerivWithinAt (fun r => (X r).2) v.2 (Icc 0 S) t := by
    simpa using hX.hasFDerivWithinAt.snd.hasDerivWithinAt
  have hd : HasDerivWithinAt (fun s => Q (X s))
      (2 * (X t).1 * v.1 + 2 * (X t).2 * v.2) (Icc 0 S) t := by
    simpa [Q] using! ((hf.fun_pow 2).const_add 1).fun_add (hs.fun_pow 2)
  refine ⟨_, hd.fun_pow k, ?_⟩
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, abs_mul, abs_of_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Q_pos _).le _)), W_succ]
    exact (mul_le_mul_of_nonneg_left (Q_rate _ _)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Q_pos _).le _))).trans_eq
        (by unfold W; ring)

end Gsqg.Plane.Local
