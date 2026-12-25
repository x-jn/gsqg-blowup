module

public import Gsqg.WaveTame

@[expose] public section

/-!
# A single real frequency tuple in the slow background

All input slots in the slow profile carry the full mixed first horizontal
moment and the same vertical regularity. Counting Leibniz multiplicities
before frequency integration gives a bound valid also on the integer atoms.
-/

noncomputable section

open Finset

namespace Gsqg.SlowCoefficient

open ModeIntegral ModeCount

variable {n m : ℕ} {E : Set ℝ} [CompactSpace E]

/-- The coefficient depends on the profile, kernel normalization and order.
It is uniform in the cutoff, scale, frequencies and arity. -/
def constant (α c : ℝ) (q : ℝ → ℂ) (m : ℕ) : ℝ :=
  ((m : ℝ) + 1) * 2^(m+1) * WaveTame.lowerEnvelope α c q m

theorem constant_nonneg (α c : ℝ) (q : ℝ → ℂ) (m : ℕ) : 0 ≤ constant α c q m :=
  mul_nonneg (by positivity) (WaveTame.lowerEnvelope_nonneg ..)

/-- At degree r there are (n+1)^r vertical assignments, with one extra
choice among n+1 possibilities for the horizontal derivative. -/
theorem count (hn : 1 ≤ n) (m : ℕ) :
    (∑ a ∈ through (Fin n) m, ∑ _u : Option (Fin n), ModeCount.multiplicity a) ≤
      (m+1) * 2^(m+1) * n^(m+1) := by
  rw [sum_comm, sum_const, card_univ, Fintype.card_option, Fintype.card_fin,
    smul_eq_mul, sum_through]
  simp only [degree_mass, Fintype.card_fin]
  calc
    _ ≤ (n+1) * ∑ _r ∈ range (m+1), (n+1)^m :=
      Nat.mul_le_mul_left _ (sum_le_sum fun _ hr =>
        Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hr)))
    _ = (m+1) * (n+1)^(m+1) := by rw [sum_const, card_range, smul_eq_mul, pow_succ]; ring
    _ ≤ (m+1) * (2*n)^(m+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [mul_pow, mul_assoc]

variable (P : Family (Fin n) E m) (k : Fin n → ℝ)

/-- No input requires more than the full m-jet. A paid slot gains one
derivative in the kernel bound but its assigned order is strictly below m. -/
theorem term {a : Index (Fin n)} (ha : a ∈ through (Fin n) m) (u : Option (Fin n)) :
    WaveTame.charge P k a u ≤
      (∏ i, ((1 + P.lambda * |k i|) * ‖P.A i (k i)‖)) *
        (WaveTame.lowerEnvelope P.α P.c P.q m * 8^n) := by
  have hs := (exists_selected P.card ha u).choose_spec
  have hd : need a (exists_selected P.card ha u).choose ≤ fun _ => m := by
    intro i
    unfold need
    split
    · exact hs.positive P.order i ‹_›
    · exact (ModeLeibniz.degree_le a (some i)).trans (mem_through.mp ha)
  have h := WaveTame.charge_le P k ha u _ hd
  simp only [GraphBounds.size_eq_norm] at h
  refine h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ?_ (by positivity)) ?_)
  · exact single_le_sum (f := WaveTame.base P.α P.c P.q) (fun _ _ => WaveTame.base_nonneg ..)
      (mem_range.mpr (Nat.lt_succ_of_le
        ((ModeLeibniz.degree_le a none).trans (mem_through.mp ha))))
  · have := P.scale
    exact prod_nonneg fun _ _ => by positivity

/-- The direct multiplicity count saves one arity factor, even at nonzero phase. -/
theorem bound_phase (x : ℝ) :
    (1 + P.lambda * |∑ i, k i|) * ‖P.coefficientJet x k‖ ≤
      constant P.α P.c P.q m * (n : ℝ)^(m+1) * 8^n *
        ∏ i, ((1 + P.lambda * |k i|) * ‖P.A i (k i)‖) := by
  let R := (∏ i, ((1 + P.lambda * |k i|) * ‖P.A i (k i)‖)) *
    (WaveTame.lowerEnvelope P.α P.c P.q m * 8^n)
  have hR : 0 ≤ R := by
    have := P.scale
    exact mul_nonneg (prod_nonneg fun _ _ => by positivity)
      (mul_nonneg (WaveTame.lowerEnvelope_nonneg ..) (by positivity))
  have hn : 2 ≤ n := by simpa using P.card
  have hc : (∑ a ∈ through (Fin n) m, ∑ _u : Option (Fin n), (multiplicity a : ℝ)) ≤
      ((m : ℝ) + 1) * 2^(m+1) * (n : ℝ)^(m+1) := by
    exact_mod_cast count (n := n) (by omega) m
  calc
    _ ≤ _ := WaveTame.sum_bound P k x
    _ ≤ (∑ a ∈ through (Fin n) m, ∑ _u : Option (Fin n), (multiplicity a : ℝ)) * R := by
      simp only [sum_mul]
      exact sum_le_sum fun a ha => sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (term P k ha u) (Nat.cast_nonneg _)
    _ ≤ ((m : ℝ) + 1) * 2^(m+1) * (n : ℝ)^(m+1) * R :=
      mul_le_mul_of_nonneg_right hc hR
    _ = _ := by unfold R constant; ring

/-- The common arity budget used in the slow frequency pushforward. -/
theorem bound :
    (1 + P.lambda * |∑ i, k i|) * ‖P.coefficientJet 0 k‖ ≤
      constant P.α P.c P.q m * (n : ℝ)^(m+2) * 8^n *
        ∏ i, ((1 + P.lambda * |k i|) * ‖P.A i (k i)‖) := by
  have hn : 1 ≤ (n : ℝ) := by
    have h : 2 ≤ n := by simpa using P.card
    exact_mod_cast (show 1 ≤ n by omega)
  have := P.scale
  exact (bound_phase P k 0).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hn (by omega)) (constant_nonneg ..)) (by positivity))
    (prod_nonneg fun _ _ => by positivity))

end Gsqg.SlowCoefficient
