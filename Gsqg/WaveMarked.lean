module

public import Gsqg.WaveConvolution
public import Gsqg.ModeCount
public import Gsqg.WaveRadius
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-!
# Marked input slots in the wave recursion (nl:Qm)

A single distinguished slot uses the highest norm. The remaining terms
have at most m marked slots and use only the preceding norm there.
We retain every ordered composition and the actual support family
from Lemma 3.8. The highest-order coefficient is independent of m.
-/

noncomputable section
open Finset
namespace Gsqg.WaveMarked
open WaveConvolution ModeCount

variable {i n m N d : ℕ} {r X Y : ℝ}

/-- Every ordered positive composition with at least two slots is
represented exactly once in the bounded coordinates of the recursion. -/
theorem complete (hi : 2 ≤ i) (u : Fin i → ℕ) (hp : ∀ j, 0 < u j)
    (hs : ∑ j, u j = n) :
    ∃! ν : Fin i → Fin n, ν ∈ parts n i ∧ ∀ j, (ν j).val = u j := by
  have hlt (j : Fin i) : u j < n := by
    have hne : (univ.erase j).Nonempty := by
      rw [← card_pos,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin]
      omega
    rw [← hs,← add_sum_erase _ u (mem_univ j)]
    exact Nat.lt_add_of_pos_right (sum_pos (fun k _ => hp k) hne)
  refine ⟨fun j => ⟨u j,hlt j⟩,⟨mem_parts.mpr ⟨hp,hs⟩,fun _ => rfl⟩,?_⟩
  exact fun ν hν => funext fun j => Fin.ext (hν.2 j)

theorem arity_le {ν : Fin i → Fin n} (h : ν ∈ parts n i) : i ≤ n := by
  obtain ⟨hp,hs⟩ := mem_parts.mp h
  have hb : (∑ _j : Fin i, (1:ℕ)) ≤ ∑ j, (ν j).val := sum_le_sum fun k _ => hp k
  simpa [hs] using hb

theorem count (hi : 1 ≤ i) (m : ℕ) :
    (supports (Fin i) m).card ≤ (m+1) * i^m := by
  have hs : supports (Fin i) m ⊆
      (range (m+1)).biUnion (fun k => powersetCard k (univ : Finset (Fin i))) := by
    intro S hS
    exact mem_biUnion.mpr ⟨S.card,mem_range.mpr (Nat.lt_succ_of_le (mem_supports.mp hS)),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  apply (card_le_card hs).trans
  refine le_trans (card_biUnion_le_card_mul _ _ (i^m) ?_) (by rw [card_range])
  intro k hk
  rw [card_powersetCard,card_univ,Fintype.card_fin]
  exact (Nat.choose_le_pow i k).trans (Nat.pow_le_pow_right hi (Nat.le_of_lt_succ
    (mem_range.mp hk)))

/-- Degree one and degrees 2 through N+1. -/
def partialSum (a : ℕ → ℝ) (r : ℝ) (N : ℕ) :=
  a 1 * r + ∑ n ∈ range N, r^(n+2) * a (n+2)

theorem nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hr : 0 ≤ r) (N : ℕ) :
    0 ≤ partialSum a r N :=
  add_nonneg (mul_nonneg (ha 1) hr)
    (sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hr _) (ha _))

def slot (a b : ℕ → ℝ) (S : Finset (Fin i)) (j : Fin i) : ℕ → ℝ :=
  if j ∈ S then b else a

theorem slot_nonneg {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (S : Finset (Fin i)) (j : Fin i) (n : ℕ) :
    0 ≤ slot a b S j n := by
  unfold slot
  split
  · exact hb n
  · exact ha n

theorem marked {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hr : 0 ≤ r) (S : Finset (Fin i)) (N : ℕ) :
    (∑ n ∈ range (N+1), r^(n+2) *
      ∑ ν ∈ parts (n+2) i, ∏ j, slot a b S j (ν j).val) ≤
      partialSum b r N ^ S.card * partialSum a r N ^ (i-S.card) := by
  apply (multilinear (slot a b S) (slot_nonneg ha hb S) hr (N+1)).trans_eq
  have he (j : Fin i) :
      partialSum (slot a b S j) r N =
        S.piecewise (fun _ => partialSum b r N) (fun _ => partialSum a r N) j := by
    by_cases hj : j ∈ S <;> simp [slot,Finset.piecewise,hj]
  change (∏ j, partialSum (slot a b S j) r N) = _
  simp_rw [he]
  rw [prod_piecewise,univ_inter,prod_const,prod_const,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin]

/-- Replace the number of marked slots by its upper bound without
dividing by X. In particular this includes the zero-radius case. -/
theorem replace_count (hX : 0 ≤ X) (hXY : X ≤ Y) {s t : ℕ}
    (hs : s ≤ t) (ht : t ≤ i) :
    Y^s * X^(i-s) ≤ Y^t * X^(i-t) := by
  have hY := hX.trans hXY
  calc
    _ = Y^s * X^(t-s) * X^(i-t) := by
      rw [mul_assoc,← pow_add,show t-s+(i-t)=i-s from by omega]
    _ ≤ Y^s * Y^(t-s) * X^(i-t) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX hXY _) (pow_nonneg hY _))
      (pow_nonneg hX _)
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le hs]

section Families

variable {κ : Type*} {a b : ℕ → ℝ}

/-- Ordered input degrees followed by the marked slots of (nl:tame). -/
def family (a b : ℕ → ℝ) (T : Finset κ) (S : κ → Finset (Fin i)) (n : ℕ) :=
  ∑ ν ∈ parts n i, ∑ t ∈ T, ∏ j, slot a b (S t) j (ν j).val

theorem family_nonneg (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (T : Finset κ) (S : κ → Finset (Fin i)) (n : ℕ) :
    0 ≤ family a b T S n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    prod_nonneg fun _ _ => slot_nonneg ha hb _ _ _

theorem family_bound (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hr : 0 ≤ r)
    (T : Finset κ) (S : κ → Finset (Fin i)) (N : ℕ) :
    (∑ n ∈ range (N+1), r^(n+2) * family a b T S (n+2)) ≤
    ∑ t ∈ T, partialSum b r N ^ (S t).card * partialSum a r N ^ (i-(S t).card) := by
  let f (n : ℕ) (t : κ) := ∑ ν ∈ parts (n+2) i, ∏ j, slot a b (S t) j (ν j).val
  have he (n : ℕ) : r^(n+2) * family a b T S (n+2) =
      ∑ t ∈ T, r^(n+2) * f n t := by
    rw [family,sum_comm,mul_sum]
  simp_rw [he]
  rw [sum_comm]
  exact sum_le_sum fun t _ => marked ha hb hr (S t) N

def highest (a b : ℕ → ℝ) (n i : ℕ) :=
  family (i := i) a b (univ : Finset (Fin i)) (fun j => {j}) n

def lower (a b : ℕ → ℝ) (m n i : ℕ) :=
  family (i := i) a b (supports (Fin i) m) id n

theorem highest_bound (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hr : 0 ≤ r)
    (N i : ℕ) :
    (∑ n ∈ range (N+1), r^(n+2) * highest a b (n+2) i) ≤
    i * (partialSum b r N * partialSum a r N ^ (i-1)) := by
  simpa only [highest,card_singleton,pow_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    using family_bound (i := i) ha hb hr (univ : Finset (Fin i)) (fun j => {j}) N

theorem lower_bound (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hr : 0 ≤ r)
    (N m : ℕ) (hi : 1 ≤ i) (hXY : partialSum a r N ≤ partialSum b r N) :
    (∑ n ∈ range (N+1), r^(n+2) * lower a b m (n+2) i) ≤
    ((m:ℝ)+1) * (i:ℝ)^m * (partialSum b r N ^ min m i *
      partialSum a r N ^ (i-min m i)) := by
  let Z := partialSum b r N ^ min m i * partialSum a r N ^ (i-min m i)
  have hx := nonneg ha hr N
  have hy := nonneg hb hr N
  have hz : 0 ≤ Z := mul_nonneg (pow_nonneg hy _) (pow_nonneg hx _)
  apply (family_bound (i := i) ha hb hr (supports (Fin i) m) id N).trans
  calc
    _ ≤ ∑ _S ∈ supports (Fin i) m, Z := by
      refine sum_le_sum fun S hS => replace_count hx hXY ?_ (min_le_right m i)
      exact le_min (mem_supports.mp hS) (by simpa using S.card_le_univ)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count hi m) hz

end Families

/-- Reorder the finite triangular region of input arity and output
degree. The bounds retain the last degree N+2 on the left. -/
theorem sum_triangle {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (hr : 0 ≤ r)
    (hf : ∀ n i, 0 ≤ f n i)
    (hg : ∀ i ∈ Icc d (N+2), (∑ n ∈ range (N+1), r^(n+2) * f (n+2) i) ≤ g i) :
    (∑ n ∈ range (N+1), r^(n+2) * ∑ i ∈ Icc d (n+2), f (n+2) i) ≤
      ∑ i ∈ Icc d (N+2), g i := by
  calc
    _ ≤ ∑ n ∈ range (N+1), ∑ i ∈ Icc d (N+2), r^(n+2) * f (n+2) i := by
      apply sum_le_sum
      intro n hn
      have hn' := mem_range.mp hn
      rw [mul_sum]
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (by omega)⟩
      · exact fun _ _ _ => mul_nonneg (pow_nonneg hr _) (hf _ _)
    _ ≤ _ := by rw [sum_comm]; exact sum_le_sum hg

private theorem factor {c : ℝ} (f : ℕ → ℝ) (N : ℕ) (r : ℝ) :
    (∑ n ∈ range (N+1), r^(n+2) * (c * f (n+2))) =
      c * ∑ n ∈ range (N+1), r^(n+2) * f (n+2) := by
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {a b : ℕ → ℝ}

/-- The first term of Lemma 3.8(c), summed over all arities. No
constant depending on the vertical order enters the coefficient. -/
theorem highest_sum (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hr : 0 ≤ r)
    (N d : ℕ) :
    (∑ n ∈ range (N+1), r^(n+2) * ∑ i ∈ Icc d (n+2),
      (i:ℝ)^2 * 8^i * highest a b (n+2) i) ≤
    (∑ i ∈ Icc d (N+2), (i:ℝ)^3 * 8^i * partialSum a r N ^ (i-1)) * partialSum b r N := by
  rw [sum_mul]
  apply sum_triangle (f := fun n i => (i:ℝ)^2 * 8^i * highest a b n i) hr
  · intro n i
    exact mul_nonneg (by positivity)
      (family_nonneg (i := i) ha hb univ (fun j => {j}) n)
  intro i hi
  rw [factor (fun n => highest a b n i)]
  apply (mul_le_mul_of_nonneg_left (highest_bound ha hb hr N i)
    (by positivity : 0 ≤ (i:ℝ)^2 * 8^i)).trans_eq
  ring

/-- The second term of Lemma 3.8(c), or the same sum starting
at three for the first-harmonic projection. -/
theorem lower_sum (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hr : 0 ≤ r)
    (N m d : ℕ) (hd : 1 ≤ d) (hXY : partialSum a r N ≤ partialSum b r N) :
    (∑ n ∈ range (N+1), r^(n+2) * ∑ i ∈ Icc d (n+2),
      (i:ℝ) * 8^i * lower a b m (n+2) i) ≤
    ((m:ℝ)+1) * ∑ i ∈ Icc d (N+2), (i:ℝ)^(m+1) * 8^i *
      (partialSum b r N ^ min m i * partialSum a r N ^ (i-min m i)) := by
  rw [mul_sum]
  apply sum_triangle (f := fun n i => (i:ℝ) * 8^i * lower a b m n i) hr
  · intro n i
    exact mul_nonneg (by positivity) (family_nonneg (i := i) ha hb (supports (Fin i) m) id n)
  intro i hi
  rw [factor (fun n => lower a b m n i)]
  apply (mul_le_mul_of_nonneg_left (lower_bound ha hb hr N m (hd.trans (mem_Icc.mp hi).1) hXY)
    (by positivity : 0 ≤ (i:ℝ) * 8^i)).trans_eq
  rw [pow_succ]
  ring

open WaveRadius

/-- The two arity sums from the tame bound. The cutoff d is 2 in
the full bound and 3 when estimating the resonant remainder. -/
def topSum (a b : ℕ → ℝ) (r : ℝ) (N d : ℕ) :=
  ∑ n ∈ range (N+1), r^(n+2) * ∑ i ∈ Icc d (n+2),
    (i:ℝ)^2 * 8^i * highest a b (n+2) i

def lowerSum (a b : ℕ → ℝ) (r : ℝ) (N m d : ℕ) :=
  ∑ n ∈ range (N+1), r^(n+2) * ∑ i ∈ Icc d (n+2),
    (i:ℝ) * 8^i * lower a b m (n+2) i

theorem top_estimate (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hr : 0 ≤ r)
    (hX : partialSum a r N ≤ 1/32) :
    topSum a b r N 2 ≤ arityCost 3 2 * partialSum a r N * partialSum b r N :=
  (highest_sum ha hb hr N 2).trans (mul_le_mul_of_nonneg_right
    (derivative_arity 3 (N+2) (nonneg ha hr N) hX) (nonneg hb hr N))

theorem lower_estimate (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hr : 0 ≤ r)
    (hX : partialSum a r N ≤ 1/32) (hXY : partialSum a r N ≤ partialSum b r N)
    (m : ℕ) (hd : 1 ≤ d) :
    lowerSum a b r N m d ≤ ((m:ℝ)+1) *
      (arityCost (m+1) (d+m) * (1+partialSum b r N)^m * partialSum b r N ^ d) :=
  (lower_sum ha hb hr N m d hd hXY).trans (mul_le_mul_of_nonneg_left
    (mixed_arity (m+1) d m (N+2) (min m) (fun _ => le_rfl) (nonneg ha hr N) hX hXY)
    (by positivity))

/-- Cubic estimate for the arities at least three of the first projection.
Promote two additional low factors to the higher norm by monotonicity. -/
theorem top_cubic (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hr : 0 ≤ r)
    (hX : partialSum a r N ≤ 1/32) (hXY : partialSum a r N ≤ partialSum b r N) :
    topSum a b r N 3 ≤ arityCost 3 3 * partialSum b r N ^ 3 := by
  have hx := nonneg ha hr N
  have hy := nonneg hb hr N
  apply (highest_sum ha hb hr N 3).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (lost_arity 3 3 (Icc 3 (N+2)) hx hX) (pow_nonneg hy 3))
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro i hi
  have h := replace_count hx hXY (by norm_num : 1 ≤ 3) (mem_Icc.mp hi).1
  rw [pow_one] at h
  rw [mul_assoc ((i:ℝ)^3 * 8^i),mul_assoc ((i:ℝ)^3 * 8^i),
    mul_comm (partialSum a r N ^ (i-1)),mul_comm (partialSum a r N ^ (i-3))]
  exact mul_le_mul_of_nonneg_left h (by positivity)


/-- Direct identification with the first product in (nl:tame)(c). -/
theorem highest_order (u : ℕ → ℕ → ℝ) (m n i : ℕ) :
    highest (u 1) (u m) n i =
      ∑ ν ∈ parts n i, ∑ l : Fin i, ∏ j, u (highOrder m l j) (ν j).val := by
  unfold highest family
  refine sum_congr rfl fun ν _ => sum_congr rfl fun l _ => prod_congr rfl fun j _ => ?_
  by_cases h : j = l <;> simp [slot,highOrder,h]

/-- Direct identification with the second product in (nl:tame)(c). -/
theorem lower_order (u : ℕ → ℕ → ℝ) (m n i : ℕ) :
    lower (u 1) (u (max 1 (m-1))) m n i =
      ∑ ν ∈ parts n i, ∑ S ∈ supports (Fin i) m, ∏ j, u (lowOrder m S j) (ν j).val := by
  unfold lower family
  refine sum_congr rfl fun ν _ => sum_congr rfl fun S _ => prod_congr rfl fun j _ => ?_
  by_cases h : j ∈ S <;> simp [slot,lowOrder,h]


/-- A cost depending only on the lower norm estimate and derivative
order. It does not enter the smallness condition for the top order. -/
def lowerCost (m d : ℕ) (K : ℝ) :=
  ((m:ℝ)+1) * (arityCost (m+1) (d+m) * (1+K)^m * K^d)

theorem lower_closed (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hX : partialSum a r N ≤ 1/32)
    (hXY : partialSum a r N ≤ partialSum b r N)
    {K : ℝ} (hK : 0 ≤ K) (hY : partialSum b r N ≤ K*r) (m : ℕ) (hd : 1 ≤ d) :
    lowerSum a b r N m d ≤ lowerCost m d K * r^d := by
  have hy := nonneg hb hr N
  have hk := hY.trans (mul_le_of_le_one_right hK hr')
  have hc := arityCost_nonneg (m+1) (d+m)
  apply (lower_estimate ha hb hr hX hXY m hd).trans
  calc
    _ ≤ ((m:ℝ)+1) * (arityCost (m+1) (d+m) * (1+K)^m * (K*r)^d) := by gcongr
    _ = _ := by rw [lowerCost,mul_pow]; ring

/-- Coefficient-level full tame estimate. R controls the first norm,
K the preceding norm, and only the latter may depend on m. -/
theorem tame {c : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hc : ∀ n, 0 ≤ c n) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hX : partialSum a r N ≤ 1/32) (hXY : partialSum a r N ≤ partialSum b r N)
    {R K U V : ℝ} (hR : partialSum a r N ≤ R*r) (hK : 0 ≤ K)
    (hY : partialSum b r N ≤ K*r) (hU : 0 ≤ U) (hV : 0 ≤ V) (m : ℕ) :
    U * topSum a c r N 2 + V * lowerSum a b r N m 2 ≤
      (U * arityCost 3 2 * R) * r * partialSum c r N + (V * lowerCost m 2 K) * r^2 := by
  apply add_le_add
  · have h := (top_estimate ha hc hr hX).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hR (arityCost_nonneg 3 2)) (nonneg hc hr N))
    exact (mul_le_mul_of_nonneg_left h hU).trans_eq (by ring)
  · rw [mul_assoc V]
    exact mul_le_mul_of_nonneg_left
      (lower_closed ha hb hr hr' hX hXY hK hY m (by norm_num : 1 ≤ 2)) hV

def cross (a b : ℕ → ℝ) (r : ℝ) (N : ℕ) :=
  ∑ n ∈ range (N+1), r^(n+2) * ∑ ν ∈ parts (n+2) 2, a (ν 0).val * b (ν 1).val

theorem cross_bound (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hr : 0 ≤ r) (hr' : r ≤ 1) {K : ℝ} (hK : 0 ≤ K)
    (hx : partialSum a r N ≤ K*r) (hy : partialSum b r N ≤ K*r^2) :
    2 * cross a b r N + cross b b r N ≤ 3 * K^2 * r^3 := by
  have hr2 : r^2 ≤ r := by rw [sq]; exact mul_le_of_le_one_right hr hr'
  have hy' := hy.trans (mul_le_mul_of_nonneg_left hr2 hK)
  have h (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hF : partialSum f r N ≤ K*r) :
      cross f b r N ≤ K^2 * r^3 := by
    apply (mixed f b hf hb hr (N+1)).trans
    exact (mul_le_mul hF hy (nonneg hb hr N) (mul_nonneg hK hr)).trans_eq (by ring)
  linarith only [h a ha hx,h b hb hy']

/-- Resonant source estimate (nl:P1Qm). The two quadratic products
left by cancellation of the first-mode square contain at least one
outer factor. No smallness of the higher norm is assumed. -/
theorem cubic {c A B : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hc : ∀ n, 0 ≤ c n) (hA : ∀ n, 0 ≤ A n) (hB : ∀ n, 0 ≤ B n)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hX : partialSum a r N ≤ 1/32)
    (hXY : partialSum a r N ≤ partialSum b r N)
    (hYZ : partialSum b r N ≤ partialSum c r N)
    {K T U V : ℝ} (hK : 0 ≤ K) (hZ : partialSum c r N ≤ K*r)
    (hF : partialSum A r N ≤ K*r) (hG : partialSum B r N ≤ K*r^2)
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hV : 0 ≤ V) (m : ℕ) :
    T * (2 * cross A B r N + cross B B r N) +
      U * topSum a c r N 3 + V * lowerSum a b r N m 3 ≤
      (T * (3 * K^2) + U * (arityCost 3 3 * K^3) + V * lowerCost m 3 K) * r^3 := by
  have h := (top_cubic ha hc hr hX (hXY.trans hYZ)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (nonneg hc hr N) hZ 3) (arityCost_nonneg 3 3))
  have h' := lower_closed ha hb hr hr' hX hXY hK (hYZ.trans hZ) m (by norm_num : 1 ≤ 3)
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (cross_bound hA hB hr hr' hK hF hG) hT) (mul_le_mul_of_nonneg_left h hU))
    (mul_le_mul_of_nonneg_left h' hV)).trans_eq
  ring


/-- Equivalent bookkeeping with one outer slot and one full slot.
This also works when the two input positions are not symmetric. -/
def mixedSum (a b : ℕ → ℝ) (r : ℝ) (N : ℕ) :=
  ∑ n ∈ range (N+1), r^(n+2) * ∑ ν ∈ parts (n+2) 2,
    (a (ν 0).val * b (ν 1).val + b (ν 0).val * a (ν 1).val)

theorem mixed_bound (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hr : 0 ≤ r) (N : ℕ) :
    mixedSum a b r N ≤ 2 * (partialSum a r N * partialSum b r N) := by
  have h : mixedSum a b r N = cross a b r N + cross b a r N := by
    simp only [mixedSum,cross,sum_add_distrib,mul_add]
  rw [h]
  apply (add_le_add (mixed a b ha hb hr (N+1)) (mixed b a hb ha hr (N+1))).trans_eq
  change partialSum a r N * partialSum b r N + partialSum b r N * partialSum a r N = _
  ring

theorem projected {u B : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hu : ∀ n, 0 ≤ u n) (hB : ∀ n, 0 ≤ B n) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hX : partialSum a r N ≤ 1/32) (hXY : partialSum a r N ≤ partialSum b r N)
    (hYZ : partialSum b r N ≤ partialSum u r N)
    {K T U V : ℝ} (hK : 0 ≤ K) (hZ : partialSum u r N ≤ K*r)
    (hG : partialSum B r N ≤ K*r^2)
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hV : 0 ≤ V) (m : ℕ) :
    T * mixedSum u B r N + U * topSum a u r N 3 + V * lowerSum a b r N m 3 ≤
      (T * (2 * K^2) + U * (arityCost 3 3 * K^3) + V * lowerCost m 3 K) * r^3 := by
  have h₂ := (mixed_bound hu hB hr N).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hZ hG (nonneg hB hr N) (mul_nonneg hK hr)) (by norm_num : (0:ℝ) ≤ 2))
  have h₃ := (top_cubic ha hu hr hX (hXY.trans hYZ)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (nonneg hu hr N) hZ 3) (arityCost_nonneg 3 3))
  have hl := lower_closed ha hb hr hr' hX hXY hK (hYZ.trans hZ) m (by norm_num : 1 ≤ 3)
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₂ hT)
    (mul_le_mul_of_nonneg_left h₃ hU)) (mul_le_mul_of_nonneg_left hl hV)).trans_eq
  ring

end Gsqg.WaveMarked
