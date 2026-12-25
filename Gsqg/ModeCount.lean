module

public import Gsqg.GraphSlots
public import Gsqg.KernelFrequency

@[expose] public section

/-!
# Counting the terms of the tame bounds

Section 3, Lemma 3.8. Use the same multi-indices as the differentiated
modes. The index none labels the coefficient, not an input. The
multinomial theorem counts all terms with a prescribed input support
without a factor growing with the number of available slots.
-/

noncomputable section

open Set Finset
open scoped ENNReal
open Gsqg.ModeLeibniz

namespace Gsqg.ModeCount

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r m : ℕ}

abbrev Index (ι : Type*) := Option ι → ℕ

/-- The derivatives of order exactly r. -/
def degree (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) : Finset (Index ι) :=
  piAntidiag univ r

/-- Input slots, excluding derivatives of the fixed profile. -/
def slots (a : Index ι) : Finset ι := univ.filter (fun i => 0 < a (some i))

def multiplicity (a : Index ι) : ℕ := Nat.multinomial univ a

/-- All derivative orders needed in the C^m sum. -/
def through (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) : Finset (Index ι) :=
  (range (m+1)).biUnion (degree ι)

/-- The subset sum on the right side of (b) and (c). -/
def supports (ι : Type*) [Fintype ι] (m : ℕ) : Finset (Finset ι) :=
  (univ : Finset ι).powerset.filter (fun S => S.card ≤ m)

@[simp] theorem mem_degree {a : Index ι} : a ∈ degree ι r ↔ (∑ j, a j) = r := by
  simp [degree]

@[simp] theorem mem_through {a : Index ι} : a ∈ through ι m ↔ (∑ j, a j) ≤ m := by
  simp [through]

omit [DecidableEq ι] in
@[simp] theorem mem_slots {a : Index ι} {i : ι} : i ∈ slots a ↔ 0 < a (some i) := by
  simp [slots]

omit [DecidableEq ι] in
@[simp] theorem mem_supports {S : Finset ι} : S ∈ supports ι m ↔ S.card ≤ m := by
  simp [supports]

omit [DecidableEq ι] in
theorem slots_card (a : Index ι) : (slots a).card ≤ ∑ j, a j := by
  rw [Fintype.sum_option]
  calc
    _ = ∑ _i ∈ slots a, 1 := by simp
    _ ≤ ∑ i ∈ slots a, a (some i) := sum_le_sum fun _ hi => mem_slots.mp hi
    _ ≤ ∑ i, a (some i) := sum_le_sum_of_subset (subset_univ _)
    _ ≤ _ := Nat.le_add_left ..

theorem sum_through {R : Type*} [AddCommMonoid R] (f : Index ι → R) (m : ℕ) :
    ∑ a ∈ through ι m, f a = ∑ r ∈ range (m+1), ∑ a ∈ degree ι r, f a := by
  apply sum_biUnion
  intro r _ s _ h
  exact Finset.disjoint_left.mpr fun _ hr hs => h ((mem_degree.mp hr).symm.trans (mem_degree.mp hs))

/-- The coefficient bound used in the lower-order part of (b). -/
theorem multiplicity_le {a : Index ι} (ha : a ∈ through ι m) :
    multiplicity a ≤ m.factorial := by
  unfold multiplicity Nat.multinomial
  exact (Nat.div_le_self ..).trans (Nat.factorial_le (mem_through.mp ha))

/-- Total number of uncollected derivatives of order r. -/
theorem degree_mass (r : ℕ) :
    ∑ a ∈ degree ι r, multiplicity a = (Fintype.card ι + 1)^r := by
  simpa [degree,multiplicity] using
    (Finset.sum_pow_eq_sum_piAntidiag (univ : Finset (Option ι)) (fun _ => (1:ℕ)) r).symm

/-- Exact count after allowing an optional horizontal derivative in any
one input. At orders zero and one this is the count in Lemma 3.8(a). -/
theorem first_order_mass :
    (∑ a ∈ through ι 1, ∑ _i : Option ι, multiplicity a) =
      2 + 3*Fintype.card ι + Fintype.card ι ^ 2 := by
  rw [sum_comm]
  simp only [sum_through, degree_mass, sum_const, card_univ, Fintype.card_option, smul_eq_mul]
  norm_num [sum_range_succ]
  ring

/-- Mark only the allowed input slots, but always allow derivatives of
the profile coefficient. -/
def mask (S : Finset ι) : Option ι → ℕ
  | none => 1
  | some i => if i ∈ S then 1 else 0

theorem mask_sum (S : Finset ι) : ∑ j, mask S j = S.card + 1 := by
  rw [Fintype.sum_option]
  simp [mask,Nat.add_comm]

theorem mask_prod (S : Finset ι) (a : Index ι) :
    ∏ j, mask S j ^ a j = if slots a ⊆ S then 1 else 0 := by
  by_cases h : slots a ⊆ S
  · rw [ite_eq_left h]
    refine prod_eq_one (fun j _ => ?_)
    cases j with
    | none => simp [mask]
    | some j =>
      by_cases hj : j ∈ S
      · simp [mask,hj]
      have hz : a (some j) = 0 := Nat.eq_zero_of_not_pos (fun h' => hj (h (mem_slots.mpr h')))
      simp [hz]
  · rw [ite_eq_right h]
    obtain ⟨j,hj,hs⟩ := Finset.not_subset.mp h
    exact prod_eq_zero (mem_univ (some j)) (by
      rw [show mask S (some j) = 0 from ite_eq_right hs, zero_pow (mem_slots.mp hj).ne'])

/-- Exact mass for all terms supported on S. This controls both the
number of distinct distributions and their multinomial coefficients. -/
theorem slots_mass (S : Finset ι) (r : ℕ) :
    ∑ a ∈ (degree ι r).filter (fun a => slots a ⊆ S), multiplicity a = (S.card+1)^r := by
  have h := sum_pow_eq_sum_piAntidiag univ (mask S) r
  simp_rw [mask_sum,mask_prod] at h
  simpa [sum_filter,degree,multiplicity] using h.symm

theorem fixed_mass (S : Finset ι) (r : ℕ) :
    ∑ a ∈ (degree ι r).filter (fun a => slots a = S), multiplicity a ≤ (S.card+1)^r := by
  rw [← slots_mass S r]
  apply sum_le_sum_of_subset
  intro a ha
  obtain ⟨hr,he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hr,he.subset⟩

theorem fixed_count (S : Finset ι) (r : ℕ) :
    ((degree ι r).filter (fun a => slots a = S)).card ≤ (S.card+1)^r := by
  refine le_trans ?_ (fixed_mass S r)
  rw [card_eq_sum_ones]
  exact sum_le_sum (fun a _ => Nat.multinomial_pos univ a)


section Aggregation

/-- The whole product of lower order factors can be assigned to the
support. The resulting multiplicative constant is independent of n. -/
theorem lower_sum (R : Finset ι → ℝ≥0∞) (hr : r ≤ m) :
    (∑ a ∈ degree ι r, (multiplicity a : ℝ≥0∞) * R (slots a)) ≤
      (↑((m+1)^m) : ℝ≥0∞) * ∑ S ∈ supports ι m, R S := by
  have hs : ∀ a ∈ degree ι r, slots a ∈ supports ι m :=
    fun a ha => mem_supports.mpr ((slots_card a).trans ((mem_degree.mp ha).trans_le hr))
  rw [← sum_fiberwise_of_maps_to hs, Finset.mul_sum]
  refine sum_le_sum fun S hS => ?_
  calc
    _ = ∑ a ∈ (degree ι r).filter (fun a => slots a = S),
        (multiplicity a : ℝ≥0∞) * R S := by
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum]
      apply mul_le_mul_left
      exact Nat.cast_le.mpr ((fixed_mass S r).trans
        ((Nat.pow_le_pow_left (Nat.succ_le_succ (mem_supports.mp hS)) _).trans
          (Nat.pow_le_pow_right (Nat.succ_pos m) hr)))

theorem lower_sum_through (R : Finset ι → ℝ≥0∞) (m : ℕ) :
    (∑ a ∈ through ι m, (multiplicity a : ℝ≥0∞) * R (slots a)) ≤
      (↑((m+1)^(m+1)) : ℝ≥0∞) * ∑ S ∈ supports ι m, R S := by
  rw [sum_through]
  have h := sum_le_sum (s := range (m+1)) (fun _ hr =>
    lower_sum R (Nat.le_of_lt_succ (mem_range.mp hr)))
  refine h.trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,pow_succ,Nat.cast_mul]
  rw [← mul_assoc,mul_comm (↑(m+1) : ℝ≥0∞)]

/-- Lemma 3.8(a). Each summand may already contain the common C8ⁿ
and the product of the n Wiener densities. -/
theorem tame_a (T : Index ι → Option ι → ℝ≥0∞) (R : ℝ≥0∞)
    (h : ∀ a ∈ through ι 1, ∀ i, T a i ≤ R) :
    (∑ a ∈ through ι 1, ∑ i, (multiplicity a : ℝ≥0∞) * T a i) ≤
      (↑(2+3*Fintype.card ι + Fintype.card ι^2 : ℕ) : ℝ≥0∞) * R := by
  rw [← first_order_mass (ι := ι), Nat.cast_sum, Finset.sum_mul]
  refine sum_le_sum fun a ha => ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_right (h a ha i) _

end Aggregation

section Exceptional

/-- One input carries the entire top order. -/
def topIndex (m : ℕ) (i : ι) : Index ι := Pi.single (some i) m

/-- The additional mixed exception has two distinct first derivatives. -/
def splitIndex (i j : ι) : Index ι := Pi.single (some i) 1 + Pi.single (some j) 1

/-- The exact exceptional alternatives in Lemma 3.8(c). -/
def exceptional (m : ℕ) (a : Index ι) (i : ι) : Prop :=
  a (some i) = m ∨
  m = 2 ∧ a (some i) = 1 ∧ ∃ j, j ≠ i ∧ a (some j) = 1

theorem single_case {a : Index ι} (ha : a ∈ through ι m) {i : ι}
    (hi : a (some i) = m) :
    a = topIndex m i ∧ a none = 0 ∧ multiplicity a = 1 := by
  have hsum := mem_through.mp ha
  rw [← add_sum_erase _ a (mem_univ (some i))] at hsum
  have he : a = topIndex m i := by
    funext j
    by_cases h : j = some i
    · subst j
      simpa [topIndex] using hi
    · have hj : j ∈ univ.erase (some i) := mem_erase.mpr ⟨h, mem_univ _⟩
      have hle := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hj
      have hz : a j = 0 := by omega
      simp [topIndex,h,hz]
  subst a
  exact ⟨rfl, by simp [topIndex], Nat.multinomial_single _ _ _⟩

theorem split_case {a : Index ι} (ha : a ∈ through ι 2) {i j : ι}
    (hi : a (some i) = 1) (hj : a (some j) = 1) (h : j ≠ i) :
    a = splitIndex i j ∧ a none = 0 ∧ multiplicity a = 2 := by
  have hsum := mem_through.mp ha
  have he : some j ∈ univ.erase (some i) := by simp [h]
  rw [← add_sum_erase _ a (mem_univ (some i)), ← add_sum_erase _ a he] at hsum
  have hpair : a = splitIndex i j := by
    funext t
    by_cases ht : t = some i
    · subst t
      simp [splitIndex,h.symm,hi]
    by_cases ht' : t = some j
    · subst t
      simp [splitIndex,h,hj]
    have ht'' : t ∈ (univ.erase (some i)).erase (some j) := by simp [ht,ht']
    have hle := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) ht''
    have hz : a t = 0 := by omega
    simp [splitIndex,ht,ht',hz]
  have h0 : a none = 0 := by simp [hpair,splitIndex]
  refine ⟨hpair,h0,?_⟩
  have hother (t : Option ι) (h₁ : t ≠ some i) (h₂ : t ≠ some j) : a t = 0 := by
    simp [hpair,splitIndex,h₁,h₂]
  have hm : Nat.multinomial univ a = Nat.multinomial {some i,some j} a :=
    Nat.multinomial_congr_of_eq_on_inter
      (fun t ht => by
        have htt := (mem_sdiff.mp ht).2
        exact hother t (fun h => htt (by simp [h])) (fun h => htt (by simp [h])))
      (fun t ht => False.elim ((mem_sdiff.mp ht).2 (mem_univ _))) (fun _ _ => rfl)
  unfold multiplicity
  rw [hm, Nat.multinomial, sum_pair (by simp [h.symm]),
    prod_pair (by simp [h.symm]), hi, hj]
  norm_num [Nat.factorial]

end Exceptional

section Charges

/-- Allocate a single entire top derivative to its input. -/
def singleCost (m : ℕ) (H : ι → ℝ≥0∞) (a : Index ι) : ℝ≥0∞ :=
  ∑ i, if a = topIndex m i then H i else 0

/-- Allocate both possible choices of the high slot in the split
exception. This only enlarges the bound. -/
def splitCost (H : ι → ℝ≥0∞) (a : Index ι) : ℝ≥0∞ :=
  ∑ i, ∑ j, if a = splitIndex i j then 2 * H i else 0

omit [DecidableEq ι] in
theorem sum_pin (S : Finset (Index ι)) (b : Index ι) (x : ℝ≥0∞) :
    (∑ a ∈ S, if a = b then x else 0) ≤ x := by
  rw [sum_ite_eq']
  split <;> simp

theorem sum_single (S : Finset (Index ι)) (m : ℕ) (H : ι → ℝ≥0∞) :
    (∑ a ∈ S, singleCost m H a) ≤ ∑ i, H i := by
  unfold singleCost
  rw [sum_comm]
  exact sum_le_sum fun _ _ => sum_pin ..

theorem sum_split (S : Finset (Index ι)) (H : ι → ℝ≥0∞) :
    (∑ a ∈ S, splitCost H a) ≤ (Fintype.card ι : ℝ≥0∞) * 2 * ∑ i, H i := by
  unfold splitCost
  rw [sum_comm, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm, mul_assoc]
  calc
    _ ≤ ∑ _j : ι, (2:ℝ≥0∞) * H i := sum_le_sum fun _ _ => sum_pin ..
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem single_le {a : Index ι} (ha : a ∈ through ι m)
    {i : ι} (hi : a (some i) = m) {X : ℝ≥0∞} {H : ι → ℝ≥0∞} (h : X ≤ H i) :
    (multiplicity a : ℝ≥0∞) * X ≤ singleCost m H a := by
  obtain ⟨he,_,hm⟩ := single_case ha hi
  rw [hm,Nat.cast_one,one_mul]
  refine h.trans ?_
  have ht : H i = if a = topIndex m i then H i else 0 := (ite_eq_left he).symm
  exact ht.trans_le (single_le_sum (f := fun j => if a = topIndex m j then H j else 0)
    (fun _ _ => zero_le) (mem_univ i))

theorem split_le {a : Index ι} (ha : a ∈ through ι 2)
    {i j : ι} (hi : a (some i) = 1) (hj : a (some j) = 1) (hji : j ≠ i)
    {X : ℝ≥0∞} {H : ι → ℝ≥0∞} (h : X ≤ H i) :
    (multiplicity a : ℝ≥0∞) * X ≤ splitCost H a := by
  obtain ⟨he,_,hm⟩ := split_case ha hi hj hji
  rw [hm,Nat.cast_ofNat]
  let W := fun u v => if a = splitIndex u v then 2 * H u else 0
  have hw : W i j = 2 * H i := ite_eq_left he
  calc
    _ ≤ 2 * H i := mul_le_mul_right h _
    _ = W i j := hw.symm
    _ ≤ ∑ v, W i v := single_le_sum (f := W i) (fun _ _ => zero_le) (mem_univ j)
    _ ≤ ∑ u, ∑ v, W u v := single_le_sum (f := fun u => ∑ v, W u v)
      (fun _ _ => zero_le) (mem_univ i)

theorem exceptional_le {a : Index ι} (ha : a ∈ through ι m)
    {i : ι} (hi : exceptional m a i) {X : ℝ≥0∞} {H : ι → ℝ≥0∞} (h : X ≤ H i) :
    (multiplicity a : ℝ≥0∞) * X ≤ singleCost m H a + splitCost H a := by
  rcases hi with h₁|⟨rfl,h₁,j,hji,h₂⟩
  · exact (single_le ha h₁ h).trans (le_add_of_nonneg_right zero_le)
  · exact (split_le ha h₁ h₂ hji h).trans (le_add_of_nonneg_left zero_le)

end Charges

section Tame

/-- The order-independent n² factor in (a) for n ≥ 2. -/
theorem tame_a_quadratic (hn : 2 ≤ Fintype.card ι)
    (T : Index ι → Option ι → ℝ≥0∞) (R : ℝ≥0∞)
    (h : ∀ a ∈ through ι 1, ∀ i, T a i ≤ R) :
    (∑ a ∈ through ι 1, ∑ i, (multiplicity a : ℝ≥0∞) * T a i) ≤
      (↑(3*Fintype.card ι^2 : ℕ) : ℝ≥0∞) * R := by
  exact (tame_a T R h).trans (mul_le_mul_left (Nat.cast_le.mpr (by nlinarith)) R)

/-- Summation step in Lemma 3.8(b), after dominating each mode by
the corresponding Wiener product. H pays for the exceptional top
vertical derivative, R for the lower-order factors supported on S. -/
theorem tame_b (T : Index ι → ℝ≥0∞) (H : ι → ℝ≥0∞) (R : Finset ι → ℝ≥0∞)
    (hhigh : ∀ a ∈ degree ι m, ∀ i, a (some i) = m → T a ≤ H i)
    (hlow : ∀ a ∈ degree ι m, (∀ i, a (some i) < m) → T a ≤ R (slots a)) :
    (∑ a ∈ degree ι m, (multiplicity a : ℝ≥0∞) * T a) ≤
      (∑ i, H i) + (↑((m+1)^m) : ℝ≥0∞) * ∑ S ∈ supports ι m, R S := by
  have hpoint (a : Index ι) (ha : a ∈ degree ι m) :
      (multiplicity a : ℝ≥0∞) * T a ≤ singleCost m H a +
        (multiplicity a : ℝ≥0∞) * R (slots a) := by
    by_cases h : ∀ i, a (some i) < m
    · exact (mul_le_mul_right (hlow a ha h) _).trans (le_add_of_nonneg_left zero_le)
    push Not at h
    obtain ⟨i,hi⟩ := h
    have he : a (some i) = m := le_antisymm ((degree_le a _).trans (mem_degree.mp ha).le) hi
    have ht := mem_through.mpr (mem_degree.mp ha).le
    exact (single_le ht he (hhigh a ha i he)).trans (le_add_of_nonneg_right zero_le)
  refine (sum_le_sum hpoint).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (sum_single _ m H) (lower_sum R le_rfl)

/-- Summation in Lemma 3.8(c) with the raw counts. u = none means
no horizontal derivative, u = some i inserts λ∂x at i. Every mode is
charged either to its support in the lower derivative estimate, or
to an exceptional index. -/
theorem mixed_mass (T : Index ι → Option ι → ℝ≥0∞) (H : ι → ℝ≥0∞)
    (R : Finset ι → ℝ≥0∞)
    (h : ∀ a ∈ through ι m, ∀ u, T a u ≤ R (slots a) ∨
      ∃ i, exceptional m a i ∧ T a u ≤ H i) :
    (∑ a ∈ through ι m, ∑ u, (multiplicity a : ℝ≥0∞) * T a u) ≤
      (↑(Fintype.card ι+1 : ℕ) : ℝ≥0∞) *
        (((1 + (Fintype.card ι : ℝ≥0∞)*2) * ∑ i, H i) +
          (↑((m+1)^(m+1)) : ℝ≥0∞) * ∑ S ∈ supports ι m, R S) := by
  have hpoint (a : Index ι) (ha : a ∈ through ι m) (u : Option ι) :
      (multiplicity a : ℝ≥0∞) * T a u ≤ (singleCost m H a + splitCost H a) +
        (multiplicity a : ℝ≥0∞) * R (slots a) := by
    rcases h a ha u with hr|⟨i,hi,he⟩
    · exact (mul_le_mul_right hr _).trans (le_add_of_nonneg_left zero_le)
    · exact (exceptional_le ha hi he).trans (le_add_of_nonneg_right zero_le)
  rw [sum_comm]
  refine (sum_le_sum (fun u _ => sum_le_sum (fun a ha => hpoint a ha u))).trans ?_
  rw [sum_const,card_univ,Fintype.card_option,nsmul_eq_mul,
    sum_add_distrib,sum_add_distrib,add_mul,one_mul]
  exact mul_le_mul_right
    (add_le_add (add_le_add (sum_single _ m H) (sum_split _ H)) (lower_sum_through R m)) _

/-- The n² and Cₘ n constants in Lemma 3.8(c). In particular no
m-dependent factor enters the coefficient of the top-order terms. -/
theorem tame_c (hn : 2 ≤ Fintype.card ι) (T : Index ι → Option ι → ℝ≥0∞) (H : ι → ℝ≥0∞)
    (R : Finset ι → ℝ≥0∞)
    (h : ∀ a ∈ through ι m, ∀ u, T a u ≤ R (slots a) ∨
      ∃ i, exceptional m a i ∧ T a u ≤ H i) :
    (∑ a ∈ through ι m, ∑ u, (multiplicity a : ℝ≥0∞) * T a u) ≤
      (↑(4*Fintype.card ι^2 : ℕ) : ℝ≥0∞) * (∑ i, H i) +
      (↑(2*(m+1)^(m+1)*Fintype.card ι : ℕ) : ℝ≥0∞) * ∑ S ∈ supports ι m, R S := by
  refine (mixed_mass T H R h).trans ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  apply add_le_add
  · apply mul_le_mul_left
    exact_mod_cast (show (Fintype.card ι + 1) * (1 + Fintype.card ι * 2) ≤
      4*Fintype.card ι^2 by nlinarith)
  · apply mul_le_mul_left
    have h' : (Fintype.card ι+1) * (m+1)^(m+1) ≤ 2*(m+1)^(m+1)*Fintype.card ι := by
      have := Nat.mul_le_mul_right ((m+1)^(m+1)) (show Fintype.card ι+1 ≤ 2*Fintype.card ι by omega)
      linarith
    exact_mod_cast h'

end Tame

section DerivativeOrders

/-- A nonfree slot needs one vertical derivative beyond the one already
assigned to it. -/
def need (a : Index ι) (s : Finset ι) (i : ι) : ℕ :=
  if i ∈ s then a (some i)+1 else a (some i)

/-- The free pair either consists of the two largest vertical orders,
or must include the horizontal insertion. Only the quantitative
consequences of these choices enter below. -/
def Selected (m : ℕ) (a : Index ι) (u : Option ι) (s : Finset ι) : Prop :=
  s.card + 2 = Fintype.card ι ∧ match u with
  | none => ∀ k ∈ s, 3 * a (some k) ≤ m
  | some i => ∃ j, j ≠ i ∧ s = (univ.erase i).erase j ∧
      ∀ k ∈ s, a (some k) ≤ a (some j) ∧ a (some k) + a (some j) ≤ m

/-- Derivative orders of the products on the right side of (b) and (c). -/
def lowOrder (m : ℕ) (S : Finset ι) (i : ι) : ℕ :=
  if i ∈ S then max 1 (m-1) else 1

def highOrder (m : ℕ) (i j : ι) : ℕ := if j = i then m else 1

variable {a : Index ι} {u : Option ι} {s : Finset ι}

theorem Selected.free (h : Selected m a u s) (k : ι) (hk : k ∈ s) :
    u ≠ some k := by
  intro he
  subst u
  obtain ⟨j,_,he,_⟩ := h.2
  simp [he] at hk

theorem Selected.half (h : Selected m a u s) (k : ι) (hk : k ∈ s) :
    2*a (some k) ≤ m := by
  cases u with
  | none => have := h.2 k hk; omega
  | some i =>
    obtain ⟨_,_,_,h'⟩ := h.2
    obtain ⟨_,_⟩ := h' k hk
    omega

theorem Selected.positive (h : Selected m a u s) (hm : 1 ≤ m)
    (k : ι) (hk : k ∈ s) : a (some k) < m := by
  have := h.half k hk
  omega

theorem Selected.top (h : Selected m a u s) (hm : 1 ≤ m) (ha : a ∈ through ι m)
    {i : ι} (hi : a (some i) = m) :
    i ∉ s ∧ a none = 0 ∧ multiplicity a = 1 ∧ need a s ≤ highOrder m i := by
  have hf : i ∉ s := fun h' => (h.positive hm i h').ne hi
  obtain ⟨he,h0,ht⟩ := single_case ha hi
  refine ⟨hf,h0,ht,fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    simp [need,highOrder,hf,hi]
  · have hz : a (some j) = 0 := by simp [he,topIndex,hj]
    simp [need,highOrder,hz,hj]
    split <;> omega

/-- For vertical derivatives the only top-order term is the one
carrying all derivatives on a single slot. -/
theorem Selected.vertical (h : Selected m a none s) (ha : a ∈ through ι m)
    (hl : ∀ i, a (some i) < m) : need a s ≤ lowOrder m (slots a) := by
  intro j
  have hj := hl j
  have ht := (degree_le a (some j)).trans (mem_through.mp ha)
  rw [lowOrder, need]
  simp only [mem_slots]
  by_cases hs : j ∈ s
  · have := h.2 j hs
    split_ifs <;> omega
  · split_ifs <;> omega

theorem Selected.first (h : Selected 1 a u s) (ha : a ∈ through ι 1) :
    ∀ i, need a s i ≤ 1 := by
  intro i
  have hi := (degree_le a (some i)).trans (mem_through.mp ha)
  by_cases hs : i ∈ s
  · have := h.half i hs
    rw [need,ite_eq_left hs]
    omega
  · simpa [need,hs] using hi

/-- If a nonfree slot exceeds the lower-order budget, and no entire
top derivative occurs, it is necessarily the two-first-derivative
exception with one of the two slots free. -/
theorem Selected.split (h : Selected m a u s) (hm : 2 ≤ m)
    (ha : a ∈ through ι m) (hl : ∀ i, a (some i) < m)
    {i : ι} (hi : lowOrder m (slots a) i < need a s i) :
    exceptional m a i ∧ a none = 0 ∧ multiplicity a = 2 ∧ need a s ≤ highOrder m i := by
  have hi' := hl i
  simp only [lowOrder,mem_slots,need] at hi
  have hpaid : i ∈ s := by
    by_contra hnot
    split_ifs at hi <;> omega
  have hh := h.half i hpaid
  have h₂ : m = 2 ∧ a (some i) = 1 := by split_ifs at hi <;> omega
  obtain ⟨rfl,h₁⟩ := h₂
  cases u with
  | none => have := h.2 i hpaid; omega
  | some k =>
    obtain ⟨j,hj,hs,hj'⟩ := h.2
    have hn : j ∉ s := by simp [hs]
    have hji : j ≠ i := by intro he; exact hn (he.symm ▸ hpaid)
    obtain ⟨h₃,h₄⟩ := hj' i hpaid
    have hj₁ : a (some j) = 1 := by omega
    obtain ⟨he,h0,ht⟩ := split_case ha h₁ hj₁ hji
    refine ⟨Or.inr ⟨rfl,h₁,j,hji,hj₁⟩,h0,ht,fun t => ?_⟩
    by_cases hti : t = i
    · subst t
      simp [need,highOrder,hpaid,h₁]
    by_cases htj : t = j
    · subst t
      simp [need,highOrder,hn,hj₁,hji]
    have hz : a (some t) = 0 := by simp [he,splitIndex,hti,htj]
    simp [need,highOrder,hz,hti]
    split <;> omega

/-- The two possibilities for the full mixed estimate, including
the absence of derivatives on the profile coefficient in the
exceptional case. -/
theorem Selected.cases (h : Selected m a u s) (hm : 2 ≤ m) (ha : a ∈ through ι m) :
    need a s ≤ lowOrder m (slots a) ∨
      ∃ i, exceptional m a i ∧ a none = 0 ∧ multiplicity a ≤ 2 ∧
        need a s ≤ highOrder m i := by
  by_cases hl : ∀ i, a (some i) < m
  · by_cases h' : ∀ i, need a s i ≤ lowOrder m (slots a) i
    · exact Or.inl h'
    push Not at h'
    obtain ⟨i,hi⟩ := h'
    obtain ⟨he,h0,ht,ho⟩ := h.split hm ha hl hi
    exact Or.inr ⟨i,he,h0,ht.le,ho⟩
  · push Not at hl
    obtain ⟨i,hi⟩ := hl
    have he := le_antisymm ((degree_le a (some i)).trans (mem_through.mp ha)) hi
    obtain ⟨_,h0,ht,ho⟩ := h.top (by omega) ha he
    exact Or.inr ⟨i,Or.inl he,h0,by omega,ho⟩

end DerivativeOrders

section Selection

theorem exists_selected (hn : 2 ≤ Fintype.card ι) {a : Index ι}
    (ha : a ∈ through ι m) (u : Option ι) : ∃ s, Selected m a u s := by
  cases u with
  | none =>
    obtain ⟨s,hs,h⟩ := GraphSlots.largest_two hn (mem_through.mp ha)
    exact ⟨s,hs,h⟩
  | some i =>
    obtain ⟨j,hj,h⟩ := GraphSlots.prescribed hn i (mem_through.mp ha)
    exact ⟨(univ.erase i).erase j, (ModeContinuity.two_free hj.symm).2.2,
      j,hj,rfl,h⟩

end Selection

section Weights

open Gsqg.VerticalJet Gsqg.ModeIntegral

variable {E : Set ℝ} [CompactSpace E] (A : ι → ℝ → Jet E m) (l : ℝ)

/-- An optional horizontal differentiation in a single slot. -/
def input (u : Option ι) : ι → ℝ → Jet E m :=
  match u with
  | none => A
  | some i => insertX (n := fun _ => m) l A i

/-- The norm of a single vertical coordinate at a frequency. -/
def value (i : ι) (r : ℕ) (k : ℝ) := ‖component E m r (A i k)‖

/-- The paper's ℓ_r norm at fixed frequency. -/
def ell (i : ι) (r : ℕ) (k : ℝ) := (1+l*|k|) * ∑ j ∈ range (r+1), value A i j k

/-- Precisely the factors from the sup estimate in KernelFrequency. -/
def factor (a : Index ι) (u : Option ι) (s : Finset ι) (i : ι) (k : ℝ) : ℝ :=
  Multilinear.weight s l (KernelFubini.size (m := fun _ => m) (input A l u)
    (fun j => a (some j)) s) i k

variable {s : Finset ι} {a : Index ι} {u : Option ι} {i : ι}

omit [Fintype ι] [DecidableEq ι] in
theorem value_nonneg (i : ι) (r : ℕ) (k : ℝ) : 0 ≤ value A i r k := norm_nonneg _

omit [Fintype ι] [DecidableEq ι] in
theorem ell_nonneg (hl : 0 ≤ l) (i : ι) (r : ℕ) (k : ℝ) : 0 ≤ ell A l i r k :=
  mul_nonneg (by positivity) (sum_nonneg fun j _ => value_nonneg A i j k)

omit [Fintype ι] [DecidableEq ι] in
theorem ell_mono (hl : 0 ≤ l) (i : ι) {r p : ℕ} (hr : r ≤ p) (k : ℝ) :
    ell A l i r k ≤ ell A l i p k := by
  unfold ell
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hr))
    fun j _ _ => value_nonneg A i j k

omit [Fintype ι] [CompactSpace E] in
theorem input_other (hu : u ≠ some i) : input A l u i = A i := by
  cases u with
  | none => rfl
  | some j =>
    have h : i ≠ j := by intro he; exact hu (by rw [he])
    funext k
    simp [input,insertX,h]

omit [Fintype ι] in
theorem factor_free (a : Index ι) (hs : i ∉ s) (hu : u ≠ some i) (k : ℝ) :
    factor A l a u s i k = value A i (a (some i)) k := by
  simp [factor,Multilinear.weight,KernelFubini.size,KernelFubini.slope,KernelFubini.amplitude,
    input_other A l hu, hs,value]

omit [Fintype ι] in
theorem factor_horizontal (a : Index ι) (hs : i ∉ s) (hl : 0 ≤ l) (k : ℝ) :
    factor A l a (some i) s i k = l * |k| * value A i (a (some i)) k := by
  simp [factor,Multilinear.weight,KernelFubini.size,KernelFubini.slope,KernelFubini.amplitude,
    input,insertX,hs,value,map_smul,norm_smul,abs_of_nonneg hl]

theorem factor_paid (h : Selected m a u s) (hi : i ∈ s) (k : ℝ) :
    factor A l a u s i k = (1+l*|k|) *
      (value A i (a (some i)) k + value A i (a (some i)+1) k) := by
  simp [factor,Multilinear.weight,KernelFubini.size,KernelFubini.slope,KernelFubini.amplitude,
    input_other A l (h.free i hi), hi,value]

omit [Fintype ι] in
theorem factor_nonneg (hl : 0 ≤ l) (a : Index ι) (u : Option ι) (s : Finset ι)
    (i : ι) (k : ℝ) : 0 ≤ factor A l a u s i k := by
  unfold factor Multilinear.weight KernelFubini.size
  split <;> positivity

/-- One term of the frequency-wise estimate pays exactly the number
of derivatives encoded by need. -/
theorem factor_bound (hl : 0 ≤ l) (h : Selected m a u s) {r : ℕ}
    (hr : need a s i ≤ r) (k : ℝ) :
    factor A l a u s i k ≤ ell A l i r k := by
  refine le_trans ?_ (ell_mono A l hl i hr k)
  unfold ell
  by_cases hi : i ∈ s
  · rw [factor_paid A l h hi, need,ite_eq_left hi,sum_range_succ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add_left (single_le_sum (f := fun j => value A i j k)
      (fun _ _ => value_nonneg ..) (mem_range.mpr (Nat.lt_succ_self _))) _
  · rw [need,ite_eq_right hi]
    have ht : value A i (a (some i)) k ≤ ∑ j ∈ range (a (some i)+1), value A i j k :=
      single_le_sum (f := fun j => value A i j k) (fun _ _ => value_nonneg ..)
        (mem_range.mpr (Nat.lt_succ_self _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1+l*|k|))
    by_cases hu : u = some i
    · subst u
      rw [factor_horizontal A l a hi hl]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (value_nonneg ..)
    · rw [factor_free A l a hi hu]
      exact le_mul_of_one_le_left (value_nonneg ..) (le_add_of_nonneg_right (by positivity))

end Weights

section Convolution

open MeasureTheory Filter Gsqg.VerticalJet

variable {n : ℕ} {μ : Measure ℝ} [SigmaFinite μ]

/-- Monotonicity of actual convolution densities. The assertion
is almost everywhere with respect to the full frequency measure,
so no atom can be removed. -/
theorem star_mono (hm : Push.FrequencyMeasure μ)
    {f g : Fin n → ℝ → ℝ≥0∞} (h : ∀ i t, f i t ≤ g i t) :
    Push.star μ f ≤ᵐ[μ] Push.star μ g := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) ?_
  intro S hS _
  rw [hm.setLIntegral_star f hS, hm.setLIntegral_star g hS]
  exact lintegral_mono fun k => Finset.prod_le_prod (fun i _ => h i (k i))

variable {E : Set ℝ} [CompactSpace E] (μ : Measure ℝ)
    (A : Fin n → ℝ → Jet E m) (l : ℝ)

/-- The actual output majorant in the sup estimate before grouping. -/
def raw (a : Index (Fin n)) (u : Option (Fin n)) (s : Finset (Fin n)) : ℝ → ℝ≥0∞ :=
  Push.star μ (fun i t => ENNReal.ofReal (factor A l a u s i t))

/-- The product of ℓ-norm densities at the indicated orders. -/
def product (r : Fin n → ℕ) : ℝ → ℝ≥0∞ :=
  Push.star μ (fun i t => ENNReal.ofReal (ell A l i (r i) t))

/-- The first sum of (b) uses the unweighted m-th derivative in one
slot, reserving the horizontal weights for all other slots. -/
def verticalTop (i : Fin n) : ℝ → ℝ≥0∞ :=
  Push.star μ (fun j t => ENNReal.ofReal (if j = i then value A i m t else ell A l j 1 t))

variable {μ} [SigmaFinite μ] {a : Index (Fin n)} {u : Option (Fin n)} {s : Finset (Fin n)}

theorem raw_le (hμ : Push.FrequencyMeasure μ) (hl : 0 ≤ l)
    (h : Selected m a u s) {r : Fin n → ℕ} (hr : need a s ≤ r) :
    raw μ A l a u s ≤ᵐ[μ] product μ A l r :=
  star_mono hμ (fun i t => ENNReal.ofReal_le_ofReal (factor_bound A l hl h (hr i) t))

theorem raw_top (hμ : Push.FrequencyMeasure μ) (hl : 0 ≤ l) (hm : 1 ≤ m)
    (h : Selected m a none s) (ha : a ∈ through (Fin n) m)
    {i : Fin n} (hi : a (some i) = m) :
    raw μ A l a none s ≤ᵐ[μ] verticalTop μ A l i := by
  obtain ⟨hf,_,_,ho⟩ := h.top hm ha hi
  apply star_mono hμ
  intro j t
  apply ENNReal.ofReal_le_ofReal
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl, factor_free A l a hf (by simp) t,hi]
  · rw [ite_eq_right hj]
    exact factor_bound A l hl h (by simpa [highOrder,hj] using ho j) t

/-- The split into actual convolution products for the two parts of (c).
In the second alternative the differentiated profile is the original
profile, so its bound may be taken independent of m. -/
theorem raw_cases (hμ : Push.FrequencyMeasure μ) (hl : 0 ≤ l) (hm : 2 ≤ m)
    (h : Selected m a u s) (ha : a ∈ through (Fin n) m) :
    (raw μ A l a u s ≤ᵐ[μ] product μ A l (lowOrder m (slots a))) ∨
    ∃ i, exceptional m a i ∧ a none = 0 ∧
      raw μ A l a u s ≤ᵐ[μ] product μ A l (highOrder m i) := by
  rcases h.cases hm ha with ho | ⟨i,hi,h0,_,ho⟩
  · exact Or.inl (raw_le A l hμ hl h ho)
  · exact Or.inr ⟨i,hi,h0,raw_le A l hμ hl h ho⟩

end Convolution

section WienerSums

open MeasureTheory Filter Gsqg.VerticalJet

variable {E : Set ℝ} [CompactSpace E] {n : ℕ} {μ : Measure ℝ} [SigmaFinite μ]
    {A : Fin n → ℝ → Jet E m} {l : ℝ} {C : ℕ → ℝ≥0∞}

/-- Total coefficient bound for the lower-order terms. -/
def lowerConstant (C : ℕ → ℝ≥0∞) (m : ℕ) := ∑ i ∈ range (m+1), C i

theorem lowerConstant_le {a : Index (Fin n)} (ha : a ∈ through (Fin n) m)
    (C : ℕ → ℝ≥0∞) : C (a none) ≤ lowerConstant C m :=
  single_le_sum (f := C) (fun _ _ => zero_le)
    (mem_range.mpr (Nat.lt_succ_of_le ((degree_le a none).trans (mem_through.mp ha))))

/-- A single term before summing the Leibniz expansion. C(r) includes
the fixed kernel mass, 8ⁿ, and the sup norm of the r-th derivative of
the coefficient q. -/
def Entry (μ : Measure ℝ) (A : Fin n → ℝ → Jet E m) (l : ℝ) (C : ℕ → ℝ≥0∞)
    (a : Index (Fin n)) (u : Option (Fin n)) (T : ℝ → ℝ≥0∞) : Prop :=
  ∃ s, Selected m a u s ∧ ∀ᵐ k ∂μ, T k ≤ C (a none) * raw μ A l a u s k

omit [SigmaFinite μ] in
theorem of_estimates {a : Index (Fin n)} {u : Option (Fin n)} {s : Finset (Fin n)}
    {Q : ℕ → ℝ} {α c : ℝ} {χ : ℝ → ℝ} {q : ℝ → ℂ} {G : ℝ → C(E,ℂ)}
    (h : Selected m a u s)
    (hg : KernelFrequency.Estimates (m := fun _ => m) (input A l u) (fun i => a (some i))
      μ s l α c (Q (a none)) χ q G) :
    Entry μ A l (fun r => ENNReal.ofReal
      (c * Q r * 8^n * ∫ z, Multilinear.majorant α z ∂Multilinear.strip))
      a u (fun k => ENNReal.ofReal ‖G k‖) :=
  ⟨s,h,hg.sup⟩

/-- Full summation of the C⁰, X, Y and XY terms against the same
Wiener convolution, including the mixed frequency atoms. -/
theorem wiener_a {A : Fin n → ℝ → Jet E 1}
    (hμ : Push.FrequencyMeasure μ) (hl : 0 ≤ l) (hn : 2 ≤ n)
    {T : Index (Fin n) → Option (Fin n) → ℝ → ℝ≥0∞}
    (h : ∀ a ∈ through (Fin n) 1, ∀ u, Entry μ A l C a u (T a u)) :
    ∀ᵐ k ∂μ, (∑ a ∈ through (Fin n) 1, ∑ u,
      (multiplicity a : ℝ≥0∞) * T a u k) ≤
      (↑(3*n^2 : ℕ) : ℝ≥0∞) * (lowerConstant C 1 * product μ A l (fun _ => 1) k) := by
  let R := product μ A l (fun _ => 1)
  have ht : ∀ᵐ k ∂μ, ∀ a ∈ through (Fin n) 1, ∀ u, T a u k ≤ lowerConstant C 1 * R k := by
    apply (eventually_all_finset _).mpr
    intro a ha
    apply eventually_all.mpr
    intro u
    obtain ⟨s,hs,ht⟩ := h a ha u
    filter_upwards [ht,raw_le A l hμ hl hs (r := fun _ => 1) (hs.first ha)] with k ht hk
    exact ht.trans (mul_le_mul' (lowerConstant_le ha C) hk)
  filter_upwards [ht] with k hk
  simpa only [Fintype.card_fin] using
    tame_a_quadratic (by simpa using hn : 2 ≤ Fintype.card (Fin n)) (fun a u => T a u k) _ hk

/-- Part (b) keeps C(0) on the high derivative and uses the unweighted
top norm, even though all remaining factors carry the frequency weight. -/
theorem wiener_b (hμ : Push.FrequencyMeasure μ) (hl : 0 ≤ l) (hm : 1 ≤ m)
    {T : Index (Fin n) → ℝ → ℝ≥0∞}
    (h : ∀ a ∈ degree (Fin n) m, Entry μ A l C a none (T a)) :
    ∀ᵐ k ∂μ, (∑ a ∈ degree (Fin n) m, (multiplicity a : ℝ≥0∞) * T a k) ≤
      C 0 * (∑ i, verticalTop μ A l i k) +
      (↑((m+1)^m) : ℝ≥0∞) * (lowerConstant C m *
        ∑ S ∈ supports (Fin n) m, product μ A l (lowOrder m S) k) := by
  have ht : ∀ᵐ k ∂μ, ∀ a ∈ degree (Fin n) m,
      (∀ i, a (some i) = m → T a k ≤ C 0 * verticalTop μ A l i k) ∧
      ((∀ i, a (some i) < m) → T a k ≤
        lowerConstant C m * product μ A l (lowOrder m (slots a)) k) := by
    apply (eventually_all_finset _).mpr
    intro a ha
    have ht := mem_through.mpr (mem_degree.mp ha).le
    obtain ⟨s,hs,hf⟩ := h a ha
    apply Eventually.and
    · apply eventually_all.mpr
      intro i
      by_cases hi : a (some i) = m
      · filter_upwards [hf,raw_top A l hμ hl hm hs ht hi] with k h₁ h₂
        rw [(single_case ht hi).2.1] at h₁
        exact fun _ => h₁.trans (mul_le_mul_right h₂ _)
      · exact Eventually.of_forall fun _ he => (hi he).elim
    · by_cases hr : ∀ i, a (some i) < m
      · filter_upwards [hf,raw_le A l hμ hl hs (hs.vertical ht hr)] with k h₁ h₂
        exact fun _ => h₁.trans (mul_le_mul' (lowerConstant_le ht C) h₂)
      · exact Eventually.of_forall fun _ he => (hr he).elim
  filter_upwards [ht] with k hk
  rw [Finset.mul_sum,Finset.mul_sum (supports (Fin n) m)]
  exact tame_b (fun a => T a k) (fun i => C 0 * verticalTop μ A l i k)
    (fun S => lowerConstant C m * product μ A l (lowOrder m S) k)
    (fun a ha => (hk a ha).1) (fun a ha => (hk a ha).2)

/-- Part (c) summed over all orders and horizontal insertions. Only
C(0) multiplies the top-order products. -/
theorem wiener_c (hμ : Push.FrequencyMeasure μ) (hl : 0 ≤ l) (hn : 2 ≤ n) (hm : 2 ≤ m)
    {T : Index (Fin n) → Option (Fin n) → ℝ → ℝ≥0∞}
    (h : ∀ a ∈ through (Fin n) m, ∀ u, Entry μ A l C a u (T a u)) :
    ∀ᵐ k ∂μ, (∑ a ∈ through (Fin n) m, ∑ u,
      (multiplicity a : ℝ≥0∞) * T a u k) ≤
      (↑(4*n^2 : ℕ) : ℝ≥0∞) * (C 0 * ∑ i, product μ A l (highOrder m i) k) +
      (↑(2*(m+1)^(m+1)*n : ℕ) : ℝ≥0∞) * (lowerConstant C m *
        ∑ S ∈ supports (Fin n) m, product μ A l (lowOrder m S) k) := by
  have ht : ∀ᵐ k ∂μ, ∀ a ∈ through (Fin n) m, ∀ u,
      T a u k ≤ lowerConstant C m * product μ A l (lowOrder m (slots a)) k ∨
      ∃ i, exceptional m a i ∧ T a u k ≤ C 0 * product μ A l (highOrder m i) k := by
    apply (eventually_all_finset _).mpr
    intro a ha
    apply eventually_all.mpr
    intro u
    obtain ⟨s,hs,ht⟩ := h a ha u
    rcases raw_cases A l hμ hl hm hs ha with hr|⟨i,hi,h₀,hr⟩
    · filter_upwards [ht,hr] with k h₁ h₂
      exact Or.inl (h₁.trans (mul_le_mul' (lowerConstant_le ha C) h₂))
    · filter_upwards [ht,hr] with k h₁ h₂
      rw [h₀] at h₁
      exact Or.inr ⟨i,hi,h₁.trans (mul_le_mul_right h₂ _)⟩
  filter_upwards [ht] with k hk
  have he := tame_c (by simpa using hn : 2 ≤ Fintype.card (Fin n)) (fun a u => T a u k)
    (fun i => C 0 * product μ A l (highOrder m i) k)
    (fun S => lowerConstant C m * product μ A l (lowOrder m S) k) hk
  simpa only [Fintype.card_fin, ← Finset.mul_sum] using he

end WienerSums

end Gsqg.ModeCount
