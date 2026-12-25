module

public import Gsqg.ModeContinuity
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-!
# Leibniz rule for the multilinear modes

Section 3, Lemma 3.7. A multi-index has coordinates indexed by Option ι,
with none assigned to q. The combinatorial lemma collects equal terms
after one application of the first-order identity.
-/

noncomputable section

open Filter Set MeasureTheory Function
open scoped Topology
open Gsqg.Multilinear Gsqg.CauchyKernel

namespace Gsqg.ModeLeibniz

section Combinatorics

variable {β : Type*} [Fintype β] [DecidableEq β] {m : ℕ}

def inc (a : β → ℕ) (i : β) : β → ℕ := update a i (a i + 1)

def dec (a : β → ℕ) (i : β) : β → ℕ := update a i (a i - 1)

theorem sum_inc (a : β → ℕ) (i : β) :
    ∑ j, inc a i j = (∑ j, a j) + 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ a (Finset.mem_univ i)]
  have he : ∑ j ∈ Finset.univ.erase i, inc a i j = ∑ j ∈ Finset.univ.erase i, a j := by
    exact Finset.sum_congr rfl fun _ hj => update_of_ne (Finset.mem_erase.mp hj).1 _ _
  rw [he, inc, update_self]
  omega

theorem prod_inc (a : β → ℕ) (i : β) :
    ∏ j, (inc a i j).factorial = (a i + 1) * ∏ j, (a j).factorial := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => (a j).factorial) (Finset.mem_univ i)]
  have he : ∏ j ∈ Finset.univ.erase i, (inc a i j).factorial =
      ∏ j ∈ Finset.univ.erase i, (a j).factorial := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [inc, update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he, inc, update_self, Nat.factorial_succ, mul_assoc]

theorem multinomial_inc (a : β → ℕ) (i : β) :
    ((∑ j, a j)+1) * Nat.multinomial Finset.univ a =
      inc a i i * Nat.multinomial Finset.univ (inc a i) := by
  have he := Nat.multinomial_spec Finset.univ (inc a i)
  rw [sum_inc, Nat.factorial_succ, prod_inc] at he
  have hp : 0 < ∏ j, (a j).factorial :=
    Finset.prod_pos (fun _ _ => Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_left hp
  calc
    _ = ((∑ j, a j)+1) * ((∑ j, a j).factorial) := by
      rw [mul_left_comm, Nat.multinomial_spec]
    _ = _ := by
      rw [← he, show inc a i i = a i + 1 from update_self ..]
      ring

omit [Fintype β] in
theorem dec_inc (a : β → ℕ) (i : β) : dec (inc a i) i = a := by
  simp [inc, dec]

omit [Fintype β] in
theorem inc_dec {a : β → ℕ} {i : β} (h : 0 < a i) : inc (dec a i) i = a := by
  simp [inc, dec, Nat.sub_add_cancel h]

/-- Reindex the terms which place the next derivative in coordinate i. -/
theorem sum_push (i : β) (f : (β → ℕ) → ℂ) (m : ℕ) :
    (∑ a ∈ Finset.piAntidiag Finset.univ m, f (inc a i)) =
      ∑ b ∈ (Finset.piAntidiag Finset.univ (m+1)).filter (fun b => 0 < b i), f b := by
  apply Finset.sum_bij' (fun a _ => inc a i) (fun b _ => dec b i)
  · intro a ha
    have he := (Finset.mem_piAntidiag.mp ha).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr
      ⟨by rw [sum_inc,he],fun _ _ => Finset.mem_univ _⟩,by simp [inc]⟩
  · intro b hb
    obtain ⟨hb,hbi⟩ := Finset.mem_filter.mp hb
    have he := sum_inc (dec b i) i
    rw [inc_dec hbi, (Finset.mem_piAntidiag.mp hb).1] at he
    exact Finset.mem_piAntidiag.mpr ⟨(Nat.add_right_cancel he).symm,fun _ _ => Finset.mem_univ _⟩
  · exact fun _ _ => dec_inc ..
  · exact fun _ hb => inc_dec (Finset.mem_filter.mp hb).2
  · exact fun _ _ => rfl

theorem push_multinomial (i : β) (f : (β → ℕ) → ℂ) (m : ℕ) :
    ((m:ℂ) + 1) * (∑ a ∈ Finset.piAntidiag Finset.univ m,
      (Nat.multinomial Finset.univ a : ℂ) * f (inc a i)) =
      ∑ b ∈ Finset.piAntidiag Finset.univ (m+1),
        (b i : ℂ) * Nat.multinomial Finset.univ b * f b := by
  let g := fun b : β → ℕ => (b i : ℂ) * Nat.multinomial Finset.univ b * f b
  rw [Finset.mul_sum]
  calc
    _ = ∑ a ∈ Finset.piAntidiag Finset.univ m, g (inc a i) := by
      apply Finset.sum_congr rfl
      intro a ha
      have h := multinomial_inc a i
      rw [(Finset.mem_piAntidiag.mp ha).1] at h
      unfold g
      rw [← mul_assoc]
      exact congrArg (· * f (inc a i)) (by exact_mod_cast h)
    _ = _ := by
      rw [sum_push, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : 0 < b i
      · rw [ite_eq_left h]
      · simp [Nat.eq_zero_of_not_pos h]

/-- Multinomial recursion with an arbitrary function of the multi-index. -/
theorem collect (f : (β → ℕ) → ℂ) (m : ℕ) :
    (∑ a ∈ Finset.piAntidiag Finset.univ m, (Nat.multinomial Finset.univ a : ℂ) *
      ∑ i, f (inc a i)) =
    ∑ b ∈ Finset.piAntidiag Finset.univ (m+1), (Nat.multinomial Finset.univ b : ℂ) * f b := by
  simp_rw [Finset.mul_sum]
  apply mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero m : (m:ℂ)+1 ≠ 0)
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [push_multinomial]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum,
    (Finset.mem_piAntidiag.mp hb).1, Nat.cast_add, Nat.cast_one, mul_assoc]

end Combinatorics

section Expansion

variable {β : Type*} [Fintype β] [DecidableEq β] {m : ℕ}
    {U : (β → ℕ) → ℝ → ℂ} {E : Set ℝ}

/-- The r-th Leibniz sum with its multinomial coefficients. -/
def expansion (U : (β → ℕ) → ℝ → ℂ) (r : ℕ) (y : ℝ) : ℂ :=
  ∑ a ∈ Finset.piAntidiag Finset.univ r, (Nat.multinomial Finset.univ a : ℂ) * U a y

theorem expansion_step
    (hd : ∀ a, (∑ i, a i) < m → ∀ y ∈ E,
      HasDerivWithinAt (U a) (∑ i, U (inc a i) y) E y)
    {r : ℕ} (hr : r < m) {y : ℝ} (hy : y ∈ E) :
    HasDerivWithinAt (expansion U r) (expansion U (r+1) y) E y := by
  unfold expansion
  rw [← collect (fun b => U b y)]
  refine HasDerivWithinAt.fun_sum (A := fun a t =>
    (Nat.multinomial Finset.univ a : ℂ) * U a t) ?_
  intro a ha
  exact (hd a ((Finset.mem_piAntidiag.mp ha).1.trans_lt hr) y hy).const_mul _

theorem iterated_expansion (hu : UniqueDiffOn ℝ E)
    (hd : ∀ a, (∑ i, a i) < m → ∀ y ∈ E,
      HasDerivWithinAt (U a) (∑ i, U (inc a i) y) E y)
    {r : ℕ} (hr : r ≤ m) :
    EqOn (iteratedDerivWithin r (U 0) E) (expansion U r) E := by
  induction r with
  | zero =>
    intro y _
    simp [expansion, Nat.multinomial]
  | succ r ih =>
    intro y hy
    have he := ih (by omega)
    rw [iteratedDerivWithin_succ, derivWithin_congr he (he hy)]
    exact (expansion_step hd hr hy).derivWithin (hu y hy)

/-- The induction from the first derivative to the C^m identity. -/
theorem leibniz (hu : UniqueDiffOn ℝ E)
    (hc : ∀ a, (∑ i, a i) ≤ m → ContinuousOn (U a) E)
    (hd : ∀ a, (∑ i, a i) < m → ∀ y ∈ E,
      HasDerivWithinAt (U a) (∑ i, U (inc a i) y) E y) :
    ContDiffOn ℝ m (U 0) E ∧
      ∀ r ≤ m, EqOn (iteratedDerivWithin r (U 0) E) (expansion U r) E := by
  refine ⟨?_, fun _ hr => iterated_expansion hu hd hr⟩
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu]
  constructor
  · intro r hr
    refine ContinuousOn.congr ?_ (iterated_expansion hu hd hr)
    refine continuousOn_finsetSum _ (fun a ha => continuousOn_const.mul ?_)
    exact hc a ((Finset.mem_piAntidiag.mp ha).1.trans_le hr)
  · intro r hr
    exact (show DifferentiableOn ℝ (expansion U r) E from
      fun _ hy => (expansion_step hd hr hy).differentiableWithinAt).congr
      (fun _ hy => iterated_expansion hu hd hr.le hy)

end Expansion

section Profiles

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

omit [DecidableEq ι] in
/-- The number of derivatives on any one factor is at most the total. -/
theorem degree_le (a : Option ι → ℕ) (i : Option ι) : a i ≤ ∑ j, a j :=
  Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- At most one input may have exhausted its C^m regularity. Choose
it as one of the free indices of Lemma 3.6. -/
theorem available (hn : 2 ≤ Fintype.card ι) (hm : 1 ≤ m)
    {a : Option ι → ℕ} (ha : (∑ j, a j) ≤ m) :
    ∃ s : Finset ι, s.card + 2 = Fintype.card ι ∧ ∀ i ∈ s, a (some i) < m := by
  have h : ∃ i : ι, ∀ j : ι, j ≠ i → a (some j) < m := by
    by_cases h : ∃ i : ι, a (some i) = m
    · obtain ⟨i,hi⟩ := h
      refine ⟨i, fun j hji => ?_⟩
      have hj : some j ∈ Finset.univ.erase (some i) := by simp [hji]
      have hle := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hj
      rw [← Finset.add_sum_erase _ a (Finset.mem_univ (some i))] at ha
      omega
    · obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
      exact ⟨i,fun j _ => lt_of_le_of_ne ((degree_le a (some j)).trans ha)
        (fun he => h ⟨j,he⟩)⟩
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card hn i
  exact ⟨(Finset.univ.erase i).erase j,(ModeContinuity.two_free hj.symm).2.2,
    fun t ht => hi t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1⟩

/-- Concrete compact profile with the two components from §3.1. -/
def plus (ε : ℝ) : Set ℝ := Icc (1-ε) (1+ε)
def minus (ε : ℝ) : Set ℝ := Icc (-1-ε) (-1+ε)
def profile (ε : ℝ) : Set ℝ := plus ε ∪ minus ε

theorem compact (ε : ℝ) : IsCompact (profile ε) :=
  isCompact_Icc.union isCompact_Icc

theorem unique {ε : ℝ} (hε : 0 < ε) : UniqueDiffOn ℝ (profile ε) := by
  intro u hu
  rcases hu with hu|hu
  · exact (uniqueDiffOn_Icc (show 1-ε < 1+ε by linarith) _ hu).mono subset_union_left
  · exact (uniqueDiffOn_Icc (show -1-ε < -1+ε by linarith) _ hu).mono subset_union_right

/-- For any point of the profile choose a convex component which
agrees with the whole profile in an open neighbourhood of that point. -/
theorem component {ε y : ℝ} (hε : ε ≤ 1/10) (hy : y ∈ profile ε) :
    ∃ J : Set ℝ, Convex ℝ J ∧ y ∈ J ∧ J ⊆ profile ε ∧ J =ᶠ[𝓝 y] profile ε := by
  rcases hy with hy | hy
  · refine ⟨plus ε, convex_Icc .., hy, subset_union_left, ?_⟩
    have hn : y ∉ minus ε := fun h => by
      have h' := profile_separation hε hy h
      norm_num at h'
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hn] with u hu
    exact (or_iff_left hu).symm
  · refine ⟨minus ε, convex_Icc .., hy, subset_union_right, ?_⟩
    have hn : y ∉ plus ε := fun h => by
      have h' := profile_separation hε h hy
      norm_num at h'
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hn] with u hu
    exact (or_iff_right hu).symm

variable {ε : ℝ} {g q : ℝ → ℂ}

def jet (ε : ℝ) (g : ℝ → ℂ) (r : ℕ) : ℝ → ℂ :=
  (profile ε).indicator (iteratedDerivWithin r g (profile ε))

theorem jet_continuous (hε : 0 < ε) (hg : ContDiffOn ℝ m g (profile ε))
    {r : ℕ} (hr : r ≤ m) : ContinuousOn (jet ε g r) (profile ε) :=
  (hg.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hr) (unique hε)).congr
    (fun _ ht => indicator_of_mem ht _)

theorem jet_measurable (hε : 0 < ε) (hg : ContDiffOn ℝ m g (profile ε))
    {r : ℕ} (hr : r ≤ m) : Measurable (jet ε g r) := by
  refine measurable_of_restrict_of_restrict_compl (compact ε).measurableSet
    (jet_continuous hε hg hr).domRestrict.measurable ?_
  have he : (profile ε)ᶜ.domRestrict (jet ε g r) = fun _ => 0 := by
    funext t
    exact indicator_of_notMem t.property _
  rw [he]
  exact measurable_const

theorem jet_derivative (hε : 0 < ε) (hg : ContDiffOn ℝ m g (profile ε))
    {r : ℕ} (hr : r < m) {y : ℝ} (hy : y ∈ profile ε) :
    HasDerivWithinAt (jet ε g r) (jet ε g (r+1) y) (profile ε) y := by
  rw [jet, jet, indicator_of_mem hy, iteratedDerivWithin_succ]
  have h := hg.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hr) (unique hε) y hy
  exact h.hasDerivWithinAt.congr (fun _ ht => indicator_of_mem ht _) (indicator_of_mem hy _)

/-- All derivatives up to and including the last one vanish on the
boundary because their continuous restrictions vanish on the exterior. -/
theorem weight_vanishes (hq : ContDiff ℝ m q) (hs : ∀ t ∉ profile ε, q t = 0)
    {r : ℕ} (hr : r ≤ m) {y : ℝ} (hy : y ∉ interior (profile ε)) :
    iteratedDeriv r q y = 0 := by
  have hc := hq.continuous_iteratedDeriv r (Nat.cast_le.mpr hr)
  have he : EqOn (iteratedDeriv r q) (fun _ => (0:ℂ)) (profile ε)ᶜ := by
    intro u hu
    have h : q =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [(compact ε).isClosed.isOpen_compl.mem_nhds hu] with v hv
      exact hs v hv
    rw [h.iteratedDeriv_eq r]
    simp
  exact he.closure hc continuous_const (by rwa [closure_compl])

end Profiles

section Bounds

variable {ε : ℝ} {m r : ℕ} {g : ℝ → ℂ}

/-- A single constant controls the sup norm and, where needed, the
first differences on both components. -/
theorem jet_bound (hε : 0 < ε) (he : ε ≤ 1/10) (hg : ContDiffOn ℝ m g (profile ε))
    (hr : r ≤ m) :
    ∃ B : ℝ, (∀ y ∈ profile ε, ‖jet ε g r y‖ ≤ B) ∧ (r < m →
      ∀ y ∈ profile ε, ∀ t ∈ profile ε, ‖jet ε g r y - jet ε g r t‖ ≤ 2 * |y-t| * B) := by
  obtain ⟨b,hb⟩ := (compact ε).exists_bound_of_continuousOn (jet_continuous hε hg hr)
  by_cases h : r < m
  · obtain ⟨D,hD⟩ := (compact ε).exists_bound_of_continuousOn (jet_continuous hε hg h)
    let B := max b D
    have hB (u : ℝ) (hu : u ∈ profile ε) : ‖jet ε g r u‖ ≤ B :=
      (hb _ hu).trans (le_max_left ..)
    refine ⟨B,hB,fun _ y hy t ht => ?_⟩
    have hpos := (norm_nonneg _).trans (hB y hy)
    have hfar (hd : 1 ≤ |y-t|) : ‖jet ε g r y - jet ε g r t‖ ≤ 2 * |y-t| * B := by
      refine (norm_sub_le ..).trans ((add_le_add (hB y hy) (hB t ht)).trans ?_)
      nlinarith
    have hnear (J : Set ℝ) (hj : Convex ℝ J) (hs : J ⊆ profile ε) (hy' : y ∈ J)
        (ht' : t ∈ J) : ‖jet ε g r y - jet ε g r t‖ ≤ 2 * |y-t| * B := by
      have hd : ∀ u ∈ J, HasDerivWithinAt (jet ε g r) (jet ε g (r+1) u) J u :=
        fun _ hu => (jet_derivative hε hg h (hs hu)).mono hs
      have hdb : ∀ u ∈ J, ‖jet ε g (r+1) u‖ ≤ B :=
        fun _ hu => (hD _ (hs hu)).trans (le_max_right ..)
      refine (hj.norm_image_sub_le_of_norm_hasDerivWithin_le hd hdb ht' hy').trans ?_
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (y-t)]
    rcases hy with hy|hy <;> rcases ht with ht|ht
    · exact hnear _ (convex_Icc ..) subset_union_left hy ht
    · exact hfar (profile_separation he hy ht)
    · exact hfar (by rw [abs_sub_comm]; exact profile_separation he ht hy)
    · exact hnear _ (convex_Icc ..) subset_union_right hy ht
  · exact ⟨b,hb,fun hh => (h hh).elim⟩

/-- Data and hypotheses of Lemma 3.7. No estimates or integrability
properties are part of these hypotheses. -/
structure Data (ι : Type*) [Fintype ι] (m : ℕ) where
  α : ℝ
  c : ℝ
  ε : ℝ
  lambda : ℝ
  χ : ℝ → ℝ
  k : ι → ℝ
  q : ℝ → ℂ
  g : ι → ℝ → ℂ
  alpha_pos : 0 < α
  alpha_lt : α < 1
  scale : 0 ≤ lambda
  small : 0 < ε
  upper : ε ≤ 1/10
  nonneg : 0 ≤ c
  card : 2 ≤ Fintype.card ι
  order : 1 ≤ m
  cutoff : Measurable χ
  cutoff_bound : ∀ r, |χ r| ≤ 1
  regular : ContDiff ℝ m q
  support : ∀ t ∉ profile ε, q t = 0
  inputs : ∀ i, ContDiffOn ℝ m (g i) (profile ε)

end Bounds

namespace Data

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (P : Data ι m)
    {a : Option ι → ℕ}

/-- Differentiating the profile coefficient uses the none coordinate. -/
def L (a : Option ι → ℕ) : ℝ → ℝ × ℝ → ℂ :=
  coefficient (Fintype.card ι-1) P.α P.c P.χ (iteratedDeriv (a none) P.q)

def A (a : Option ι → ℕ) (i : ι) (_ : ℝ) : ℝ → ℂ :=
  jet P.ε (P.g i) (a (some i))

def U (a : Option ι → ℕ) (y : ℝ) : ℂ :=
  mode (P.L a y) P.lambda y (P.A a) P.k

/-- Verify the absolute convergence hypotheses for every summand
including the terms of total order exactly m. -/
theorem admissible (ha : (∑ j, a j) ≤ m) :
    Admissible (Measure.dirac 0) P.α P.lambda (profile P.ε) (profile P.ε) (P.L a) (P.A a) := by
  obtain ⟨s,hs,hs'⟩ := available P.card P.order ha
  have ht (j : Option ι) := (degree_le a j).trans ha
  have hq := P.regular.continuous_iteratedDeriv (a none) (Nat.cast_le.mpr (ht none))
  have hv : ∀ t ∉ profile P.ε, iteratedDeriv (a none) P.q t = 0 :=
    fun _ h => weight_vanishes P.regular P.support (ht _) (fun hv => h (interior_subset hv))
  obtain ⟨Q,hQ⟩ := (compact P.ε).exists_bound_of_continuousOn hq.continuousOn
  have hQ' (t : ℝ) : ‖iteratedDeriv (a none) P.q t‖ ≤ max 0 Q := by
    by_cases h : t ∈ profile P.ε
    · exact (hQ t h).trans (le_max_right ..)
    · rw [hv _ h, norm_zero]
      exact le_max_left ..
  choose B hB hD using fun i => jet_bound P.small P.upper (P.inputs i) (ht (some i))
  refine ⟨s,fun i _ => B i,P.c * max 0 Q, fun y hy => ?_⟩
  have h : Inputs (Measure.dirac 0) s P.lambda y (profile P.ε) (P.A a) (fun i _ => B i) := by
    refine ⟨hs,P.scale,hy,fun i => ?_,fun i _ => hB i,
      fun i hi _ => hD i (hs' i hi) _ hy, fun _ _ => integrable_dirac (by simp),
      fun _ _ => integrable_dirac (by simp)⟩
    exact (jet_measurable P.small (P.inputs i) (ht (some i))).comp measurable_snd
  exact ⟨h, coefficient_bound_card P.alpha_pos P.alpha_lt P.nonneg P.cutoff
    P.cutoff_bound hq hQ' hv h⟩

/-- The ordinary mode estimates hold uniformly in y for each fixed
derivative distribution. -/
theorem control (ha : (∑ j, a j) ≤ m) :
    ∃ b, Integrable b strip ∧ ∀ y ∈ profile P.ε,
      Integrable (integrand (P.L a y) P.lambda 0 y (P.A a) P.k) strip ∧
      ∀ z, ‖integrand (P.L a y) P.lambda 0 y (P.A a) P.k z‖ ≤ b z := by
  obtain ⟨s,B,C,H⟩ := P.admissible ha
  refine ⟨_, ((majorant_integrable P.alpha_pos P.alpha_lt).const_mul
    (C * 8 ^ Fintype.card ι)).const_mul
    (∏ i, weight s P.lambda B i (P.k i)),fun y hy => ?_⟩
  exact ⟨(mode_estimate 0 P.alpha_pos P.alpha_lt (H y hy).1 (H y hy).2 P.k).1,
    integrand_bound 0 P.alpha_pos (H y hy).1 (H y hy).2 P.k⟩

theorem continuous (ha : (∑ j, a j) ≤ m) : ContinuousOn (P.U a) (profile P.ε) := by
  obtain ⟨s,B,C,H⟩ := P.admissible ha
  have h := spectral_continuousOn 0 P.k P.alpha_pos P.alpha_lt
    (fun y hy => (H y hy).1) (fun y hy => (H y hy).2)
    (fun i _ => jet_continuous P.small (P.inputs i) ((degree_le a (some i)).trans ha))
    (fun z => (coefficient_continuous _ P.α P.c P.χ
      (P.regular.continuous_iteratedDeriv _ (Nat.cast_le.mpr ((degree_le a none).trans ha)))
      z).continuousOn)
  change ContinuousOn (fun y => mode (P.L a y) P.lambda y (P.A a) P.k) _
  simpa [spectral,phase] using h

def DA (a : Option ι → ℕ) (i : ι) (_ : ℝ) : ℝ → ℂ :=
  jet P.ε (P.g i) (a (some i) + 1)

/-- Differentiate a single occurrence of an input, leaving the other
indices (and the frequency arguments) unchanged. -/
theorem update_A (a : Option ι → ℕ) (i : ι) :
    P.A (inc a (some i)) = update (P.A a) i (P.DA a i) := by
  funext j t y
  by_cases h : j = i
  · subst j
    simp [A,DA,inc]
  · simp [A,inc,h]

theorem A_none (a : Option ι → ℕ) : P.A (inc a none) = P.A a := by
  funext i t y
  simp [A,inc]

theorem L_some (a : Option ι → ℕ) (i : ι) : P.L (inc a (some i)) = P.L a := by
  simp [L, inc]

def F (a : Option ι → ℕ) (t : ℝ) : ℝ × ℝ → ℂ :=
  integrand (P.L a t) P.lambda 0 t (P.A a) P.k

omit [DecidableEq ι] in
theorem integral_F (a : Option ι → ℕ) (t : ℝ) : (∫ z, P.F a t z ∂strip) = P.U a t := by
  unfold F U
  rw [integral_mode]
  simp [phase]

/-- At endpoints the vertical derivative in the physical integrand
is still valid within the closed interval. -/
theorem integrand_step (ha : (∑ j, a j) < m) {y : ℝ} (hy : y ∈ profile P.ε)
    (z : ℝ × ℝ) :
    HasDerivWithinAt (fun u => P.F a u z) (∑ j, P.F (inc a j) y z) (profile P.ε) y := by
  have ht (j : Option ι) := (degree_le a j).trans_lt ha
  have hq (t : ℝ) : HasDerivAt (iteratedDeriv (a none) P.q)
      (iteratedDeriv (a none+1) P.q t) t := by
    rw [iteratedDeriv_succ]
    exact (P.regular.differentiable_iteratedDeriv _ (Nat.cast_lt.mpr (ht _)) t).hasDerivAt
  have hL : HasDerivWithinAt (fun t => P.L a t z) (P.L (inc a none) y z) (profile P.ε) y := by
    simp only [L, inc, update_self]
    exact (coefficient_hasDerivAt _ _ _ _ _ hq z).hasDerivWithinAt
  have hv (h : y-z.2 ∉ interior (profile P.ε)) :
      P.L a y z = 0 ∧ P.L (inc a none) y z = 0 := by
    simp [L, inc, coefficient, weight_vanishes P.regular P.support (ht none).le h,
      weight_vanishes P.regular P.support (show a none + 1 ≤ m from ht none) h]
  have hd : ∀ i k, ∀ u ∈ profile P.ε,
      HasDerivWithinAt (P.A a i k) (P.DA a i k u) (profile P.ε) u :=
    fun i _ _ hu => jet_derivative P.small (P.inputs i) (ht (some i)) hu
  rw [Fintype.sum_option]
  simp only [F, A_none, L_some, update_A]
  exact vertical_profile_rule 0 P.k z hy (fun _ h => h) hd hL hv (P.admissible ha.le)

/-- A single application of Leibniz's rule. Only finitely many
integrable envelopes are summed, each with its own free pair. -/
theorem derivative (ha : (∑ j, a j) < m) {y : ℝ} (hy : y ∈ profile P.ε) :
    HasDerivWithinAt (P.U a) (∑ j, P.U (inc a j) y) (profile P.ε) y := by
  obtain ⟨J,hj,hy',hs,he⟩ := component P.upper hy
  obtain ⟨_,_,hi⟩ := P.control ha.le
  choose b hb h using fun j => P.control (a := inc a j) (by rw [sum_inc]; exact ha)
  let D := fun u z => ∑ j, P.F (inc a j) u z
  have hD (z : ℝ × ℝ) (u : ℝ) (hu : u ∈ J) : ‖D u z‖ ≤ ∑ j, b j z :=
    (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => (h j u (hs hu)).2 z)
  have hdiff (z : ℝ × ℝ) (u : ℝ) (hu : u ∈ J) :
      HasDerivWithinAt (fun t => P.F a t z) (D u z) J u :=
    (P.integrand_step ha (hs hu) z).mono hs
  have hd := derivative_within_integral hj hy' (F := P.F a) (D := D)
    (fun u hu => (hi u (hs hu)).1) hdiff hD (integrable_finsetSum _ (fun j _ => hb j))
  have hi' (j : Option ι) : Integrable (P.F (inc a j) y) strip := (h j y hy).1
  unfold D at hd
  rw [integral_finsetSum _ (f := fun j => P.F (inc a j) y) (fun j _ => hi' j)] at hd
  simp_rw [integral_F] at hd
  exact hd.congr_set he

/-- Simultaneous regularity and all derivative identities. -/
theorem all_orders :
    ContDiffOn ℝ m (P.U 0) (profile P.ε) ∧
    ∀ r ≤ m, EqOn (iteratedDerivWithin r (P.U 0) (profile P.ε))
      (expansion P.U r) (profile P.ε) :=
  leibniz (unique P.small) (fun _ => P.continuous)
    (fun _ ha _ hy => P.derivative ha hy)

def M (q : ℝ → ℂ) (g : ι → ℝ → ℂ) (y : ℝ) : ℂ :=
  mode (coefficient (Fintype.card ι - 1) P.α P.c P.χ q y)
    P.lambda y (fun i _ => g i) P.k

omit [DecidableEq ι] in
/-- Remove the auxiliary zero extensions in each derivative term. -/
theorem term_eq (ha : (∑ j, a j) ≤ m) {y : ℝ} (hy : y ∈ profile P.ε) :
    P.U a y = P.M (iteratedDeriv (a none) P.q)
      (fun i => iteratedDerivWithin (a (some i)) (P.g i) (profile P.ε)) y := by
  have hs (t : ℝ) (ht : t ∉ profile P.ε) : iteratedDeriv (a none) P.q t = 0 :=
    weight_vanishes P.regular P.support ((degree_le a none).trans ha)
      (fun h => ht (interior_subset h))
  exact ModeContinuity.mode_congr _ P.α P.c P.lambda P.k P.χ hs
    (a := fun i => jet P.ε (P.g i) (a (some i))) (fun _ _ ht => indicator_of_mem ht _) hy

omit [DecidableEq ι] in
theorem initial : EqOn (P.U 0) (P.M P.q P.g) (profile P.ε) := by
  intro y hy
  simpa only [Pi.zero_apply, iteratedDeriv_zero, iteratedDerivWithin_zero] using
    P.term_eq (a := 0) (by simp) hy

/-- Lemma 3.7, vertical Leibniz formula (nl:leibeq) on the entire
profile. The summation index set is exactly all nonnegative multi-indices
with sum r. The factor at none differentiates q. -/
theorem vertical :
    ContDiffOn ℝ m (P.M P.q P.g) (profile P.ε) ∧
      ∀ r ≤ m, ∀ y ∈ profile P.ε,
      iteratedDerivWithin r (P.M P.q P.g) (profile P.ε) y =
        ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Option ι)) r,
          (Nat.multinomial Finset.univ a : ℂ) *
            P.M (iteratedDeriv (a none) P.q)
              (fun i => iteratedDerivWithin (a (some i)) (P.g i) (profile P.ε)) y := by
  obtain ⟨hc,he⟩ := P.all_orders
  refine ⟨hc.congr (fun _ hy => (P.initial hy).symm),fun r hr y hy => ?_⟩
  rw [iteratedDerivWithin_congr P.initial.symm hy, he r hr hy]
  unfold expansion
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [P.term_eq ((Finset.mem_piAntidiag.mp ha).1.trans_le hr) hy]

/-- Multilinearity in a single factor is enough for the horizontal
identity. This argument does not use any spatial differentiability. -/
theorem scale_input (q : ℝ → ℂ) (g : ι → ℝ → ℂ) (y : ℝ) (i : ι) (c : ℂ) :
    P.M q (update g i (fun t => c * g i t)) y = c * P.M q g y := by
  unfold M mode
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  let h := update g i (fun t => c * g i t)
  let D := fun j => g j y - phase (-(P.lambda * P.k j * z.1)) * g j (y-z.2)
  have heq (j : ι) : h j y - phase (-(P.lambda * P.k j * z.1)) * h j (y-z.2) =
      (if j = i then c else 1) * D j := by
    by_cases hj : j = i
    · subst j
      simp [h,D]
      ring
    · simp [h,D,hj]
  change coefficient _ _ _ _ q y z * (∏ j, (h j y -
    phase (-(P.lambda * P.k j * z.1)) * h j (y-z.2))) = _
  simp_rw [heq]
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq' i (fun _ => c)]
  unfold D
  ring

/-- Lemma 3.7, the exact frequency sum identity. -/
theorem horizontal (y : ℝ) :
    (↑(P.lambda * ∑ j, P.k j) : ℂ) * P.M P.q P.g y =
      ∑ i, P.M P.q (update P.g i (fun t => (↑(P.lambda * P.k i) : ℂ) * P.g i t)) y := by
  simp_rw [P.scale_input]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, Finset.mul_sum]

end Data

section Factorial

/-- Identification with the factorial ratio printed in the paper. -/
theorem factorial_ratio {β : Type*} [Fintype β] [DecidableEq β] {r : ℕ}
    {a : β → ℕ} (ha : a ∈ Finset.piAntidiag Finset.univ r) :
    (Nat.multinomial Finset.univ a : ℂ) =
      (r.factorial : ℂ) / ∏ i, ((a i).factorial : ℂ) := by
  have h : (∏ i, ((a i).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  rw [eq_div_iff h, mul_comm]
  have h' := Nat.multinomial_spec Finset.univ a
  rw [(Finset.mem_piAntidiag.mp ha).1] at h'
  exact_mod_cast h'

end Factorial

end Gsqg.ModeLeibniz
