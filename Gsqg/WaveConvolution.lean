module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Finite Cauchy products in the wave estimates (nl:N6b)

The coefficient of degree n in an i-linear term uses positive input
degrees strictly below n. Summing through degree N+1 therefore needs
only the degree-N partial sums. All the comparisons below are finite.
-/

noncomputable section
open Finset
namespace Gsqg.WaveConvolution

/-- Ordered positive compositions, with each degree strictly below n. -/
def parts (n i : ℕ) : Finset (Fin i → Fin n) :=
  univ.filter fun ν => (∀ j, 0 < (ν j).val) ∧ ∑ j, (ν j).val = n

theorem mem_parts {n i : ℕ} {ν : Fin i → Fin n} :
    ν ∈ parts n i ↔ (∀ j, 0 < (ν j).val) ∧ ∑ j, (ν j).val = n := by
  simp only [parts,mem_filter,mem_univ,true_and]

/-- Even with a zero cutoff we keep the first-order term on the right. -/
private def degrees (N : ℕ) : Finset ℕ := insert 1 ((range (N-1)).image (· + 2))

private theorem mem_degrees {n N : ℕ} (hn : 0 < n) (hN : n ≤ N) : n ∈ degrees N := by
  by_cases h : n = 1
  · exact mem_insert.mpr (.inl h)
  exact mem_insert.mpr (.inr (mem_image.mpr ⟨n-2,mem_range.mpr (by omega),by omega⟩))

private theorem sum_degrees (a : ℕ → ℝ) (r : ℝ) (N : ℕ) :
    ∑ n ∈ degrees N, r^n * a n = a 1 * r + ∑ n ∈ range (N-1), r^(n+2) * a (n+2) := by
  have h : 1 ∉ (range (N-1)).image (· + 2) := by
    intro h
    obtain ⟨k,_,hk⟩ := mem_image.mp h
    omega
  rw [degrees,sum_insert h,sum_image (fun _ _ _ _ he => Nat.add_right_cancel he),pow_one,mul_comm r]

private def forget {i : ℕ} (p : Σ n : ℕ, Fin i → Fin (n+2)) : Fin i → ℕ :=
  fun j => (p.2 j).val

private theorem inj (N i : ℕ) :
    Set.InjOn (forget (i := i))
      (((range N).sigma fun n => parts (n+2) i) : Set (Σ n : ℕ, Fin i → Fin (n+2))) := by
  rintro ⟨n,ν⟩ hn ⟨m,μ⟩ hm h
  have hn' : (∑ j, (ν j).val) = n+2 := (mem_parts.mp (mem_sigma.mp hn).2).2
  have hm' : (∑ j, (μ j).val) = m+2 := (mem_parts.mp (mem_sigma.mp hm).2).2
  have hs : n+2 = m+2 := by
    rw [← hn',← hm']
    exact sum_congr rfl fun j _ => congrFun h j
  have he : n = m := Nat.add_right_cancel hs
  subst m
  have hv : ν = μ := funext fun j => Fin.ext (congrFun h j)
  rw [hv]

/-- Multilinear form with an independent nonnegative majorant in each
slot. This includes the mixed quadratic terms and tame estimates. -/
theorem multilinear {i : ℕ} (a : Fin i → ℕ → ℝ) (ha : ∀ j n, 0 ≤ a j n)
    {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    (∑ n ∈ range N, r^(n+2) * ∑ ν ∈ parts (n+2) i, ∏ j, a j (ν j).val) ≤
      ∏ j, (a j 1 * r + ∑ n ∈ range (N-1), r^(n+2) * a j (n+2)) := by
  simp_rw [← sum_degrees]
  rw [prod_univ_sum]
  simp only [mul_sum]
  rw [sum_sigma']
  apply sum_le_sum_of_injOn forget (inj N i)
  · rintro _ h
    obtain ⟨⟨n,ν⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hn,hν⟩ := mem_sigma.mp hp
    apply Fintype.mem_piFinset.mpr
    intro j
    have hk : n < N := mem_range.mp hn
    change (ν j).val ∈ degrees N
    exact mem_degrees ((mem_parts.mp hν).1 j) (by have := (ν j).isLt; omega)
  · rintro ⟨n,ν⟩ h
    have ht := (mem_parts.mp (mem_sigma.mp h).2).2
    simp only [forget,prod_mul_distrib,prod_pow_eq_pow_sum,ht,le_refl]
  · intro p _ _
    exact prod_nonneg fun j _ => mul_nonneg (pow_nonneg hr _) (ha j _)

/-- The pure i-fold Cauchy product, in the indexing of (nl:N6b). -/
theorem bound (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) {r : ℝ} (hr : 0 ≤ r)
    (N i : ℕ) (_hi : 2 ≤ i) :
    (∑ n ∈ range N, r^(n+2) * ∑ ν ∈ parts (n+2) i, ∏ j, a (ν j).val) ≤
      (a 1 * r + ∑ n ∈ range (N-1), r^(n+2) * a (n+2))^i := by
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    multilinear (fun _ : Fin i => a) (fun _ => ha) hr N

/-- Mixed quadratic product. When the second factor is supported off
the first harmonics, its leading term on the right is zero. -/
theorem mixed (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    (∑ n ∈ range N, r^(n+2) * ∑ ν ∈ parts (n+2) 2, a (ν 0).val * b (ν 1).val) ≤
      (a 1 * r + ∑ n ∈ range (N-1), r^(n+2) * a (n+2)) *
      (b 1 * r + ∑ n ∈ range (N-1), r^(n+2) * b (n+2)) := by
  let f : Fin 2 → ℕ → ℝ := fun i => if i = 0 then a else b
  have hf : ∀ i n, 0 ≤ f i n := by
    intro i n
    unfold f
    split
    · exact ha n
    · exact hb n
  simpa [Fin.prod_univ_two,f] using multilinear f hf hr N

/-- Sum over the admissible arities before applying a scalar power-series
bound. Extending the arity cutoff is legitimate by nonnegativity. -/
theorem arities (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) {r : ℝ} (hr : 0 ≤ r)
    (N d : ℕ) (hd : 2 ≤ d) (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∑ n ∈ range N, r^(n+2) * ∑ i ∈ Icc d (n+2), c i *
      ∑ ν ∈ parts (n+2) i, ∏ j, a (ν j).val) ≤
    ∑ i ∈ Icc d (N+1), c i *
      (a 1 * r + ∑ n ∈ range (N-1), r^(n+2) * a (n+2))^i := by
  let f (n i : ℕ) := ∑ ν ∈ parts (n+2) i, ∏ j, a (ν j).val
  calc
    _ ≤ ∑ n ∈ range N, ∑ i ∈ Icc d (N+1), c i * (r^(n+2) * f n i) := by
      apply sum_le_sum
      intro n hn
      have hlt := mem_range.mp hn
      refine le_trans (b := ∑ i ∈ Icc d (n+2), c i * (r^(n+2) * f n i)) ?_ ?_
      · rw [mul_sum]
        exact le_of_eq (sum_congr rfl fun i _ => mul_left_comm _ _ _)
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨hl,hu⟩ := mem_Icc.mp hi
        exact mem_Icc.mpr ⟨hl,by omega⟩
      · intro i _ _
        exact mul_nonneg (hc i) (mul_nonneg (pow_nonneg hr _)
          (sum_nonneg fun _ _ => prod_nonneg fun _ _ => ha _))
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i hi
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (bound a ha hr N i (hd.trans (mem_Icc.mp hi).1)) (hc i)

theorem weighted (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) {r : ℝ} (hr : 0 ≤ r)
    (N k d : ℕ) (hd : 2 ≤ d) :
    (∑ n ∈ range N, r^(n+2) * ∑ i ∈ Icc d (n+2), (i:ℝ)^k * 8^i *
      ∑ ν ∈ parts (n+2) i, ∏ j, a (ν j).val) ≤
    ∑ i ∈ Icc d (N+1), (i:ℝ)^k * 8^i *
      (a 1 * r + ∑ n ∈ range (N-1), r^(n+2) * a (n+2))^i :=
  arities a ha hr N d hd (fun i => (i:ℝ)^k * 8^i) (fun _ => by positivity)
