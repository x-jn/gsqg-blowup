module

public import Gsqg.WaveCoefficients
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Projected finite row bounds for the nonlinear wave

This proves the coefficient inequalities prior to summation in degree.
The regularity level enters only through the choice of norm on E.
-/

noncomputable section
namespace Gsqg.WaveCoefficients
open Finset
variable {E : Type*} [NormedAddCommGroup E]

section Projected

/-- The wave norm uses w k = 1 + λ_f |k|. -/
def mass (w : ℤ → ℝ) (K : Finset ℤ) (u : ℤ → E) := ∑ k ∈ K, w k * ‖u k‖

def window (n : ℕ) := Icc (-(n : ℤ)) (n : ℤ)
def pOne (n : ℕ) := (window n).filter fun k => |k| = 1
/-- On mean-free rows the complement is precisely P₂. -/
def pRest (n : ℕ) := (window n).filter fun k => ¬ |k| = 1

def X (w : ℤ → ℝ) (Z : Coeff E) (n : ℕ) := mass w (window n) (Z n)
def A (w : ℤ → ℝ) (Z : Coeff E) (n : ℕ) := mass w (pOne n) (Z n)
def B (w : ℤ → ℝ) (Z : Coeff E) (n : ℕ) := mass w (pRest n) (Z n)

variable {w : ℤ → ℝ} {K : Finset ℤ} {Z : Coeff E}

theorem mass_nonneg (hw : ∀ k, 0 ≤ w k) (K : Finset ℤ) (u : ℤ → E) :
    0 ≤ mass w K u := sum_nonneg fun k _ => mul_nonneg (hw k) (norm_nonneg _)

theorem split_mass (w : ℤ → ℝ) (Z : Coeff E) (n : ℕ) :
    X w Z n = A w Z n + B w Z n :=
  (sum_filter_add_sum_filter_not (window n) (fun k => |k| = 1)
    (fun k => w k * ‖Z n k‖)).symm

theorem mass_sum {ι : Type*} (s : Finset ι) (u : ι → ℤ → E)
    (hw : ∀ k, 0 ≤ w k) (K : Finset ℤ) :
    mass w K (fun k => ∑ i ∈ s, u i k) ≤ ∑ i ∈ s, mass w K (u i) := by
  unfold mass
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro k hk
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw _)

def lo (u : ℤ → E) (k : ℤ) := if |k| = 1 then u k else 0
def hi (u : ℤ → E) (k : ℤ) := if |k| = 1 then 0 else u k

theorem split_input (u : ℤ → E) : lo u + hi u = u := by
  funext k
  simp only [Pi.add_apply, lo, hi]
  split <;> simp

theorem mass_lo (w : ℤ → ℝ) (Z : Coeff E) (n : ℕ) :
    mass w (window n) (lo (Z n)) = A w Z n := by
  unfold A pOne mass
  rw [sum_filter]
  apply sum_congr rfl
  intro k _
  by_cases h : |k| = 1 <;> simp [lo, h]

theorem mass_hi (w : ℤ → ℝ) (Z : Coeff E) (n : ℕ) :
    mass w (window n) (hi (Z n)) = B w Z n := by
  unfold B pRest mass
  rw [sum_filter]
  apply sum_congr rfl
  intro k _
  by_cases h : |k| = 1 <;> simp [hi, h]

theorem A_le_X (hw : ∀ k, 0 ≤ w k) (Z : Coeff E) (n : ℕ) :
    A w Z n ≤ X w Z n :=
  (le_add_of_nonneg_right (mass_nonneg hw (pRest n) (Z n))).trans_eq
    (split_mass w Z n).symm

def two (u v : ℤ → E) (j : Fin 2) := if j = 0 then u else v

omit [NormedAddCommGroup E] in
@[simp] theorem two_zero (u v : ℤ → E) : two u v 0 = u := by simp [two]
omit [NormedAddCommGroup E] in
@[simp] theorem two_one (u v : ℤ → E) : two u v 1 = v := by simp [two]

/-- The two pure first harmonics cannot have first-harmonic output. -/
theorem no_self {D : Forms E} (hD : AddsModes D) (u v : ℤ → E) {k : ℤ} (hk : |k| = 1) :
    D 2 (two (lo u) (lo v)) k = 0 := by
  by_contra hne
  obtain ⟨t, ht, hg⟩ := hD 2 le_rfl _ k hne
  have h₀ : |t 0| = 1 := by
    by_contra he
    have hn := hg 0
    simp [lo,he] at hn
  have h₁ : |t 1| = 1 := by
    by_contra he
    have hn := hg 1
    simp [lo,he] at hn
  rw [Fin.sum_univ_two] at ht
  have hab (z : ℤ) (h : |z| = 1) : z = 1 ∨ z = -1 :=
    (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp h
  have h₀' := hab _ h₀
  have h₁' := hab _ h₁
  have hk' := hab _ hk
  omega

/-- Finite-input instance of the multilinear estimate in Lemma 3.8(a).
Each input window is allowed to have a different size. -/
structure Tame (w : ℤ → ℝ) (C : ℝ) (D : Forms E) : Prop where
  add_left : ∀ (u v z : ℤ → E), (Function.support u).Finite → (Function.support v).Finite →
    (Function.support z).Finite → D 2 (two (u+v) z) = D 2 (two u z) + D 2 (two v z)
  add_right : ∀ (u v z : ℤ → E), (Function.support u).Finite → (Function.support v).Finite →
    (Function.support z).Finite → D 2 (two u (v+z)) = D 2 (two u v) + D 2 (two u z)
  bound : ∀ i, 2 ≤ i → ∀ (f : Fin i → ℤ → E) (N : Fin i → ℕ),
    (∀ j, Function.support (f j) ⊆ ↑(window (N j))) →
    ∀ K, mass w K (D i f) ≤ C * ((i:ℝ)^2 * 8^i) * ∏ j, mass w (window (N j)) (f j)

variable {C : ℝ} {D : Forms E}

theorem mixed_mass (hD : AddsModes D) (hT : Tame w C D) (hC : 0 ≤ C)
    (hw : ∀ k, 0 ≤ w k) (hs : ∀ n, Function.support (Z n) ⊆ ↑(window n))
    (u v n : ℕ) :
    mass w (pOne n) (D 2 (two (Z u) (Z v))) ≤
      C * (2^2 * 8^2) * (X w Z u * B w Z v + B w Z u * X w Z v) := by
  have proj {m : ℕ} (f : ℤ → E) (hf : Function.support f ⊆ ↑(window m)) :
      Function.support (lo f) ⊆ ↑(window m) ∧ Function.support (hi f) ⊆ ↑(window m) := by
    constructor <;> intro k hk <;> apply hf <;> intro he <;> apply hk <;>
      simp [lo,hi,he]
  have two_est (f g : ℤ → E) (hf : Function.support f ⊆ ↑(window u))
      (hg : Function.support g ⊆ ↑(window v)) :
      mass w (pOne n) (D 2 (two f g)) ≤
        C * (2^2 * 8^2) * (mass w (window u) f * mass w (window v) g) := by
    have h := hT.bound 2 le_rfl (two f g) (fun j => if j = 0 then u else v)
      (by intro j; unfold two; split; exact hf; exact hg) (pOne n)
    simpa [Fin.prod_univ_two] using h
  have h₁ := two_est (lo (Z u)) (hi (Z v)) (proj _ (hs u)).1 (proj _ (hs v)).2
  have h₂ := two_est (hi (Z u)) (Z v) (proj _ (hs u)).2 (hs v)
  rw [mass_lo, mass_hi] at h₁
  rw [mass_hi] at h₂
  have ht := mul_nonneg hC (by norm_num : (0:ℝ) ≤ 2^2 * 8^2)
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (A_le_X hw Z u) (mass_nonneg hw (pRest v) (Z v))) ht)

  rw [mul_add]
  refine le_trans ?_ (add_le_add h₁' h₂)
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw k)
  have hlow (i : ℕ) : (Function.support (lo (Z i))).Finite := (window i).finite_toSet.subset (proj _ (hs i)).1
  have hhigh (i : ℕ) : (Function.support (hi (Z i))).Finite := (window i).finite_toSet.subset (proj _ (hs i)).2
  have hlu := hT.add_left _ _ _ (hlow u) (hhigh u) ((window v).finite_toSet.subset (hs v))
  have hlv := hT.add_right _ _ _ (hlow u) (hlow v) (hhigh v)
  have e : D 2 (two (Z u) (Z v)) k =
      D 2 (two (lo (Z u)) (hi (Z v))) k + D 2 (two (hi (Z u)) (Z v)) k := by
    calc
      _ = D 2 (two (lo (Z u) + hi (Z u)) (Z v)) k := by rw [split_input]
      _ = D 2 (two (lo (Z u)) (lo (Z v) + hi (Z v))) k +
          D 2 (two (hi (Z u)) (Z v)) k := by rw [hlu,Pi.add_apply,split_input]
      _ = _ := by rw [hlv, Pi.add_apply, no_self hD _ _ (mem_filter.mp hk).2, zero_add]
  rw [e]
  exact norm_add_le _ _

def orders (x : ℕ → ℝ) (d n : ℕ) :=
  ∑ i ∈ Icc d n, (i:ℝ)^2 * 8^i * ∑ ν ∈ parts n i, ∏ j, x (ν j).val

def mixed (x b : ℕ → ℝ) (n : ℕ) :=
  ∑ ν ∈ parts n 2, (x (ν 0).val * b (ν 1).val + b (ν 0).val * x (ν 1).val)

def allTerms (w : ℤ → ℝ) (D : Forms E) (Z : Coeff E) (K : Finset ℤ) (n i : ℕ) :=
  ∑ ν ∈ parts n i, mass w K (D i (fun j => Z (ν j).val))

theorem massQ (hw : ∀ k, 0 ≤ w k) (D : Forms E) (Z : Coeff E) (K : Finset ℤ) (n : ℕ) :
    mass w K (Q D Z n) ≤ ∑ i ∈ Icc 2 n, allTerms w D Z K n i := by
  refine (mass_sum (Icc 2 n) (fun i k =>
    ∑ ν ∈ parts n i, D i (fun j => Z (ν j).val) k) hw K).trans ?_
  exact sum_le_sum fun i _ => mass_sum (parts n i) (fun ν => D i (fun j => Z (ν j).val)) hw K

theorem all_bound (hw : ∀ k, 0 ≤ w k) (hT : Tame w C D) (hC : 0 ≤ C)
    (hs : ∀ n, Function.support (Z n) ⊆ ↑(window n)) (K : Finset ℤ)
    {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (∑ i ∈ Icc d n, allTerms w D Z K n i) ≤
      C * (2^2 * 8^2) * orders (X w Z) d n := by
  have hX : ∀ j, 0 ≤ X w Z j := fun j => mass_nonneg hw (window j) _
  unfold orders
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← mul_assoc (C * (2^2 * 8^2)), mul_sum]
  apply sum_le_sum
  intro ν _
  have hb := hT.bound i (hd.trans (mem_Icc.mp hi).1) (fun j => Z (ν j).val)
    (fun j => (ν j).val) (fun j => hs _) K
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun j _ => hX _))
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC (by norm_num)) (by positivity)

theorem first_bound (hD : AddsModes D) (hT : Tame w C D) (hC : 0 ≤ C)
    (hw : ∀ k, 0 ≤ w k) (hs : ∀ n, Function.support (Z n) ⊆ ↑(window n))
    {n : ℕ} (hn : 2 ≤ n) :
    mass w (pOne n) (Q D Z n) ≤
      C * (2^2 * 8^2) * (mixed (X w Z) (B w Z) n + orders (X w Z) 3 n) := by
  apply (massQ hw D Z (pOne n) n).trans
  have hdecomp : Icc 2 n = insert 2 (Icc 3 n) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [hdecomp, sum_insert (by simp),mul_add]
  refine add_le_add ?_ (all_bound hw hT hC hs (pOne n) (d := 3) (by norm_num) n)
  unfold mixed
  rw [mul_sum]
  apply sum_le_sum
  intro ν _
  have e : (fun j => Z (ν j).val) = two (Z (ν 0).val) (Z (ν 1).val) := by
    funext j
    by_cases hj : j = 0
    · rw [hj, two_zero]
    have : j = 1 := by omega
    rw [this, two_one]
  rw [e]
  exact mixed_mass hD hT hC hw hs _ _ _

variable [NormedSpace ℂ E] [NormedSpace ℝ E]
variable {freq μ R : ℝ} {S : Pencil E} {e ebar : E}

/-- Exact leading norm. Both modes are counted even if the two
vertical functions have equal norms by conjugation. -/
theorem Formal.first_norm (h : Formal freq S D (seed e ebar) Z) (w : ℤ → ℝ) :
    A w Z 1 = w 1 * ‖e‖ + w (-1) * ‖ebar‖ := by
  have hset : pOne 1 = {1, -1} := by
    ext k
    simp only [pOne, window, mem_filter, mem_Icc, mem_insert, mem_singleton,
      abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
    omega
  unfold A mass
  rw [hset, h.first, sum_insert (by simp), sum_singleton]
  simp [seed]

theorem Formal.first_range (h : Formal freq S D (seed e ebar) Z)
    {d : ℝ} (h₁ : 1 ≤ w 1) (h₂ : 0 ≤ w (-1)) (he : 1 ≤ ‖e‖)
    (hb : ‖e‖ ≤ d) (hc : ‖ebar‖ ≤ d) :
    A w Z 1 ∈ Set.Icc 1 ((w 1 + w (-1)) * d) := by
  rw [h.first_norm,add_mul]
  exact ⟨(one_le_mul_of_one_le_of_one_le h₁ he).trans
    (le_add_of_nonneg_right (mul_nonneg h₂ (norm_nonneg ebar))),
    add_le_add (mul_le_mul_of_nonneg_left hb (zero_le_one.trans h₁))
      (mul_le_mul_of_nonneg_left hc h₂)⟩

/-- Identify the finite sum used above with the entire nonnegative
Fourier sum, using the proven support rather than an extra cutoff. -/
theorem Formal.row_eq (h : Formal freq S D (seed e ebar) Z) (hi : InvertibleTail S)
    (hD : AddsModes D) (w : ℤ → ℝ) (n : ℕ) :
    (∑' k : ℤ, w k * ‖Z n k‖) = A w Z n + B w Z n := by
  rw [← split_mass, X, mass]
  apply tsum_eq_sum
  intro k hk
  have hz : Z n k = 0 := by
    by_contra hne
    exact hk (mem_Icc.mpr (abs_le.mp (h.frequency hi hD n k hne).2.1))
  rw [hz, norm_zero, mul_zero]

theorem Formal.bound_mass (h : Formal freq S D (seed e ebar) Z)
    (he : Estimate freq μ R S) (hR : 0 ≤ R)
    (hw : ∀ k, 0 ≤ w k) {n : ℕ} (hn : 2 ≤ n)
    {t : ℝ} (hK : ∀ k ∈ K, theta μ k = t) :
    mass w K (Z n) ≤ R * t * mass w K (Q D Z n) := by
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have hb := h.bound hR he hn k
  rw [hK k hk] at hb
  exact (mul_le_mul_of_nonneg_left hb (hw k)).trans_eq (mul_left_comm _ _ _)

/-- The finite-degree inputs of the bootstrap. Both estimates use one
constant R·C·256. The quadratic term in the resonant estimate always involves
a second or higher harmonic, preventing a spurious loss at degree two. -/
theorem Formal.projected (h : Formal freq S D (seed e ebar) Z) (hi : InvertibleTail S)
    (he : Estimate freq μ R S) (hD : AddsModes D) (hT : Tame w C D)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hw : ∀ k, 0 ≤ w k) :
    (∀ n, 0 ≤ A w Z n) ∧ (∀ n, 0 ≤ B w Z n) ∧ B w Z 1 = 0 ∧
    (∀ n, 2 ≤ n → B w Z n ≤ R * (C * (2^2 * 8^2)) * orders (A w Z + B w Z) 2 n) ∧
    (∀ n, 2 ≤ n → A w Z n ≤ R * (C * (2^2 * 8^2)) * (μ^2)⁻¹ *
      (mixed (A w Z + B w Z) (B w Z) n + orders (A w Z + B w Z) 3 n)) := by
  have hx : A w Z + B w Z = X w Z := funext fun n => (split_mass w Z n).symm
  have hs (n : ℕ) : Function.support (Z n) ⊆ ↑(window n) := by
    intro k hk
    exact mem_Icc.mpr (abs_le.mp (h.frequency hi hD n k hk).2.1)
  rw [hx]
  refine ⟨fun _ => mass_nonneg hw _ _, fun _ => mass_nonneg hw _ _, ?_, ?_, ?_⟩
  · unfold B mass
    apply sum_eq_zero
    intro k hk
    have hn : ¬ |k| = 1 := (mem_filter.mp hk).2
    have hp : k ≠ 1 := by intro hk'; subst k; simp at hn
    have hm : k ≠ -1 := by intro hk'; subst k; simp at hn
    simp [h.first, seed, hp, hm]
  · intro n hn
    have hb := h.bound_mass he hR hw hn (K := pRest n) (t := 1)
      (fun k hk => ite_eq_right (mem_filter.mp hk).2)
    rw [mul_one] at hb
    rw [mul_assoc R]
    exact hb.trans (mul_le_mul_of_nonneg_left
      ((massQ hw D Z (pRest n) n).trans (all_bound hw hT hC hs _ le_rfl n)) hR)
  · intro n hn
    have ha := h.bound_mass he hR hw hn (K := pOne n) (t := (μ^2)⁻¹)
      (fun k hk => ite_eq_left (mem_filter.mp hk).2)
    refine (ha.trans (mul_le_mul_of_nonneg_left (first_bound hD hT hC hw hs hn)
      (by positivity))).trans_eq ?_
    ring

end Projected

section Naturality

variable [NormedSpace ℂ E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
variable {freq : ℝ} {D : Forms E} {T : Forms F} {S : Pencil E} {S' : Pencil F}
variable {Z : Coeff E} {a : ℤ → E} {b : ℤ → F}

/-- For conjugation or central reflection use τ k = −k. For lowering
vertical jets use τ k = k. Keeping the factor inside L ensures the
correct sign for conjugate-linear L. -/
theorem Formal.map (h : Formal freq S D a Z)
    (hf : ∀ n, (Function.support (Z n)).Finite)
    (L : E →ₗ[ℝ] F) (τ : ℤ → ℤ) (h₀ : τ 0 = 0) (hnz : ∀ k, k ≠ 0 → τ k ≠ 0)
    (ha : ∀ k, L (a (τ k)) = b k)
    (hS : ∀ n, 1 ≤ n → ∀ k, k ≠ 0 → ∀ u, L (S n (τ k) u) = S' n k (L u))
    (hD : ∀ i, 2 ≤ i → ∀ (g : Fin i → ℤ → E) k, k ≠ 0 →
      (∀ j, (Function.support (g j)).Finite) →
      L (factor freq (τ k) • D i g (τ k)) =
        factor freq k • T i (fun j t => L (g j (τ t))) k) :
    Formal freq S' T b (fun n k => L (Z n (τ k))) where
  start := by funext k; simp [h.start]
  first := by funext k; simp [h.first, ha]
  mean := by intro n; simp [h₀,h.mean]
  equation := by
    intro n hn k hk
    rw [← hS n hn k hk, h.equation n hn _ (hnz k hk), Q_eq, Q_eq]
    simp only [Finset.smul_sum, map_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro ν _
    exact hD i (mem_Icc.mp hi).1 (fun j => Z (ν j).val) k hk (fun j => hf _)

end Naturality

section Atoms

/-- Passage from the multilinear estimate on one tuple of integer
frequencies to the finite row bound. The input supports are explicit.
Thus the formal recursion never evaluates a divergent Fourier product. -/
theorem mass_of_atoms {w : ℤ → ℝ} (hw : ∀ k, 0 ≤ w k)
    {i : ℕ} (f : Fin i → ℤ → E) (N : Fin i → ℕ)
    (hf : ∀ j, Function.support (f j) ⊆ ↑(window (N j)))
    (M : (Fin i → ℤ) → (Fin i → E) → E)
    (hz : ∀ (t : Fin i → ℤ) (a : Fin i → E), (∃ j, a j = 0) → M t a = 0)
    {C : ℝ}
    (hb : ∀ (t : Fin i → ℤ) (a : Fin i → E), w (∑ j, t j) * ‖M t a‖ ≤ C * ∏ j, (w (t j) * ‖a j‖))
    (u : ℤ → E)
    (hu : ∀ k, u k = ∑' t : Fin i → ℤ,
      if ∑ j, t j = k then M t (fun j => f j (t j)) else 0)
    (K : Finset ℤ) : mass w K u ≤ C * ∏ j, mass w (window (N j)) (f j) := by
  let P := Fintype.piFinset (fun j => window (N j))
  let v (t : Fin i → ℤ) (k : ℤ) := if ∑ j, t j = k then M t (fun j => f j (t j)) else 0
  have e : u = fun k => ∑ t ∈ P, v t k := by
    funext k
    rw [hu]
    apply tsum_eq_sum
    intro t ht
    have hzero : ∃ j, f j (t j) = 0 := by
      by_contra! h
      exact ht (Fintype.mem_piFinset.mpr fun j => hf j (h j))
    simp [hz t (fun j => f j (t j)) hzero]
  have one (t : Fin i → ℤ) : mass w K (v t) ≤
      w (∑ j, t j) * ‖M t (fun j => f j (t j))‖ := by
    unfold mass
    by_cases h : (∑ j, t j) ∈ K
    · rw [sum_eq_single_of_mem _ h]
      · simp [v]
      · intro k _ hk
        simp [v, Ne.symm hk]
    · rw [sum_eq_zero (by
        intro k hk
        have hn : (∑ j, t j) ≠ k := by intro hek; apply h; rwa [hek]
        simp [v, hn])]
      exact mul_nonneg (hw _) (norm_nonneg _)
  rw [e]
  apply (mass_sum P v hw K).trans
  conv_rhs =>
    unfold mass
    rw [prod_univ_sum,mul_sum]
  apply sum_le_sum
  intro t _
  exact (one t).trans (hb t (fun j => f j (t j)))

/-- Modal kernels of the terms D_i. Here the frequency array is the
integer lattice of the exact wave. -/
abbrev Atoms (E : Type*) := (i : ℕ) → (Fin i → ℤ) → (Fin i → E) → E

def atomic (M : Atoms E) : Forms E := fun i f k =>
  ∑' t : Fin i → ℤ, if ∑ j, t j = k then M i t (fun j => f j (t j)) else 0

def slots (u v : E) (j : Fin 2) := if j = 0 then u else v

def bilinearAtom (M : Atoms E) (u v : ℤ → E) (k : ℤ) (t : Fin 2 → ℤ) :=
  if ∑ j, t j = k then M 2 t (slots (u (t 0)) (v (t 1))) else 0

theorem atomic_two (M : Atoms E) (u v : ℤ → E) (k : ℤ) :
    atomic M 2 (two u v) k = ∑' t, bilinearAtom M u v k t := by
  unfold atomic
  apply tsum_congr
  intro t
  have h : (fun j => two u v j (t j)) = slots (u (t 0)) (v (t 1)) := by
    funext j
    by_cases h : j = 0
    · simp [h, slots]
    · have h1 : j = 1 := by omega
      simp [h1,slots]
  simp only [bilinearAtom,h]

structure AtomBound (w : ℤ → ℝ) (C : ℝ) (M : Atoms E) : Prop where
  zero : ∀ i, 2 ≤ i → ∀ (t : Fin i → ℤ) (a : Fin i → E),
    (∃ j, a j = 0) → M i t a = 0
  left : ∀ t (u v z : E), M 2 t (slots (u+v) z) = M 2 t (slots u z) + M 2 t (slots v z)
  right : ∀ t (u v z : E), M 2 t (slots u (v+z)) = M 2 t (slots u v) + M 2 t (slots u z)
  estimate : ∀ i, 2 ≤ i → ∀ (t : Fin i → ℤ) (a : Fin i → E),
    w (∑ j, t j) * ‖M i t a‖ ≤ C * ((i:ℝ)^2 * 8^i) * ∏ j, (w (t j) * ‖a j‖)

variable {w : ℤ → ℝ} {C : ℝ} {M : Atoms E}

/-- The quadratic mode sums on finite inputs have finite support. This
justifies distributing the sums in the subtraction of D₂(A,A). -/
theorem AtomBound.summable (h : AtomBound w C M) (u v : ℤ → E)
    (hu : (Function.support u).Finite) (hv : (Function.support v).Finite) (k : ℤ) :
    Summable (bilinearAtom M u v k) := by
  apply summable_of_ne_finset_zero (s := Fintype.piFinset
    (fun j : Fin 2 => if j = 0 then hu.toFinset else hv.toFinset))
  intro t ht
  have hzero : ∃ j, slots (u (t 0)) (v (t 1)) j = 0 := by
    by_contra! hz
    apply ht
    apply Fintype.mem_piFinset.mpr
    intro j
    by_cases hj : j = 0
    · have he : t 0 ∈ Function.support u := by simpa [slots] using hz 0
      simpa [hj] using he
    · have hj' : j = 1 := by omega
      have he : t 1 ∈ Function.support v := by simpa [slots] using hz 1
      simpa [hj'] using he
  simp [bilinearAtom, h.zero 2 le_rfl t (slots (u (t 0)) (v (t 1))) hzero]

theorem AtomBound.adds (h : AtomBound w C M) : AddsModes (atomic M) :=
  addsModes_of_sum M h.zero _ (fun _ _ _ _ => rfl)

theorem AtomBound.tame (h : AtomBound w C M) (hw : ∀ k, 0 ≤ w k) :
    Tame w C (atomic M) where
  add_left := by
    intro u v z hu hv hz
    funext k
    rw [Pi.add_apply, atomic_two, atomic_two, atomic_two,
      ← (h.summable u z hu hz k).tsum_add (h.summable v z hv hz k)]
    apply tsum_congr
    intro t
    unfold bilinearAtom
    split <;> simp [h.left]
  add_right := by
    intro u v z hu hv hz
    funext k
    rw [Pi.add_apply, atomic_two, atomic_two, atomic_two,
      ← (h.summable u v hu hv k).tsum_add (h.summable u z hu hz k)]
    apply tsum_congr
    intro t
    unfold bilinearAtom
    split <;> simp [h.right]
  bound := by
    intro i hi f N hf K
    exact mass_of_atoms hw f N hf (M i) (h.zero i hi) (h.estimate i hi) _
      (fun _ => rfl) K

end Atoms

end Gsqg.WaveCoefficients
