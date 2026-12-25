module

public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The coefficient recursion for the nonlinear wave

Proposition 3.18(a), the formal part of (nl:rec), and the per-mode
estimates used in (nl:N6b). The index n is the actual degree. The zero
row enforces the absence of a constant term. No shifted inverse is used
at degree one. The vertical space E can in particular be a space of
jets at a fixed regularity.
-/

noncomputable section
namespace Gsqg.WaveCoefficients

open Finset

variable {E : Type*} [NormedAddCommGroup E]

abbrev Coeff (E : Type*) := ℕ → ℤ → E
abbrev Forms (E : Type*) := (i : ℕ) → (Fin i → ℤ → E) → ℤ → E

/-- Ordered positive compositions. If there are at least two summands,
all entries are strictly smaller than n, by positivity of the others. -/
def parts (n i : ℕ) : Finset (Fin i → Fin n) :=
  univ.filter fun ν => (∀ j, 0 < (ν j).val) ∧ ∑ j, (ν j).val = n

/-- The unprojected source. In particular its output at k = 0 may be
nonzero, even though the corresponding solution coefficient vanishes. -/
def source (D : Forms E) (n : ℕ) (past : (m : ℕ) → m < n → ℤ → E) (k : ℤ) : E :=
  ∑ i ∈ Icc 2 n, ∑ ν ∈ parts n i, D i (fun j => past (ν j).val (ν j).isLt) k

def Q (D : Forms E) (Z : Coeff E) (n : ℕ) : ℤ → E :=
  source D n (fun m _ => Z m)

theorem Q_eq (D : Forms E) (Z : Coeff E) (n : ℕ) (k : ℤ) :
    Q D Z n k = ∑ i ∈ Icc 2 n, ∑ ν ∈ parts n i, D i (fun j => Z (ν j).val) k := rfl

theorem Q_congr {Z V : Coeff E} {n : ℕ} (D : Forms E)
    (h : ∀ m < n, Z m = V m) : Q D Z n = Q D V n :=
  congrArg (source D n) (funext fun m => funext fun hm => h m hm)

@[simp] theorem Q_one (D : Forms E) (Z : Coeff E) : Q D Z 1 = 0 := by
  funext k
  simp [Q_eq]

/-- Finite frequency addition, separated from all resolvent estimates. -/
def AddsModes (D : Forms E) : Prop :=
  ∀ i, 2 ≤ i → ∀ (a : Fin i → ℤ → E) k, D i a k ≠ 0 →
    ∃ t : Fin i → ℤ, ∑ j, t j = k ∧ ∀ j, a j (t j) ≠ 0

/-- A sufficient criterion for the support property on actual multimode
sums. The proof uses only zero in an input slot and frequency addition.
Absolute convergence is automatic for the finite frequency rows below. -/
theorem addsModes_of_sum
    (M : (i : ℕ) → (Fin i → ℤ) → (Fin i → E) → E)
    (hM : ∀ i, 2 ≤ i → ∀ t a, (∃ j, a j = 0) → M i t a = 0)
    (D : Forms E)
    (hD : ∀ i, 2 ≤ i → ∀ (a : Fin i → ℤ → E) k,
      D i a k = ∑' t : Fin i → ℤ, if ∑ j, t j = k then M i t (fun j => a j (t j)) else 0) :
    AddsModes D := by
  intro i hi a k hk
  by_contra! h
  apply hk
  rw [hD i hi]
  have ht (t : Fin i → ℤ) :
      (if ∑ j, t j = k then M i t (fun j => a j (t j)) else 0) = 0 := by
    split
    · rename_i he
      exact hM i hi t _ (h t he)
    · rfl
  simp only [ht, tsum_zero]

/-- The degree bound and the congruence k ≡ n (mod 2). -/
def Band (n : ℕ) (k : ℤ) : Prop := |k| ≤ (n : ℤ) ∧ ∃ p : ℤ, k = (n : ℤ) + 2*p

theorem Band.add {n i : ℕ} {ν : Fin i → Fin n} {t : Fin i → ℤ}
    (hν : ν ∈ parts n i) (ht : ∀ j, Band (ν j).val (t j)) : Band n (∑ j, t j) := by
  have he : ∑ j, ((ν j).val : ℤ) = (n : ℤ) := by
    exact_mod_cast (mem_filter.mp hν).2.2
  constructor
  · exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => (ht j).1).trans_eq he)
  · choose p hp using fun j => (ht j).2
    refine ⟨∑ j, p j, ?_⟩
    simp_rw [hp, sum_add_distrib, he, ← mul_sum]

theorem Q_band {D : Forms E} (hD : AddsModes D) (Z : Coeff E) (n : ℕ)
    (h : ∀ m < n, ∀ k, Z m k ≠ 0 → Band m k) (k : ℤ)
    (hk : Q D Z n k ≠ 0) : Band n k := by
  by_contra hbad
  apply hk
  rw [Q_eq]
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro ν hν
  by_contra hne
  obtain ⟨t,ht,ha⟩ := hD i (mem_Icc.mp hi).1 _ _ hne
  apply hbad
  rw [← ht]
  exact Band.add hν fun j => h _ (ν j).isLt _ (ha j)

section Recursion

variable [NormedSpace ℂ E] [NormedSpace ℝ E]

/-- The n-th shifted operator at signed frequency k. -/
abbrev Pencil (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℕ → ℤ → E →L[ℝ] E

def factor (freq : ℝ) (k : ℤ) : ℂ := Complex.I * ((freq * k : ℝ) : ℂ)

def InvertibleTail (S : Pencil E) : Prop :=
  ∀ n, 2 ≤ n → ∀ k, k ≠ 0 → Function.Bijective (S n k)

/-- The prescribed leading term includes the two signs in (nl:Se). -/
def seed (e ebar : E) (k : ℤ) : E :=
  if k = 1 then -e else if k = -1 then -ebar else 0

omit [NormedSpace ℂ E] [NormedSpace ℝ E] in
@[simp] theorem seed_zero (e ebar : E) : seed e ebar 0 = 0 := by simp [seed]

omit [NormedSpace ℂ E] [NormedSpace ℝ E] in
theorem seed_band (e ebar : E) (k : ℤ) (hk : seed e ebar k ≠ 0) : Band 1 k := by
  by_cases hp : k = 1
  · subst k; exact ⟨by norm_num, 0, by norm_num⟩
  by_cases hm : k = -1
  · subst k; exact ⟨by norm_num, -1, by norm_num⟩
  simp [seed, hp, hm] at hk

omit [NormedSpace ℂ E] in
theorem seed_kernel {S : Pencil E} {e ebar : E}
    (hp : S 1 1 e = 0) (hm : S 1 (-1) ebar = 0) (k : ℤ) :
    S 1 k (seed e ebar k) = 0 := by
  by_cases hk : k = 1
  · simp [seed, hk, hp]
  by_cases hl : k = -1
  · simp [seed, hl, hm]
  simp [seed, hk, hl]

structure Formal (freq : ℝ) (S : Pencil E) (D : Forms E) (a : ℤ → E)
    (Z : Coeff E) : Prop where
  start : Z 0 = 0
  first : Z 1 = a
  mean : ∀ n, Z n 0 = 0
  equation : ∀ n, 1 ≤ n → ∀ k, k ≠ 0 → S n k (Z n k) = factor freq k • Q D Z n k

variable {freq : ℝ} {S : Pencil E} {D : Forms E} {a : ℤ → E} {Z V : Coeff E}

public def step (freq : ℝ) (S : Pencil E) (D : Forms E) (a : ℤ → E)
    (n : ℕ) (past : (m : ℕ) → m < n → ℤ → E) (k : ℤ) : E :=
  if n = 0 then 0 else if n = 1 then a k else if k = 0 then 0 else
    Function.invFun (S n k) (factor freq k • source D n past k)

/-- Strong recursion on positive degree, using only lower orders. -/
def coeff (freq : ℝ) (S : Pencil E) (D : Forms E) (a : ℤ → E) : Coeff E :=
  fun n => Nat.strongRecOn n (step freq S D a)

theorem coeff_eq (freq : ℝ) (S : Pencil E) (D : Forms E) (a : ℤ → E)
    (n : ℕ) (k : ℤ) :
    coeff freq S D a n k =
      if n = 0 then 0 else if n = 1 then a k else if k = 0 then 0 else
        Function.invFun (S n k) (factor freq k • Q D (coeff freq S D a) n k) :=
  congrFun (Nat.strongRecOn_eq (step freq S D a) n) k

theorem coeff_formal (freq : ℝ) (D : Forms E) (hS : InvertibleTail S)
    (ha : a 0 = 0) (he : ∀ k, S 1 k (a k) = 0) :
    Formal freq S D a (coeff freq S D a) where
  start := by funext k; rw [coeff_eq]; simp
  first := by funext k; rw [coeff_eq]; simp
  mean := by intro n; rw [coeff_eq]; simp [ha]
  equation := by
    intro n hn k hk
    rw [coeff_eq]
    by_cases h1 : n = 1
    · subst n; simp [he]
    have h2 : 2 ≤ n := by omega
    simp only [ite_eq_right (by omega : n ≠ 0), ite_eq_right h1, ite_eq_right hk]
    exact Function.rightInverse_invFun (hS n h2 k hk).2 _

theorem Formal.unique (h : Formal freq S D a Z) (g : Formal freq S D a V)
    (hS : InvertibleTail S) : Z = V := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst n; rw [h.start,g.start]
    by_cases h1 : n = 1
    · subst n; rw [h.first,g.first]
    have hn : 2 ≤ n := by omega
    funext k
    by_cases hk : k = 0
    · subst k; rw [h.mean,g.mean]
    apply (hS n hn k hk).1
    rw [h.equation n (by omega) k hk, g.equation n (by omega) k hk, Q_congr D ih]

theorem existsUnique (freq : ℝ) (D : Forms E) (hS : InvertibleTail S)
    {e ebar : E} (hp : S 1 1 e = 0) (hm : S 1 (-1) ebar = 0) :
    ∃! Z, Formal freq S D (seed e ebar) Z := by
  have h := coeff_formal freq D hS (seed_zero e ebar) (seed_kernel hp hm)
  exact ⟨_, h, fun _ g => g.unique h hS⟩

theorem Formal.band (h : Formal freq S D a Z) (hS : InvertibleTail S)
    (hD : AddsModes D) (ha : ∀ k, a k ≠ 0 → Band 1 k) (n : ℕ) :
    ∀ k, Z n k ≠ 0 → Band n k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hk
    by_cases h0 : n = 0
    · subst n; simp [h.start] at hk
    by_cases h1 : n = 1
    · subst n; rw [h.first] at hk; exact ha k hk
    have hn : 2 ≤ n := by omega
    have hne : k ≠ 0 := by intro e; rw [e] at hk; exact hk (h.mean _)
    apply Q_band hD Z n ih k
    intro e
    apply hk
    apply (hS n hn k hne).1
    rw [h.equation n (by omega) k hne, e, smul_zero,map_zero]

theorem Formal.frequency {e ebar : E} (h : Formal freq S D (seed e ebar) Z)
    (hS : InvertibleTail S) (hD : AddsModes D) (n : ℕ) (k : ℤ) (hk : Z n k ≠ 0) :
    1 ≤ |k| ∧ |k| ≤ (n : ℤ) ∧ k % 2 = (n : ℤ) % 2 := by
  obtain ⟨hbound,p,hp⟩ := h.band hS hD (seed_band _ _) n k hk
  have hn : k ≠ 0 := by intro e; rw [e] at hk; exact hk (h.mean _)
  exact ⟨by have := abs_pos.mpr hn; omega, hbound, by omega⟩

theorem Formal.support {e ebar : E} (h : Formal freq S D (seed e ebar) Z)
    (hS : InvertibleTail S) (hD : AddsModes D) (n : ℕ) :
    (Function.support (Z n)).Finite := by
  apply (Set.finite_Icc (-(n : ℤ)) (n : ℤ)).subset
  intro k hk
  exact abs_le.mp (h.frequency hS hD n k hk).2.1

theorem Formal.no_quadratic_fundamental {e ebar : E} (h : Formal freq S D (seed e ebar) Z)
    (hS : InvertibleTail S) (hD : AddsModes D) {k : ℤ} (hk : |k| = 1) : Z 2 k = 0 := by
  by_contra hne
  have hm := (h.frequency hS hD 2 k hne).2.2
  rcases abs_eq (by decide : (0 : ℤ) ≤ 1) |>.mp hk with h|h <;> omega

/-- The two costs of Lemma 3.17, indexed by the *output* mode. -/
def theta (μ : ℝ) (k : ℤ) : ℝ := if |k| = 1 then (μ^2)⁻¹ else 1

def Estimate (freq μ C : ℝ) (S : Pencil E) : Prop :=
  ∀ n, 2 ≤ n → ∀ k, k ≠ 0 → ∀ u f, S n k u = factor freq k • f →
    ‖u‖ ≤ C * theta μ k * ‖f‖

theorem Formal.bound (h : Formal freq S D a Z) {C μ : ℝ} (hC : 0 ≤ C)
    (hS : Estimate freq μ C S) {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    ‖Z n k‖ ≤ C * theta μ k * ‖Q D Z n k‖ := by
  by_cases hk : k = 0
  · subst k
    simp only [h.mean, norm_zero]
    have hθ : 0 ≤ theta μ 0 := by simp [theta]
    positivity
  exact hS n hn k hk _ _ (h.equation n (by omega) k hk)

theorem Formal.sum_bound (h : Formal freq S D a Z) {C μ : ℝ} (hC : 0 ≤ C)
    (hS : Estimate freq μ C S) {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    ‖Z n k‖ ≤ C * theta μ k * ∑ i ∈ Icc 2 n, ∑ ν ∈ parts n i,
      ‖D i (fun j => Z (ν j).val) k‖ := by
  have hθ : 0 ≤ theta μ k := by unfold theta; split <;> positivity
  refine (h.bound hC hS hn k).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC hθ))
  rw [Q_eq]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)

end Recursion

end Gsqg.WaveCoefficients
