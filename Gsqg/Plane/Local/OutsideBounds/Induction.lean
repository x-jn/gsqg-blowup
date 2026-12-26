module

public import Gsqg.Plane.Local.OutsideBounds.Barrier

/-!
# Order induction under a local bound on the velocity jets

Velocity derivatives are allowed to be large wherever the transported
field is flat. Those terms have a zero scalar factor in the differentiated
transport equation. The bound on the speed still holds on the whole plane.
-/

@[expose] public section
noncomputable section

open Set Gsqg.MixedDeriv
open scoped ContDiff

namespace Gsqg.Plane.Local.Outside

variable {S C T U B A L : ℝ} {k m : ℕ} {a b : Path} {v : Velocity} {f : Field}
  {H : ℕ → ℝ}

/-- The exceptional set can depend on the time and the derivative order. -/
def Test (m : ℕ) (L : ℝ) (f : Field) (z : Point → Point) : Prop :=
  ∀ x, (∀ p : Word, 0 < p.length → jet p f x = 0) ∨
    (∀ p : Word, p.length ≤ m → ‖jet p z x‖ ≤ L)

/-- `finite` is only a bound on an individual solution. All constants in
the conclusions are independent of the witnesses in this field. -/
structure Localization (S U B : ℝ) (H : ℕ → ℝ) (b : Path) (v : Velocity) : Prop where
  speed : ∀ t ∈ Icc 0 S, ∀ x, ‖v t x‖ ≤ U
  first : ∀ t ∈ Icc 0 S, AtMost 0 1 (b t) B
  finite : ∀ k m : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 S, AtMost k m (b t) M
  test : ∀ m : ℕ, ∀ t ∈ Icc 0 S, ∀ A : ℝ, 0 ≤ A → AtMost 0 m (b t) A →
    Test m (H m * (1 + A)) (b t) (v t)

private theorem lower_bound (ha : AtMost k m f A) (hb : AtMost 0 1 f B) :
    AtMost 0 (max m 1) f (max A B) := by
  intro p hp x
  rcases le_max_iff.mp hp with h | h
  · exact (mul_le_mul_of_nonneg_right (W_mono (Nat.zero_le k) x) (abs_nonneg _)).trans
      ((ha p h x).trans (le_max_left _ _))
  · exact (hb p h x).trans (le_max_right _ _)

private theorem product (hv : Localization S U B H b v) (hH : ∀ n, 0 ≤ H n)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hlo : H (max m 1) * (1 + max A B) ≤ L)
    (hhi : 3 * A * H (m+1) ≤ L)
    (t : ℝ) (ht : t ∈ Icc 0 S) (ha : AtMost k m (b t) A)
    (x : Point) (R : ℝ) (hR : 1 ≤ R) (hglob : AtMost 0 (m+1) (b t) (2 * R))
    (hnow : ∀ q : Word, q.length ≤ m+1 → W k x * |J q b t x| ≤ R)
    (i j : Word) (hij : i.length + j.length ≤ m+1+1) (hi : 0 < i.length)
    (hj : 0 < j.length) :
    W k x * |J i b t x| * ‖jet j (v t) x‖ ≤ L * R := by
  have hR₀ := zero_le_one.trans hR
  have flat (h : ∀ p : Word, 0 < p.length → jet p (b t) x = 0) :
      W k x * |J i b t x| * ‖jet j (v t) x‖ ≤ L * R := by
    rw [J, h i hi, abs_zero, mul_zero, zero_mul]
    exact mul_nonneg hL hR₀
  by_cases hlow : j.length ≤ max m 1
  · rcases hv.test (max m 1) t ht (max A B) (le_max_of_le_left hA)
      (lower_bound ha (hv.first t ht)) x with hz | hz
    · exact flat hz
    rw [mul_comm L]
    exact mul_le_mul (hnow i (by omega)) ((hz j hlow).trans hlo) (norm_nonneg _) hR₀
  rcases hv.test (m+1) t ht (2*R) (by positivity) hglob x with hz | hz
  · exact flat hz
  have hh : ‖jet j (v t) x‖ ≤ H (m+1) * (3*R) :=
    (hz j (by omega)).trans (mul_le_mul_of_nonneg_left (by linarith only [hR]) (hH _))
  exact (mul_le_mul (ha i (by omega) x) hh (norm_nonneg _) hA).trans
    ((show A * (H (m+1) * (3*R)) = 3 * A * H (m+1) * R by ring).le.trans
      (mul_le_mul_of_nonneg_right hhi hR₀))

/-- Uniform estimates for arbitrarily many derivative orders. A global
bound on first derivatives of the scalar supplies the first step. -/
theorem all_jets (T : ℝ) (hU : 0 ≤ U) (hH : ∀ n, 0 ≤ H n)
    (hf : ∀ k m, ∃ D : ℝ, 0 ≤ D ∧ AtMost k m f D) (B : ℝ) (k m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {C S : ℝ} {a b : Path} {v : Velocity},
      Step C S f a b v → S ≤ T → Localization S U B H b v →
      ∀ t ∈ Icc 0 S, AtMost k m (b t) A := by
  induction m with
  | zero =>
    obtain ⟨D,hD,hd⟩ := hf k 0
    refine ⟨max 1 D * Real.exp (growth k 0 U * T), by positivity, ?_⟩
    intro C S a b v h hS hv
    refine absorb h hS hU hv.speed (le_max_left 1 D)
      (fun p hp x => (hd p hp x).trans (le_max_right _ _)) (hv.finite k 0) ?_
    intro t ht x R hR hglob hnow i j hij hi hj
    omega
  | succ m ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨D,hD,hd⟩ := hf k (m+1)
    let L := max U (max (H (max m 1) * (1 + max A B)) (3 * A * H (m+1)))
    have hUL : U ≤ L := le_max_left _ _
    have hL := hU.trans hUL
    have hlo : H (max m 1) * (1 + max A B) ≤ L :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hhi : 3 * A * H (m+1) ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨max 1 D * Real.exp (growth k (m+1) L * T), by positivity, ?_⟩
    intro C S a b v h hS hv
    exact absorb h hS hL (fun t ht x => (hv.speed t ht x).trans hUL) (le_max_left 1 D)
      (fun p hp x => (hd p hp x).trans (le_max_right _ _)) (hv.finite k (m+1))
      (fun t ht => product hv hH hA hL hlo hhi t ht (ha h hS hv t ht))

end Gsqg.Plane.Local.Outside
