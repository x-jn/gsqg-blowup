module

public import Gsqg.Plane.Statement
public import Gsqg.MixedDeriv

/-!
# Coordinates and closed-slab estimates for the planar local theory
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Module
open scoped ContDiff

namespace Gsqg.Plane.Local

abbrev Z := ℝ × Point
abbrev Word := List (Fin 2)
abbrev Slab (S : ℝ) : Set Z := Icc 0 S ×ˢ univ

@[simp] theorem L_zero (x : Point) : L x 0 = x.1 := rfl
@[simp] theorem L_one (x : Point) : L x 1 = x.2 := rfl

def Q (x : Point) : ℝ := 1 + x.1^2 + x.2^2
def W (k : ℕ) (x : Point) : ℝ := Q x ^ k

theorem one_le_Q (x : Point) : 1 ≤ Q x := by
  unfold Q
  nlinarith [sq_nonneg x.1, sq_nonneg x.2]

theorem Q_pos (x : Point) : 0 < Q x := zero_lt_one.trans_le (one_le_Q x)
theorem continuous_Q : Continuous Q := by unfold Q; fun_prop
theorem continuous_W (k : ℕ) : Continuous (W k) := continuous_Q.pow k
theorem one_le_W (k : ℕ) (x : Point) : 1 ≤ W k x := one_le_pow₀ (one_le_Q x)
theorem W_pos (k : ℕ) (x : Point) : 0 < W k x := zero_lt_one.trans_le (one_le_W k x)
theorem W_nonneg (k : ℕ) (x : Point) : 0 ≤ W k x := (W_pos k x).le
theorem W_mono {k l : ℕ} (h : k ≤ l) (x : Point) : W k x ≤ W l x :=
  pow_le_pow_right₀ (one_le_Q x) h

@[simp] theorem W_zero (x : Point) : W 0 x = 1 := pow_zero _
theorem W_succ (k : ℕ) (x : Point) : W (k+1) x = W k x * Q x := pow_succ _ _

def AtMost (k m : ℕ) (a : Field) (A : ℝ) : Prop :=
  ∀ p : Word, p.length ≤ m → ∀ x, W k x * |MixedDeriv.jet p a x| ≤ A

abbrev J {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : Word) (a : ℝ → Point → F) (t : ℝ) := MixedDeriv.jet p (a t)

def pull (f : Data) (x : Point) : ℝ := f (L x)

def K (α : ℝ) (a : Field) (x : Point) : Point :=
  L.symm (∫ z : E, a (x - L.symm z) • kernel α z)

def KV (α : ℝ) (a : Z → ℝ) (p : Z) : Point :=
  K α (fun x => a (p.1,x)) p.2

def low (f : Data) : ℝ :=
  SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 4 0 f +
  SchwartzMap.seminorm ℝ 0 1 f + SchwartzMap.seminorm ℝ 4 1 f

section Regularity
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def assemble (b c d : F) : Z →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ ℝ Point).smulRight b +
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Point)).smulRight c +
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Point)).smulRight d

@[simp] theorem assemble_apply (b c d : F) (p : Z) :
    assemble b c d p = p.1 • b + p.2.1 • c + p.2.2 • d := rfl

def R0 (S : ℝ) (rapid : Bool) (g : Z → F) : Prop :=
  ContinuousOn g (Slab S) ∧ ∀ k : ℕ, (rapid = true ∨ k = 0) →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Slab S, W k p.2 * ‖g p‖ ≤ M

def Reg (S : ℝ) (rapid : Bool) : ℕ → (Z → F) → Prop
  | 0, g => R0 S rapid g
  | n+1, g => R0 S rapid g ∧ ∃ b c d : Z → F,
    Reg S rapid n b ∧ Reg S rapid n c ∧ Reg S rapid n d ∧
    ∀ p ∈ Slab S, HasFDerivWithinAt g (assemble (b p) (c p) (d p)) (Slab S) p

end Regularity

structure Passive (S : ℝ) (f : Field) (b : Path) (v : Velocity) : Prop where
  positive : 0 < S
  initial : b 0 = f
  smooth : ContDiffOn ℝ ∞ b.uncurry (Slab S)
  velocitySmooth : ContDiffOn ℝ ∞ v.uncurry (Slab S)
  transport : ∀ t ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun r => b r x)
    (-(fderiv ℝ (b t) x (v t x))) (Icc 0 S) t

structure Step (C S : ℝ) (f : Field) (a b : Path) (v : Velocity) : Prop
    extends Passive S f b v where
  velocityBound : ∀ t ∈ Icc 0 S, ∀ p : Word, ∀ A : ℝ, 0 ≤ A →
    (∀ y, W 2 y * |J p a t y| ≤ A) → ∀ x, ‖MixedDeriv.jet p (v t) x‖ ≤ C * A
  bounded : ∃ M : ℝ, ∀ t ∈ Icc 0 S, ∀ x, ‖v t x‖ ≤ M ∧ ‖fderiv ℝ (v t) x‖ ≤ M

end Gsqg.Plane.Local
