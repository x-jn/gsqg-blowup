module

public import Gsqg.Plane.Statement
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A basis adapted to the Taylor filtration

Work with the finite-dimensional space of coefficients of the original
list. At order n take a basis of the image of the preceding kernel under
the degree-n term. Lifting this basis picks combinations of tests. The
final kernel is retained until analyticity identifies it with the relations
between the germs.
-/

@[expose] public section
noncomputable section

open Set Module
open scoped Polynomial

namespace Gsqg.Plane.Tests

open Polynomial in
private theorem ray_zero {N : ℕ} (p : Fin N → E → ℝ)
    (hh : ∀ n (r : ℝ) x, p n (r • x) = r ^ n.val * p n x)
    (hz : ∀ x : E, 7 < ‖x‖ → ‖x‖ < 8 → ∑ n, p n x = 0)
    (x : E) (hx : x ≠ 0) (k : Fin N) : p k x = 0 := by
  let f : ℝ[X] := ∑ n, C (p n x) * X ^ n.val
  have hp := norm_pos_iff.mpr hx
  have hzero : f = 0 := by
    refine f.eq_zero_of_infinite_isRoot ((Ioo_infinite
      (div_lt_div_of_pos_right (by norm_num : (7 : ℝ) < 8) hp)).mono ?_)
    intro r hr
    have hr' : 0 < r := lt_trans (by positivity) hr.1
    have hl : 7 < ‖r • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr'.le]
      exact (div_lt_iff₀ hp).mp hr.1
    have hu : ‖r • x‖ < 8 := by
      rw [norm_smul, Real.norm_of_nonneg hr'.le]
      exact (lt_div_iff₀ hp).mp hr.2
    change f.eval r = 0
    simpa only [f,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,hh,mul_comm]
      using hz (r • x) hl hu
  have he := congrArg (fun g : ℝ[X] => g.coeff k.val) hzero
  simpa only [f,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero,Fin.val_inj,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true] using he

theorem homogeneous_parts_zero {N : ℕ} (p : Fin N → E → ℝ)
    (hh : ∀ n (r : ℝ) x, p n (r • x) = r ^ n.val * p n x)
    (hz : ∀ x : E, 7 < ‖x‖ → ‖x‖ < 8 → ∑ n, p n x = 0)
    (k : Fin N) : p k = 0 := by
  funext x
  rcases eq_or_ne x 0 with rfl | hx
  · obtain ⟨y,hy⟩ := exists_ne (0 : E)
    have he := hh k 0 y
    rw [zero_smul, ray_zero p hh hz y hy k, mul_zero] at he
    exact he
  · exact ray_zero p hh hz x hx k

namespace Jets

variable {U : Type} [AddCommGroup U] [Module ℝ U]

/-- The kernel of the orders strictly below n. -/
def layer (p : ℕ → U →ₗ[ℝ] (E → ℝ)) (n : ℕ) : Submodule ℝ U where
  carrier := {c | ∀ k < n, p k c = 0}
  zero_mem' := fun k _ => map_zero (p k)
  add_mem' := by
    intro x y hx hy k hk
    rw [map_add, hx k hk, hy k hk, zero_add]
  smul_mem' := by
    intro a x hx k hk
    rw [map_smul, hx k hk, smul_zero]

/-- The possible leading terms at degree n. -/
abbrev forms (p : ℕ → U →ₗ[ℝ] (E → ℝ)) (n : ℕ) := (layer p n).map (p n)

variable [FiniteDimensional ℝ U] (p : ℕ → U →ₗ[ℝ] (E → ℝ))

theorem finite_cutoff : ∃ N, ∀ c ∈ layer p N, ∀ k, p k c = 0 := by
  classical
  have h : ∃ d, ∃ m, finrank ℝ (layer p m) = d := ⟨_,0,rfl⟩
  obtain ⟨N,hN⟩ := Nat.find_spec h
  refine ⟨N,fun c hc k => ?_⟩
  let m := N+k+1
  have hsub : layer p m ≤ layer p N :=
    fun x hx i hi => hx i (by unfold m; omega)
  have hdim : finrank ℝ (layer p N) ≤ finrank ℝ (layer p m) := by
    rw [hN]
    exact Nat.find_min' h ⟨m,rfl⟩
  have he := Submodule.eq_of_le_of_finrank_le hsub hdim
  rw [← he] at hc
  exact hc k (by unfold m; omega)

abbrev Ind (n : ℕ) := Fin (finrank ℝ (forms p n))

def basis (n : ℕ) : Module.Basis (Ind p n) ℝ (forms p n) :=
  Module.finBasis ℝ (forms p n)

theorem basis_lift (n : ℕ) (i : Ind p n) :
    ∃ c ∈ layer p n, p n c = (basis p n i : E → ℝ) :=
  (basis p n i).property

def lift (n : ℕ) (i : Ind p n) : U := Classical.choose (basis_lift p n i)

theorem lift_mem (n : ℕ) (i : Ind p n) : lift p n i ∈ layer p n :=
  (Classical.choose_spec (basis_lift p n i)).1

theorem lift_eq (n : ℕ) (i : Ind p n) :
    p n (lift p n i) = (basis p n i : E → ℝ) :=
  (Classical.choose_spec (basis_lift p n i)).2

theorem subtract_head (n : ℕ) (c : U) (hc : c ∈ layer p n) :
    ∃ b ∈ Submodule.span ℝ (range (lift p n)), c-b ∈ layer p (n+1) := by
  let w : forms p n := ⟨p n c,c,hc,rfl⟩
  let d := (basis p n).repr w
  let b := ∑ i, d i • lift p n i
  refine ⟨b,(Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨d,rfl⟩,?_⟩
  have hb : b ∈ layer p n := (layer p n).sum_mem fun i _ =>
    (layer p n).smul_mem _ (lift_mem p n i)
  have he : p n b = p n c := by
    have hrepr := congrArg ((forms p n).subtype) ((basis p n).sum_repr w)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at hrepr
    unfold b
    simp only [map_sum, map_smul, lift_eq]
    exact hrepr
  intro k hk
  rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with rfl | hk
  · rw [map_sub, he, sub_self]
  exact ((layer p n).sub_mem hc hb) k hk

abbrev Index (N : ℕ) := Σ k : Fin N, Ind p k.val

def chosen {N : ℕ} (j : Index p N) := lift p j.1 j.2

theorem subtract_all (N : ℕ) (c : U) :
    ∃ d : Index p N → ℝ, (c - ∑ j, d j • chosen p j) ∈ layer p N := by
  let W := Submodule.span ℝ (range (chosen p (N := N)))
  have h (n : ℕ) (hn : n ≤ N) : ∃ b ∈ W, c-b ∈ layer p n := by
    induction n with
    | zero =>
      exact ⟨0,W.zero_mem,fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
    | succ n ih =>
      obtain ⟨b,hb,hc⟩ := ih (by omega)
      obtain ⟨a,ha,he⟩ := subtract_head p n _ hc
      have hsub : Submodule.span ℝ (range (lift p n)) ≤ W := by
        apply Submodule.span_mono
        rintro _ ⟨i,rfl⟩
        exact ⟨⟨⟨n,hn⟩,i⟩,rfl⟩
      exact ⟨b+a,W.add_mem hb (hsub ha),by rwa [← sub_sub]⟩
  obtain ⟨b,hb,hc⟩ := h N le_rfl
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hb
  exact ⟨d, by rwa [hd]⟩

theorem heads_independent (N : ℕ)
    (hh : ∀ n c (r : ℝ) x, p n c (r • x) = r ^ n * p n c x)
    (d : Index p N → ℝ)
    (hz : ∀ x : E, 7 < ‖x‖ → ‖x‖ < 8 →
      ∑ j, d j * p j.1.val (chosen p j) x = 0) :
    ∀ j, d j = 0 := by
  let H (k : Fin N) (x : E) :=
    ∑ i : Ind p k.val, d ⟨k,i⟩ * p k (lift p k i) x
  have hh' (k : Fin N) (r : ℝ) (x : E) : H k (r • x) = r ^ k.val * H k x := by
    simp only [H,hh,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hz' (x : E) (hl : 7 < ‖x‖) (hu : ‖x‖ < 8) : ∑ k, H k x = 0 := by
    have he := hz x hl hu
    rw [Fintype.sum_sigma] at he
    exact he
  rintro ⟨k,i⟩
  refine Fintype.linearIndependent_iff.mp (basis p k).linearIndependent
    (fun j => d ⟨k,j⟩) ?_ i
  apply (forms p k).subtype_injective
  rw [map_sum,map_zero]
  simp only [map_smul]
  funext x
  have he := congrFun (homogeneous_parts_zero H hh' hz' k) x
  simp only [H,lift_eq] at he
  simp only [Submodule.subtype_apply,Finset.sum_apply, Pi.smul_apply,smul_eq_mul]
  exact he

end Jets
end Gsqg.Plane.Tests
