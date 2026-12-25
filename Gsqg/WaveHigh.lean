module

public import Gsqg.WaveBootstrap
public import Gsqg.WaveMarked
public import Gsqg.WaveResolvent
public import Gsqg.WaveSpectrum
public import Gsqg.WaveKernel
public import Gsqg.WaveCompatibility
public import Gsqg.WaveTame

@[expose] public section

/-!
# The high-order estimates for the nonlinear wave

In (nl:N6b) level m is the jet of order m+1. The index n of a row
is its actual degree. Source sums go through N+2 and input sums
through N+1. The radius is chosen before any level.

The finite convolution bounds feed into `Rows.estimates`. For the physical
front, `Series.rows` derives all its hypotheses from the formal recursion,
modal kernels and resolvent bounds. `common` and `physical` give the
uniform choice of constants. `exact_degrees` removes the empty quadratic
first harmonic, and `Series.projections` identifies the two norms.
-/

noncomputable section
open Finset
namespace Gsqg.WaveHigh

open WaveRadius WaveBootstrap
open WaveMarked (highest topSum lowerSum lowerCost partialSum mixedSum)

/-- Constants before summing in the degree variable. Only level zero,
the leading tame coefficient U and the leading resolvent coefficient R
enter the radius. -/
structure Costs where
  seed : ℕ → ℝ
  base : ℝ
  U : ℝ
  V : ℕ → ℝ
  mix : ℕ → ℝ
  R : ℝ
  M : ℕ → ℝ
  seed0 : ∀ n, 0 ≤ seed n
  base0 : 0 ≤ base
  U0 : 0 ≤ U
  V0 : ∀ n, 0 ≤ V n
  mix0 : ∀ n, 0 ≤ mix n
  R0 : 0 ≤ R
  M0 : ∀ n, 0 ≤ M n

namespace Costs
variable (c : Costs)

def leading := c.U * arityCost 3 2 * (3*c.seed 0)

def D := max (max (c.seed 0) (cost (c.M 0 * c.base)))
  (max (c.base * arityCost 2 2) (max c.leading c.R))

def cubic (m : ℕ) (K : ℝ) :=
  c.mix m * (2*K^2) + c.U * (arityCost 3 3 * K^3) + c.V m * lowerCost (m+1) 3 K

def C (m : ℕ) (K : ℝ) :=
  max (max (c.seed m) (c.M (m-1) + c.M m))
    (max (c.V m * lowerCost (m+1) 2 K)
      (max (c.base * (2 * K^2 + arityCost 2 3 * K^3)) (c.cubic m K)))

theorem seed_D : c.seed 0 ≤ c.D := (le_max_left _ _).trans (le_max_left _ _)
theorem cost_D : cost (c.M 0 * c.base) ≤ c.D :=
  (le_max_right _ _).trans (le_max_left _ _)
theorem D_nonneg : 0 ≤ c.D := (c.seed0 0).trans c.seed_D
theorem quad_D : c.base * arityCost 2 2 ≤ c.D :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem leading_D : c.leading ≤ c.D :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
theorem R_D : c.R ≤ c.D :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem seed_C (m : ℕ) (K : ℝ) : c.seed m ≤ c.C m K :=
  (le_max_left _ _).trans (le_max_left _ _)
theorem C_nonneg (m : ℕ) (K : ℝ) : 0 ≤ c.C m K := (c.seed0 _).trans (c.seed_C m K)
theorem resolvent_C (m : ℕ) : c.M m + c.M (m+1) ≤ c.C (m+1) 0 :=
  (le_max_right _ _).trans (le_max_left _ _)
theorem M_C (m : ℕ) : c.M (m+1) ≤ c.C (m+1) 0 :=
  (le_add_of_nonneg_left (c.M0 m)).trans (c.resolvent_C m)
theorem lower_C (m : ℕ) (K : ℝ) : c.V m * lowerCost (m+1) 2 K ≤ c.C m K :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem base_C (K : ℝ) :
    c.base * (2 * K^2 + arityCost 2 3 * K^3) ≤ c.C 0 K :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
theorem cubic_C (m : ℕ) (K : ℝ) : c.cubic m K ≤ c.C m K :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

end Costs

def topRow (x z : ℕ → ℝ) (d n : ℕ) :=
  ∑ i ∈ Icc d n, (i:ℝ)^2 * 8^i * highest x z n i

def lowRow (x y : ℕ → ℝ) (m d n : ℕ) :=
  ∑ i ∈ Icc d n, (i:ℝ) * 8^i * WaveMarked.lower x y m n i

abbrev Table := ℕ → ℕ → ℝ

def X (A B : Table) (m : ℕ) := A m + B m

/-- Degreewise estimates from (nl:tame), (nl:P1Q), and (nl:res).
These contain no smallness or summability assumptions. -/
structure Rows (c : Costs) (μ : ℝ) (A B P Q : Table) : Prop where
  An : ∀ m n, 0 ≤ A m n
  Bn : ∀ m n, 0 ≤ B m n
  Pn : ∀ m n, 0 ≤ P m n
  Qn : ∀ m n, 0 ≤ Q m n
  first : 1 ≤ A 0 1
  seed : ∀ m, A m 1 ≤ c.seed m
  Bfirst : ∀ m, B m 1 = 0
  mono : ∀ m n, X A B m n ≤ X A B (m+1) n
  quad : ∀ n, 2 ≤ n → Q 0 n ≤ c.base * fan (X A B 0) 2 n
  cubic : ∀ n, 2 ≤ n → P 0 n ≤
    c.base * (cross (X A B 0) (B 0) n + fan (X A B 0) 3 n)
  tame : ∀ m n, 2 ≤ n → Q (m+1) n ≤
    c.U * topRow (X A B 0) (X A B (m+1)) 2 n +
    c.V (m+1) * lowRow (X A B 0) (X A B m) (m+2) 2 n
  projected : ∀ m n, 2 ≤ n → P (m+1) n ≤
    c.mix (m+1) * cross (X A B (m+1)) (B (m+1)) n +
    c.U * topRow (X A B 0) (X A B (m+1)) 3 n +
    c.V (m+1) * lowRow (X A B 0) (X A B m) (m+2) 3 n
  resolvent : ∀ m n, 2 ≤ n → X A B (m+1) n ≤
    c.R * Q (m+1) n + (c.M m + c.M (m+1)) * (Q m n + (μ^2)⁻¹ * P m n)
  outer : ∀ m n, 2 ≤ n → B m n ≤ c.M m * Q m n
  resonant : ∀ m n, 2 ≤ n → A m n ≤ c.M m * (μ^2)⁻¹ * P m n

def acc (x : ℕ → ℝ) (r : ℝ) (N : ℕ) := trunc (shift x) r (N+1)

section Generic
variable {c : Costs} {μ r : ℝ} {A B P Q : Table} {N : ℕ}

theorem acc_mono {f g : ℕ → ℝ} (hr : 0 ≤ r) (h : ∀ n, 2 ≤ n → f n ≤ g n) (N : ℕ) :
    acc f r N ≤ acc g r N := by
  unfold acc trunc shift
  exact sum_le_sum fun n _ =>
    mul_le_mul_of_nonneg_left (h (n+2) (Nat.le_add_left _ _)) (pow_nonneg hr _)

theorem acc_add (f g : ℕ → ℝ) (r : ℝ) (N : ℕ) :
    acc (fun n => f n + g n) r N = acc f r N + acc g r N :=
  trunc_add (shift f) (shift g) r (N+1)

theorem acc_mul (u : ℝ) (f : ℕ → ℝ) (r : ℝ) (N : ℕ) :
    acc (fun n => u * f n) r N = u * acc f r N := by
  unfold acc trunc shift
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem acc_nonneg {f : ℕ → ℝ} (hr : 0 ≤ r) (hf : ∀ n, 0 ≤ f n) (N : ℕ) :
    0 ≤ acc f r N := trunc_nonneg (fun n => hf (n+2)) hr (N+1)

namespace Rows
variable (h : Rows c μ A B P Q)
include h

theorem Xn (m n : ℕ) : 0 ≤ X A B m n := add_nonneg (h.An _ _) (h.Bn _ _)

theorem full_eq (m N : ℕ) (r : ℝ) :
    partialSum (X A B m) r N = total (A m 1) (shift (A m)) (shift (B m)) r N :=
  full_eq_total (A m) (h.Bfirst m) r N

theorem B_eq (m N : ℕ) (r : ℝ) :
    partialSum (B m) r N = trunc (shift (B m)) r N := by
  rw [partialSum,h.Bfirst,zero_mul,zero_add]
  rfl

theorem mono_full (hr : 0 ≤ r) (m N : ℕ) :
    partialSum (X A B m) r N ≤ partialSum (X A B (m+1)) r N :=
  add_le_add (mul_le_mul_of_nonneg_right (h.mono m 1) hr)
    (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h.mono m _) (pow_nonneg hr _))

theorem base_full (hr : 0 ≤ r) (m N : ℕ) :
    partialSum (X A B 0) r N ≤ partialSum (X A B m) r N := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (h.mono_full hr m N)

theorem low (hr : 0 ≤ r) : Low (A 0 1) μ r c.D (shift (A 0)) (shift (B 0)) := by
  refine WaveBootstrap.low (h.An 0) (h.Bn 0) (h.Bfirst 0)
    ⟨h.first,(h.seed 0).trans c.seed_D⟩ (mul_nonneg (c.M0 0) c.base0) c.cost_D hr ?_ ?_
  · intro n hn
    apply (h.outer 0 n hn).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.quad n hn) (c.M0 0)
  · intro n hn
    apply (h.resonant 0 n hn).trans
    apply (mul_le_mul_of_nonneg_left (h.cubic n hn)
      (mul_nonneg (c.M0 0) (inv_nonneg.mpr (sq_nonneg μ)))).trans_eq
    unfold X
    ring

theorem sum_quad (hr : 0 ≤ r) (hs : partialSum (X A B 0) r N ≤ 1/32) :
    acc (Q 0) r N ≤ c.D * partialSum (X A B 0) r N ^ 2 := by
  apply (WaveBootstrap.sum_le hr h.quad (N+1)).trans
  apply (mul_le_mul_of_nonneg_left (sum_fan (h.Xn 0) hr (le_refl 2) hs) c.base0).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right c.quad_D (sq_nonneg _)

theorem sum_tame (hsmall : Small c.D μ r) (hr' : r ≤ 1) (m : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hx : partialSum (X A B 0) r N ≤ 1/32)
    (hy : partialSum (X A B m) r N ≤ K*r) :
    acc (Q (m+1)) r N ≤ c.D * r * partialSum (X A B (m+1)) r N +
      c.C (m+1) K * r^2 := by
  have hr := hsmall.nonneg
  have hR : partialSum (X A B 0) r N ≤ 3 * c.seed 0 * r :=
    (h.full_eq 0 N r).trans_le (((h.low hr).size hsmall N).1.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.seed 0) (by norm_num)) hr))
  have hi := acc_mono hr (h.tame m) N
  rw [acc_add,acc_mul,acc_mul] at hi
  have ht := WaveMarked.tame (h.Xn 0) (h.Xn m) (h.Xn (m+1)) hr hr' hx
    (h.base_full hr m N) hR hK hy c.U0 (c.V0 (m+1)) (m+2)
  exact (hi.trans ht).trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c.leading_D hr)
      (WaveMarked.nonneg (h.Xn _) hr _))
    (mul_le_mul_of_nonneg_right (c.lower_C (m+1) K) (sq_nonneg _)))

theorem sum_cubic (hr : 0 ≤ r) (hr' : r ≤ 1) (m : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hx : partialSum (X A B 0) r N ≤ 1/32)
    (hy : partialSum (X A B m) r N ≤ K*r) (hb : trunc (shift (B m)) r N ≤ K*r^2) :
    acc (P m) r N ≤ c.C m K * r^3 := by
  cases m with
  | zero =>
    have hh := sum_projected (h.Xn 0) (h.Bn 0) (h.Bfirst 0) c.base0 hr hx h.cubic
    have hn := WaveMarked.nonneg (h.Xn 0) hr N
    have hb' := trunc_nonneg (A := shift (B 0)) (fun n => h.Bn 0 (n+2)) hr N
    have h23 := arityCost_nonneg 2 3
    have hc := c.base0
    apply hh.trans
    change c.base * (2 * (partialSum (X A B 0) r N * _) +
        arityCost 2 3 * partialSum (X A B 0) r N ^ 3) ≤ _
    calc
      _ ≤ c.base * (2 * (K*r * (K*r^2)) + arityCost 2 3 * (K*r)^3) := by gcongr
      _ = c.base * (2 * K^2 + arityCost 2 3 * K^3) * r^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (c.base_C K) (pow_nonneg hr _)
  | succ m =>
    have hi := acc_mono hr (h.projected m) N
    rw [acc_add,acc_add,acc_mul,acc_mul,acc_mul] at hi
    have hp := WaveMarked.projected (h.Xn 0) (h.Xn m) (h.Xn (m+1)) (h.Bn (m+1)) hr hr' hx
      (h.base_full hr m N) (h.mono_full hr m N) hK hy
      ((h.B_eq _ _ _).trans_le hb) (c.mix0 (m+1)) c.U0 (c.V0 (m+1)) (m+2)
    exact (hi.trans hp).trans (mul_le_mul_of_nonneg_right (c.cubic_C (m+1) K) (pow_nonneg hr _))

theorem sum_resolvent (hr : 0 ≤ r) (m N : ℕ) :
    total (A (m+1) 1) (shift (A (m+1))) (shift (B (m+1))) r (N+1) ≤
    A (m+1) 1*r + c.D * acc (Q (m+1)) r N +
      c.C (m+1) 0 * (acc (Q m) r N + (μ^2)⁻¹ * acc (P m) r N) := by
  have hh := acc_mono hr (h.resolvent m) N
  rw [acc_add,acc_mul,acc_mul,acc_add,acc_mul] at hh
  rw [← h.full_eq,partialSum,X,Pi.add_apply,h.Bfirst,add_zero,add_assoc]
  apply add_le_add le_rfl
  refine hh.trans (add_le_add
    (mul_le_mul_of_nonneg_right c.R_D (acc_nonneg hr (h.Qn _) _))
    (mul_le_mul_of_nonneg_right (c.resolvent_C m) ?_))
  exact add_nonneg (acc_nonneg hr (h.Qn _) _) (mul_nonneg
    (inv_nonneg.mpr (sq_nonneg μ)) (acc_nonneg hr (h.Pn _) _))

/-- Assemble the finite estimates without taking the radius to depend on m. -/
theorem estimates (hm : μ ∈ Set.Ioc 0 1) (hs : r ∈ Set.Icc 0 (radius c.D * μ)) :
    Estimates (fun m => A m 1) (fun m => shift (A m)) (fun m => shift (B m))
      (fun m => acc (P m) r) (fun m => acc (Q m) r) μ r c.D c.C := by
  have hr := hs.1
  have hr' := hs.2.trans ((mul_le_of_le_one_left hm.1.le (radius_mem c.D_nonneg).2).trans hm.2)
  refine ⟨h.low hr,fun m n => h.An m (n+2),fun m n => h.Bn m (n+2),
    fun m => (h.seed _).trans (c.seed_C _ _),?_,?_,?_,h.sum_resolvent hr,?_,?_⟩
  · intro N hx
    rw [← h.full_eq] at hx ⊢
    exact h.sum_quad hr hx
  · intro m K N hK hx hy
    rw [← h.full_eq] at hx hy ⊢
    exact h.sum_tame (small c.D_nonneg hm hs) hr' m hK hx hy
  · intro m K N hK hx hy hb
    rw [← h.full_eq] at hx hy
    exact h.sum_cubic hr hr' m hK hx hy hb
  · intro m N
    exact (WaveBootstrap.sum_le hr (h.outer (m+1)) (N+1)).trans
      (mul_le_mul_of_nonneg_right (c.M_C m) (acc_nonneg hr (h.Qn _) _))
  · intro m N
    exact (WaveBootstrap.sum_le hr (h.resonant (m+1)) (N+1)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (c.M_C m)
        (inv_nonneg.mpr (sq_nonneg μ))) (acc_nonneg hr (h.Pn _) _))

end Rows

theorem uniform (c : Costs) :
    radius c.D ∈ Set.Ioc 0 1 ∧ ∀ m, ∃ K : ℝ, 0 ≤ K ∧
    ∀ {μ r A B P Q}, Rows c μ A B P Q → μ ∈ Set.Ioc 0 1 →
      r ∈ Set.Icc 0 (radius c.D * μ) → Bound (shift (A m)) (shift (B m)) μ r K := by
  obtain ⟨hr,hb⟩ := nl_N6b c.D_nonneg (C := c.C) (fun m k _ => c.C_nonneg m k)
  refine ⟨hr,fun m => ?_⟩
  obtain ⟨K,hK,h⟩ := hb m
  exact ⟨K,hK,fun hR hμ hs => h (hR.estimates hμ hs) hμ hs⟩

end Generic
open scoped GraphFront
open Weighted (Front both)
open WaveResolvent (Space Bounds)
open GraphBounds (size size_eq_norm size_nonneg)
open WaveCoefficients (Atoms Coeff Formal seed atomic mass window pOne pRest mass_sum mass_nonneg)
open ModeCount (highOrder lowOrder supports)

/-- Lemma 3.8(c) on one tuple of integer frequencies. The two
coefficients have different permitted dependences on the jet order. -/
def Marks {F : Front} {m : ℕ} (w : ℤ → ℝ) (U V : ℝ)
    (L : Atoms (Space F (m+2))) : Prop :=
  ∀ i, 2 ≤ i → ∀ (t : Fin i → ℤ) (a : Fin i → Space F (m+2)),
    w (∑ j, t j) * ‖L i t a‖ ≤
      U * ((i:ℝ)^2 * 8^i) * (∑ z, ∏ j, w (t j) * size (highOrder (m+2) z j) (a j)) +
      V * ((i:ℝ) * 8^i) * ∑ S ∈ supports (Fin i) (m+2),
        ∏ j, w (t j) * size (lowOrder (m+2) S j) (a j)

section Atom
variable {F : Front} {m : ℕ} {w : ℤ → ℝ} {U V : ℝ}
  {L : Atoms (Space F (m+2))}

theorem high_le (m : ℕ) {i : ℕ} (z j : Fin i) : highOrder (m+2) z j ≤ m+2 := by
  unfold highOrder
  split <;> omega

theorem low_le (m : ℕ) {i : ℕ} (S : Finset (Fin i)) (j : Fin i) :
    lowOrder (m+2) S j ≤ m+2 := by
  unfold lowOrder
  split <;> omega

def twoCost (U V : ℝ) := U * 2 + V * 4

/-- Two top-order slots and at most four subsets. -/
theorem Marks.two (h : Marks w U V L) (hw : ∀ k, 0 ≤ w k)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (t : Fin 2 → ℤ) (a : Fin 2 → Space F (m+2)) :
    w (∑ j, t j) * ‖L 2 t a‖ ≤
      twoCost U V * (2^2 * 8^2) * ∏ j, w (t j) * ‖a j‖ := by
  let Z := ∏ j, w (t j) * ‖a j‖
  have hn : 0 ≤ Z := prod_nonneg fun _ _ => mul_nonneg (hw _) (norm_nonneg _)
  have hslot (p : Fin 2 → ℕ) (hp : ∀ j, p j ≤ m+2) :
      (∏ j, w (t j) * size (p j) (a j)) ≤ Z :=
    prod_le_prod₀ (fun _ _ => mul_nonneg (hw _) (size_nonneg _ _))
      (fun j _ => mul_le_mul_of_nonneg_left (GraphInitial.size_le (hp j) _) (hw _))
  have hcard : (supports (Fin 2) (m+2)).card ≤ 4 := by
    unfold supports
    apply (card_le_card (filter_subset _ _)).trans
    rw [card_powerset,card_univ,Fintype.card_fin]
    norm_num
  have hh : (∑ z, ∏ j, w (t j) * size (highOrder (m+2) z j) (a j)) ≤ 2*Z := by
    apply (sum_le_sum (s := univ) (g := fun _ => Z)
      (fun z _ => hslot _ (high_le m z))).trans_eq
    simp
  have hl : (∑ S ∈ supports (Fin 2) (m+2),
      ∏ j, w (t j) * size (lowOrder (m+2) S j) (a j)) ≤ 4*Z := by
    apply (sum_le_sum (g := fun _ => Z) (fun S _ => hslot _ (low_le m S))).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hn
  apply (h 2 le_rfl t a).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity))
    (mul_le_mul_of_nonneg_left hl (by positivity))).trans
  change _ ≤ twoCost U V * (2^2 * 8^2) * Z
  unfold twoCost
  norm_num
  nlinarith [mul_nonneg hV hn]

private theorem mark_sum {ι : Type*} {i : ℕ} (S : Finset ι) (order : ι → Fin i → ℕ)
    (w : ℤ → ℝ) (f : Fin i → ℤ → Space F (m+2)) (N : Fin i → ℕ) :
    (∑ t ∈ Fintype.piFinset (fun j => window (N j)), ∑ s ∈ S, ∏ j,
      w (t j) * size (order s j) (f j (t j))) =
    ∑ s ∈ S, ∏ j, ∑ k ∈ window (N j), w k * size (order s j) (f j k) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [prod_univ_sum]

theorem Marks.mass_bound (h : Marks w U V L) (hw : ∀ k, 0 ≤ w k)
    {i : ℕ} (hi : 2 ≤ i) (f : Fin i → ℤ → Space F (m+2)) (N : Fin i → ℕ)
    (hf : ∀ j, Function.support (f j) ⊆ ↑(window (N j)))
    (hz : ∀ (t : Fin i → ℤ) (a : Fin i → Space F (m+2)),
      (∃ j, a j = 0) → L i t a = 0)
    (K : Finset ℤ) :
    mass w K (atomic L i f) ≤
      U * ((i:ℝ)^2 * 8^i) *
        (∑ z, ∏ j, ∑ k ∈ window (N j), w k * size (highOrder (m+2) z j) (f j k)) +
      V * ((i:ℝ) * 8^i) *
        ∑ S ∈ supports (Fin i) (m+2), ∏ j,
          ∑ k ∈ window (N j), w k * size (lowOrder (m+2) S j) (f j k) := by
  let T := Fintype.piFinset (fun j => window (N j))
  let v (t : Fin i → ℤ) (k : ℤ) := if ∑ j, t j = k then L i t (fun j => f j (t j)) else 0
  have he : atomic L i f = fun k => ∑ t ∈ T, v t k := by
    funext k
    unfold atomic
    apply tsum_eq_sum
    intro t ht
    have hzero : ∃ j, f j (t j) = 0 := by
      by_contra! hzero
      exact ht (Fintype.mem_piFinset.mpr fun j => hf j (hzero j))
    simp only [hz t _ hzero,ite_self]
  have ht (t : Fin i → ℤ) : mass w K (v t) ≤
      w (∑ j, t j) * ‖L i t (fun j => f j (t j))‖ := by
    unfold mass
    by_cases hm : (∑ j, t j) ∈ K
    · rw [sum_eq_single_of_mem _ hm]
      · simp only [v,ite_true,le_refl]
      · intro k _ hk
        simp only [v,ite_eq_right (Ne.symm hk), norm_zero, mul_zero]
    · rw [sum_eq_zero (by
        intro k hk
        have hn : (∑ j, t j) ≠ k := by intro hek; apply hm; rwa [hek]
        simp only [v,ite_eq_right hn,norm_zero,mul_zero])]
      exact mul_nonneg (hw _) (norm_nonneg _)
  rw [he]
  apply (mass_sum T v hw K).trans
  rw [← mark_sum univ (highOrder (m+2)) w f N,
    ← mark_sum (supports (Fin i) (m+2)) (lowOrder (m+2)) w f N]
  conv_rhs => rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun t _ => (ht t).trans (h i hi t _)

open WaveCoefficients (allTerms AtomBound two mixed_mass)
open WaveMarked (family slot)

theorem Marks.all (h : Marks w U V L) (hw : ∀ k, 0 ≤ w k)
    (hz : ∀ i, 2 ≤ i → ∀ (t : Fin i → ℤ) (a : Fin i → Space F (m+2)),
      (∃ j, a j = 0) → L i t a = 0)
    {Z : Coeff (Space F (m+2))} (hs : ∀ n, Function.support (Z n) ⊆ ↑(window n))
    {x y z : ℕ → ℝ}
    (hx : ∀ n, (∑ k ∈ window n, w k * size 1 (Z n k)) = x n)
    (hy : ∀ n, (∑ k ∈ window n, w k * size (m+1) (Z n k)) = y n)
    (ht : ∀ n, (∑ k ∈ window n, w k * size (m+2) (Z n k)) = z n)
    {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (K : Finset ℤ) :
    (∑ i ∈ Icc d n, allTerms w (atomic L) Z K n i) ≤
      U * topRow x z d n + V * lowRow x y (m+2) d n := by
  unfold topRow lowRow
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hi' := hd.trans (mem_Icc.mp hi).1
  unfold highest WaveMarked.lower family
  rw [← mul_assoc U,← mul_assoc V,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro ν _
  apply (h.mass_bound hw hi' (fun j => Z (ν j).val) (fun j => (ν j).val)
    (fun _ => hs _) (hz i hi') K).trans_eq
  congr 1
  · congr 1
    apply sum_congr rfl
    intro s _
    apply prod_congr rfl
    intro j _
    by_cases hj : j = s
    · simp only [highOrder,slot,mem_singleton,hj,ite_true,ht]
    · simp only [highOrder,slot,mem_singleton,ite_eq_right hj,hx]
  · congr 1
    apply sum_congr rfl
    intro s _
    apply prod_congr rfl
    intro j _
    have he : max 1 (m+2-1) = m+1 := by omega
    by_cases hj : j ∈ s
    · simp only [lowOrder,slot,id,ite_eq_left hj,he,hy]
    · simp only [lowOrder,slot,id,ite_eq_right hj,hx]

/-- We only need the unrestricted bound at arity two for the two mixed terms. -/
def quadratic {E : Type*} [Zero E] (M : Atoms E) : Atoms E :=
  fun i t a => if i = 2 then M i t a else 0

theorem twoCost_nonneg (hU : 0 ≤ U) (hV : 0 ≤ V) : 0 ≤ twoCost U V := by
  unfold twoCost
  positivity

theorem quad_bound (h : AtomBound w (twoCost U V) (quadratic L))
    (hw : ∀ k, 0 ≤ w k) (hU : 0 ≤ U) (hV : 0 ≤ V)
    {Z : Coeff (Space F (m+2))} (hs : ∀ n, Function.support (Z n) ⊆ ↑(window n))
    (n : ℕ) :
    allTerms w (atomic L) Z (pOne n) n 2 ≤ twoCost U V * (2^2 * 8^2) *
      cross (WaveCoefficients.X w Z) (WaveCoefficients.B w Z) n := by
  unfold cross
  rw [mul_sum]
  apply sum_le_sum
  intro ν _
  have he : (fun j => Z (ν j).val) = two (Z (ν 0).val) (Z (ν 1).val) := by
    funext j
    by_cases hj : j = 0
    · rw [hj, WaveCoefficients.two_zero]
    have : j = 1 := by omega
    rw [this, WaveCoefficients.two_one]
  rw [he]
  exact mixed_mass h.adds (h.tame hw) (twoCost_nonneg hU hV) hw hs _ _ _

end Atom

open VerticalJet (coord)
open WaveResolvent (costAll)
open WaveKernel (forms matrix)
open WaveTame (topCost topCost_nonneg)

section Physical

variable (F : Front) (he : F.ε ≤ 1/10) {α : ℝ} (ha : 0 < α) (h1 : α < 1)
  {l : ℝ} (hl : 0 ≤ l)

theorem real_marks (m : ℕ) :
    Marks (weight l) (topCost F α) (WaveTame.lowerCost F α (m+2))
      (matrix F he ha h1 l hl (m+2) (by omega)) :=
  fun _ hi => WaveTame.higher F he ha h1 l hl (m+2) (by omega) hi

theorem real_quadratic (m : ℕ) :
    WaveCoefficients.AtomBound (weight l)
      (twoCost (topCost F α) (WaveTame.lowerCost F α (m+2)))
      (quadratic (matrix F he ha h1 l hl (m+2) (by omega))) := by
  refine ⟨?_, WaveKernel.left F he ha h1 l hl _ _, WaveKernel.right F he ha h1 l hl _ _, ?_⟩
  · intro i hi t a hz
    simp only [quadratic,WaveKernel.zero F he ha h1 l hl _ _ i hi t a hz,ite_self]
  intro i hi t a
  have hU := topCost_nonneg F α
  have hV := WaveTame.lowerCost_nonneg F α (m+2)
  by_cases ht : i = 2
  · subst i
    rw [Nat.cast_ofNat]
    exact (real_marks F he ha h1 hl m).two (weight_nonneg hl) hU hV _ _
  · simp only [quadratic,ite_eq_right ht,norm_zero,mul_zero]
    exact mul_nonneg (mul_nonneg (twoCost_nonneg hU hV) (by positivity))
      (prod_nonneg fun _ _ => mul_nonneg (weight_nonneg hl _) (norm_nonneg _))

def prices (H C : ℝ) (M : ℕ → ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C) (hM : ∀ m, 0 ≤ M m) :
    Costs where
  seed m := 2 * (1+H) * costAll F ha h1 (m+1)
  base := WaveTame.constant F α * (2^2 * 8^2)
  U := topCost F α
  V m := WaveTame.lowerCost F α (m+1)
  mix m := twoCost (topCost F α) (WaveTame.lowerCost F α (m+1)) * (2^2 * 8^2)
  R := C
  M m := M (m+1)
  seed0 m := mul_nonneg (by positivity) (WaveResolvent.costAll_pos _ _ _ _).le
  base0 := mul_nonneg (WaveTame.constant_nonneg ..) (by norm_num)
  U0 := topCost_nonneg ..
  V0 _ := WaveTame.lowerCost_nonneg ..
  mix0 _ := mul_nonneg (twoCost_nonneg (topCost_nonneg ..)
    (WaveTame.lowerCost_nonneg ..)) (by norm_num)
  R0 := hC
  M0 _ := hM _

/-- A tower of formal solutions from the same leading eigenfunction.
There is no summability assumption or source estimate in this input. -/
structure Series (l μ : ℝ) (hl : 0 ≤ l) (e : Space F 0) where
  leading : WaveSpectrum.Leading F ha h1 l μ e
  u : ∀ m, Space F (m+1)
  Z : ∀ m, Coeff (Space F (m+1))
  lift : ∀ m, coord (both F) (m+1) 0 (u m) = coord (both F) 0 0 e
  control : ∀ m, ‖u m‖ ≤ costAll F ha h1 (m+1)
  formal : ∀ m, Formal l (WaveSpectrum.family F ha h1 (m+1) l μ)
    (forms F he ha h1 l hl (m+1) (by omega))
    (seed (u m) (GraphNegative.jet (both F) (m+1) (u m))) (Z m)

variable {μ C H : ℝ} {M : ℕ → ℝ} {e : Space F 0}

theorem series (hb : Bounds F ha h1 l μ C M) (hp : 0 < l)
    (hE : WaveSpectrum.Leading F ha h1 l μ e) (hs : WavePhase.Symmetric F e) :
    Nonempty (Series F he ha h1 l μ hl e) := by
  choose u hu using fun m : ℕ =>
    WaveKernel.physical F he ha h1 l hl (show 1 ≤ m+1 by omega) hb hp hE hs
  choose Z hZ using fun m => (hu m).2.2.2.exists
  exact ⟨⟨hE,u,Z,fun m => (hu m).1,fun m => (hu m).2.2.1,hZ⟩⟩

namespace Series
variable {F he ha h1 hl}
  (s : Series F he ha h1 l μ hl e)
  (hb : Bounds F ha h1 l μ C M)

def A : Table := fun m => WaveCoefficients.A (weight l) (s.Z m)
def B : Table := fun m => WaveCoefficients.B (weight l) (s.Z m)
def source (m : ℕ) := WaveCoefficients.Q (forms F he ha h1 l hl (m+1) (by omega)) (s.Z m)
def P : Table := fun m n => mass (weight l) (pOne n) (s.source m n)
def Q : Table := fun m n => mass (weight l) (window n) (s.source m n)

theorem full (m : ℕ) :
    X s.A s.B m = WaveCoefficients.X (weight l) (s.Z m) :=
  funext fun _ => (WaveCoefficients.split_mass ..).symm

theorem seed_limits (hh : l ≤ H) (m : ℕ) :
    s.A m 1 ∈ Set.Icc 1 (2 * (1+H) * costAll F ha h1 (m+1)) := by
  have h0 : ‖coord (both F) 0 0 e‖ = 1 := by
    rw [← GraphBounds.size_zero,GraphBounds.size_eq_norm,s.leading.norm]
  have hu : 1 ≤ ‖s.u m‖ := by
    rw [← h0,← s.lift m,VerticalJet.norm_eq_sum (both F) (m+1) (s.u m)]
    exact single_le_sum (f := fun j => ‖coord (both F) (m+1) j (s.u m)‖)
      (fun _ _ => norm_nonneg _) (mem_univ 0)
  exact seed_bound (s.formal m) ⟨hl,hh⟩ ⟨hu,s.control m⟩
    ((GraphNegative.jet_norm _ _ _).trans_le (s.control m))

theorem first_outer (m : ℕ) : s.B m 1 = 0 := by
  unfold B WaveCoefficients.B mass
  apply sum_eq_zero
  intro k hk
  have hn : ¬ |k| = 1 := (mem_filter.mp hk).2
  have hp : k ≠ 1 := by intro hk'; subst k; simp at hn
  have hm : k ≠ -1 := by intro hk'; subst k; simp at hn
  rw [(s.formal m).first,seed,ite_eq_right hp,ite_eq_right hm,norm_zero,mul_zero]

include hb

theorem support (m n : ℕ) : Function.support (s.Z m n) ⊆ ↑(window n) := by
  intro k hk
  exact mem_Icc.mpr (abs_le.mp ((WaveKernel.row F he ha h1 l hl _ hb (s.formal m) n k).1 hk).2.1)

theorem lower_norm {j m : ℕ} (h : j ≤ m) (n : ℕ) (k : ℤ) :
    size (j+1) (s.Z m n k) = ‖s.Z j n k‖ := by
  rw [← GraphInitial.lower_norm (Nat.succ_le_succ h)]
  exact congrArg norm (WaveKernel.lower_solution F he ha h1 l hl _ _ (Nat.succ_le_succ h)
    hb (s.lift m) (s.lift j) (s.formal m) (s.formal j) n k)

theorem lower_source_norm {j m : ℕ} (h : j ≤ m) (n : ℕ) (k : ℤ) :
    size (j+1) (s.source m n k) = ‖s.source j n k‖ := by
  rw [← GraphInitial.lower_norm (Nat.succ_le_succ h)]
  exact congrArg norm (WaveKernel.lower_Q F he ha h1 l hl _ _ (Nat.succ_le_succ h)
    hb (s.lift m) (s.lift j) (s.formal m) (s.formal j) n k)

theorem level {j m : ℕ} (h : j ≤ m) (n : ℕ) :
    (∑ k ∈ window n, weight l k * size (j+1) (s.Z m n k)) = X s.A s.B j n := by
  rw [s.full]
  exact sum_congr rfl fun k _ => congrArg (weight l k * ·) (s.lower_norm hb h n k)

theorem mono (m n : ℕ) : X s.A s.B m n ≤ X s.A s.B (m+1) n := by
  rw [← s.level hb (Nat.le_succ m),s.full]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (GraphInitial.size_le (Nat.le_succ _) _) (weight_nonneg hl k)

theorem base_full (n : ℕ) :
    s.Q 0 n ≤ WaveTame.constant F α * (2^2 * 8^2) * fan (X s.A s.B 0) 2 n := by
  rw [s.full]
  exact (WaveCoefficients.massQ (weight_nonneg hl) _ _ _ _).trans
    (WaveCoefficients.all_bound (weight_nonneg hl) (WaveTame.tame F he ha h1 l hl)
      (WaveTame.constant_nonneg F α) (s.support hb 0) (window n) le_rfl n)

theorem base_projected (n : ℕ) (hn : 2 ≤ n) :
    s.P 0 n ≤ WaveTame.constant F α * (2^2 * 8^2) *
      (cross (X s.A s.B 0) (s.B 0) n + fan (X s.A s.B 0) 3 n) := by
  rw [s.full]
  exact WaveCoefficients.first_bound (WaveKernel.adds F he ha h1 l hl 1 le_rfl)
    (WaveTame.tame F he ha h1 l hl) (WaveTame.constant_nonneg F α)
    (weight_nonneg hl) (s.support hb 0) hn

theorem all (m : ℕ) {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (K : Finset ℤ) :
    (∑ i ∈ Icc d n, WaveCoefficients.allTerms (weight l)
      (forms F he ha h1 l hl (m+2) (by omega)) (s.Z (m+1)) K n i) ≤
      topCost F α * topRow (X s.A s.B 0) (X s.A s.B (m+1)) d n +
      WaveTame.lowerCost F α (m+2) * lowRow (X s.A s.B 0) (X s.A s.B m) (m+2) d n :=
  (real_marks F he ha h1 hl m).all (weight_nonneg hl)
    (WaveKernel.zero F he ha h1 l hl (m+2) (by omega)) (s.support hb (m+1))
    (s.level hb (Nat.zero_le (m+1))) (s.level hb (Nat.le_succ m)) (s.level hb (le_refl (m+1)))
    hd n K

theorem tame (m n : ℕ) :
    s.Q (m+1) n ≤ topCost F α * topRow (X s.A s.B 0) (X s.A s.B (m+1)) 2 n +
      WaveTame.lowerCost F α (m+2) * lowRow (X s.A s.B 0) (X s.A s.B m) (m+2) 2 n :=
  (WaveCoefficients.massQ (weight_nonneg hl) _ _ _ _).trans (s.all hb m le_rfl n (window n))

theorem projected (m n : ℕ) (hn : 2 ≤ n) :
    s.P (m+1) n ≤
      twoCost (topCost F α) (WaveTame.lowerCost F α (m+2)) * (2^2 * 8^2) *
        cross (X s.A s.B (m+1)) (s.B (m+1)) n +
      topCost F α * topRow (X s.A s.B 0) (X s.A s.B (m+1)) 3 n +
      WaveTame.lowerCost F α (m+2) * lowRow (X s.A s.B 0) (X s.A s.B m) (m+2) 3 n := by
  apply (WaveCoefficients.massQ (weight_nonneg hl)
    (forms F he ha h1 l hl (m+2) (by omega)) (s.Z (m+1)) (pOne n) n).trans
  have hd : Icc 2 n = insert 2 (Icc 3 n) := by
    ext i
    simp only [mem_Icc,mem_insert]
    omega
  rw [hd,sum_insert (by simp)]
  conv_rhs => rw [add_assoc]
  refine add_le_add ?_ (s.all hb m (d := 3) (by norm_num) n (pOne n))
  rw [s.full]
  exact quad_bound (real_quadratic F he ha h1 hl m) (weight_nonneg hl)
    (topCost_nonneg ..) (WaveTame.lowerCost_nonneg ..) (s.support hb (m+1)) n

theorem outer (m n : ℕ) (hn : 2 ≤ n) : s.B m n ≤ M (m+1) * s.Q m n := by
  have h := (s.formal m).bound_mass (WaveSpectrum.estimate_tail F ha h1 hb (m+1))
    (hb.pos_m _).le (weight_nonneg hl) hn (K := pRest n) (t := 1)
    (fun k hk => ite_eq_right (mem_filter.mp hk).2)
  rw [mul_one] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (hb.pos_m _).le
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun k _ _ => mul_nonneg (weight_nonneg hl k) (norm_nonneg _))

theorem resonant (m n : ℕ) (hn : 2 ≤ n) :
    s.A m n ≤ M (m+1) * (μ^2)⁻¹ * s.P m n :=
  (s.formal m).bound_mass (WaveSpectrum.estimate_tail F ha h1 hb (m+1))
    (hb.pos_m _).le (weight_nonneg hl) hn (K := pOne n) (t := (μ^2)⁻¹)
    (fun _ hk => ite_eq_left (mem_filter.mp hk).2)

open WaveResolvent (theta)

/-- High modes pay the resonant factor solely at the preceding order. -/
theorem top (m n : ℕ) (hn : 2 ≤ n) (k : ℤ) :
    ‖s.Z (m+1) n k‖ ≤ C * ‖s.source (m+1) n k‖ +
      (M (m+1) + M (m+2)) * theta μ k * ‖s.source m n k‖ := by
  by_cases hk : k = 0
  · subst k
    rw [(s.formal (m+1)).mean,norm_zero]
    exact add_nonneg (mul_nonneg hb.pos.le (norm_nonneg _))
      (mul_nonneg (mul_nonneg (add_nonneg (hb.pos_m _).le (hb.pos_m _).le)
        (by unfold theta; split <;> positivity)) (norm_nonneg _))
  have h₁ : ‖s.Z m n k‖ ≤ M (m+1) * theta μ k * ‖s.source m n k‖ :=
    (WaveKernel.row F he ha h1 l hl _ hb (s.formal m) n k).2 hn
  have h₂ := hb.top (m+1) n k ⟨by omega,hk,fun _ => hn⟩
    (s.Z (m+1) n k) (s.source (m+1) n k)
    ((s.formal (m+1)).equation n (by omega) k hk)
  rw [s.lower_source_norm hb (Nat.le_succ m)] at h₂
  have hc := (GraphBounds.size_ge (s.source (m+1) n k) (le_refl (m+2))).trans_eq
    (size_eq_norm _)
  rw [WaveResolvent.split_norm F,s.lower_norm hb (Nat.le_succ m)]
  apply (add_le_add h₁ (h₂.trans (add_le_add_left (mul_le_mul_of_nonneg_left hc hb.pos.le) _))).trans_eq
  ring

omit hb in
theorem weighted (m n : ℕ) :
    (∑ k ∈ window n, weight l k * (theta μ k * ‖s.source m n k‖)) ≤
      s.Q m n + (μ^2)⁻¹ * s.P m n := by
  unfold P Q mass pOne
  rw [sum_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro k _
  unfold theta
  by_cases hk : |k| = 1
  · rw [ite_eq_left hk,ite_eq_left hk,mul_left_comm]
    exact le_add_of_nonneg_left (mul_nonneg (weight_nonneg hl _) (norm_nonneg _))
  · rw [ite_eq_right hk,ite_eq_right hk,mul_zero,add_zero,one_mul]

theorem resolvent (m n : ℕ) (hn : 2 ≤ n) :
    X s.A s.B (m+1) n ≤ C * s.Q (m+1) n +
      (M (m+1) + M (m+2)) * (s.Q m n + (μ^2)⁻¹ * s.P m n) := by
  rw [s.full]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (s.weighted m n)
    (add_nonneg (hb.pos_m (m+1)).le (hb.pos_m (m+2)).le)))
  unfold Q WaveCoefficients.X mass
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro k _
  apply (mul_le_mul_of_nonneg_left (s.top hb m n hn k) (weight_nonneg hl k)).trans_eq
  ring

theorem rows (hh : l ≤ H) :
    Rows (prices F ha h1 H C M (hl.trans hh) hb.pos.le (fun m => (hb.pos_m m).le))
      μ s.A s.B s.P s.Q :=
  ⟨fun m n => mass_nonneg (weight_nonneg hl) (pOne n) (s.Z m n),
    fun m n => mass_nonneg (weight_nonneg hl) (pRest n) (s.Z m n),
    fun _ _ => mass_nonneg (weight_nonneg hl) _ _,fun _ _ => mass_nonneg (weight_nonneg hl) _ _,
    (s.seed_limits hh 0).1,fun m => (s.seed_limits hh m).2,s.first_outer,s.mono hb,
    fun n _ => s.base_full hb n,s.base_projected hb,fun m n _ => s.tame hb m n,
    s.projected hb,s.resolvent hb,s.outer hb,s.resonant hb⟩

/-- Identify both finite projected masses with the untruncated Fourier
norms. The omitted zero mode vanishes by the recurrence itself. -/
theorem projections (m n : ℕ) :
    s.A m n = (∑' k : ℤ, if |k| = 1 then weight l k * ‖s.Z m n k‖ else 0) ∧
    s.B m n = (∑' k : ℤ, if 2 ≤ |k| then weight l k * ‖s.Z m n k‖ else 0) := by
  have hz (k : ℤ) (hk : k ∉ window n) : s.Z m n k = 0 := by
    by_contra h
    exact hk (s.support hb m n h)
  constructor
  · unfold A WaveCoefficients.A pOne mass
    rw [sum_filter]
    exact (tsum_eq_sum (s := window n) (fun k hk => by
      simp only [hz k hk,norm_zero,mul_zero,ite_self])).symm
  · unfold B WaveCoefficients.B pRest mass
    rw [sum_filter]
    apply Eq.trans _ (tsum_eq_sum (s := window n) (fun k hk => by
      simp only [hz k hk,norm_zero,mul_zero,ite_self])).symm
    apply sum_congr rfl
    intro k _
    by_cases hk : k = 0
    · subst k
      simp only [(s.formal m).mean,norm_zero,mul_zero,ite_self]
    · have hp := abs_pos.mpr hk
      split_ifs <;> first | rfl | omega

end Series

def scale (H C : ℝ) (M : ℕ → ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C) (hM : ∀ m, 0 ≤ M m) :=
  (prices F ha h1 H C M hH hC hM).D

theorem threshold (hH : 0 ≤ H) (hC : 0 ≤ C) (hM : ∀ m, 0 ≤ M m) :
    WaveTame.threshold F ha h1 H M ≤ scale F ha h1 H C M hH hC hM :=
  le_max_left ..

variable {F he ha h1 hl}

theorem Series.same (s : Series F he ha h1 l μ hl e) (hb : Bounds F ha h1 l μ C M)
    {m : ℕ} {v : Space F (m+1)} {Z : Coeff (Space F (m+1))}
    (hv : coord (both F) (m+1) 0 v = coord (both F) 0 0 e)
    (hz : Formal l (WaveSpectrum.family F ha h1 (m+1) l μ)
      (forms F he ha h1 l hl (m+1) (by omega))
      (seed v (GraphNegative.jet (both F) (m+1) v)) Z) :
    s.Z m = Z := by
  have hu : v = s.u m := by
    apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
    exact hv.trans (s.lift m).symm
  subst v
  exact (s.formal m).unique hz (WaveSpectrum.invertible_tail F ha h1 hb (m+1))

theorem Series.first (s : Series F he ha h1 l μ hl e) (hs : WavePhase.Symmetric F e) :
    WaveTame.Solution F he ha h1 l μ hl (s.u 0) (s.Z 0) :=
  ⟨⟨e,s.leading,s.lift 0⟩,WavePhase.lift_symmetry F (s.lift 0) hs,
    ⟨WaveTame.lifted_norm F ha h1 s.leading (s.lift 0),s.control 0⟩,s.formal 0⟩

private theorem exact_indices {A B : ℕ → ℝ} {r K : ℝ}
    (h : Bound (shift A) (shift B) μ r K) (hA : shift A 0 = 0) :
    Summable (fun n : ℕ => r^(n+2) * B (n+2)) ∧
    (∑' n : ℕ, r^(n+2) * B (n+2)) ≤ K * r^2 ∧
    Summable (fun n : ℕ => r^(n+3) * A (n+3)) ∧
    (∑' n : ℕ, r^(n+3) * A (n+3)) ≤ K * (μ^2)⁻¹ * r^3 := by
  refine ⟨h.outer.1,h.outer.2,(summable_nat_add_iff 1).mpr h.resonant.1,?_⟩
  have hh := h.resonant.2
  rw [h.resonant.1.tsum_eq_zero_add,hA,mul_zero,zero_add] at hh
  exact hh

/-- Exact starting degrees of the two projected series in (nl:N6b). -/
theorem exact_degrees {m : ℕ} {v : Space F (m+1)} {Z : Coeff (Space F (m+1))} {r K : ℝ}
    (hb : Bounds F ha h1 l μ C M)
    (hz : Formal l (WaveSpectrum.family F ha h1 (m+1) l μ)
      (forms F he ha h1 l hl (m+1) (by omega))
      (seed v (GraphNegative.jet (both F) (m+1) v)) Z)
    (h : Bound (shift (WaveCoefficients.A (weight l) Z))
      (shift (WaveCoefficients.B (weight l) Z)) μ r K) :
    Summable (fun n : ℕ => r^(n+2) * WaveCoefficients.B (weight l) Z (n+2)) ∧
    (∑' n : ℕ, r^(n+2) * WaveCoefficients.B (weight l) Z (n+2)) ≤ K * r^2 ∧
    Summable (fun n : ℕ => r^(n+3) * WaveCoefficients.A (weight l) Z (n+3)) ∧
    (∑' n : ℕ, r^(n+3) * WaveCoefficients.A (weight l) Z (n+3)) ≤ K * (μ^2)⁻¹ * r^3 := by
  apply exact_indices h
  change WaveCoefficients.A (weight l) Z 2 = 0
  unfold WaveCoefficients.A mass
  apply sum_eq_zero
  intro k hk
  rw [hz.no_quadratic_fundamental (WaveSpectrum.invertible_tail F ha h1 hb (m+1))
    (WaveKernel.adds F he ha h1 l hl (m+1) (by omega)) (mem_filter.mp hk).2,norm_zero,mul_zero]

variable (F ha h1)

/-- Uniform in the wave number and growth rate once the bounds of
Lemma 3.17 have been fixed. The result applies to any normalized
symmetric eigenfunction and any formal solution with that seed. -/
theorem common (hH : 0 ≤ H) (hC : 0 ≤ C) (hM : ∀ m, 0 ≤ M m) :
    let D := scale F ha h1 H C M hH hC hM
    radius D ∈ Set.Ioc 0 1 ∧
    ∀ m, ∃ K : ℝ, 0 ≤ K ∧
      ∀ {l μ r : ℝ} {e : Space F 0} {he : F.ε ≤ 1/10} {hl : 0 ≤ l}
        {v : Space F (m+1)} {Z : Coeff (Space F (m+1))},
        Bounds F ha h1 l μ C M → 0 < l → l ≤ H → WaveSpectrum.Leading F ha h1 l μ e →
        WavePhase.Symmetric F e → coord (both F) (m+1) 0 v = coord (both F) 0 0 e →
        Formal l (WaveSpectrum.family F ha h1 (m+1) l μ)
          (forms F he ha h1 l hl (m+1) (by omega))
          (seed v (GraphNegative.jet (both F) (m+1) v)) Z →
        μ ∈ Set.Ioc 0 1 → r ∈ Set.Icc 0 (radius D * μ) →
        Bound (shift (WaveCoefficients.A (weight l) Z))
          (shift (WaveCoefficients.B (weight l) Z)) μ r K := by
  obtain ⟨hr,hu⟩ := uniform (prices F ha h1 H C M hH hC hM)
  refine ⟨hr,fun m => ?_⟩
  obtain ⟨K,hK,h⟩ := hu m
  refine ⟨K,hK,?_⟩
  intro l μ r e he hl v Z hb hp hh hE hs hv hz hμ hr'
  obtain ⟨s⟩ := series F he ha h1 hl hb hp hE hs
  rw [← s.same hb hv hz]
  exact h (s.rows hb hh) hμ hr'

open Filter
open scoped Topology

/-- The uniform constants apply simultaneously at every jet level
to one series throughout the physical left neighborhood. -/
theorem physical :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Front, F.ε ≤ ε → ∀ h : CriticalBand.Thin α F,
      let H := CriticalWindow.critical ha h1 h 0
      ∃ he : F.ε ≤ 1/10, ∃ C : ℝ, ∃ M : ℕ → ℝ, ∃ D : ℝ, ∃ K : ℕ → ℝ,
        WaveTame.threshold F ha h1 H M ≤ D ∧ radius D ∈ Set.Ioc 0 1 ∧ (∀ m, 0 ≤ K m) ∧
        ∀ᶠ l in 𝓝[<] H,
          let μ := WaveSpectrum.rate F ha h1 l
          l ∈ Set.Ico (3/4*H) H ∧ μ ∈ Set.Ioc (0:ℝ) 1 ∧ Bounds F ha h1 l μ C M ∧
          ∃ hl : 0 < l, ∃ e, WavePhase.Symmetric F e ∧
            ∃ s : Series F he ha h1 l μ hl.le e, ∀ m r, r ∈ Set.Icc 0 (radius D * μ) →
              Bound (shift (s.A m)) (shift (s.B m)) μ r (K m) := by
  obtain ⟨ε,hε,hs⟩ := WavePhase.physical_modes ha h1
  refine ⟨min ε (1/10), by positivity, ?_⟩
  intro F hf h H
  obtain ⟨hε',he⟩ := le_min_iff.mp hf
  obtain ⟨C,M,hu⟩ := hs F hε' h
  obtain ⟨_,_,_,_,hb⟩ := hu.exists
  have hH : 0 < H := (CriticalWindow.critical_spec ha h1 h le_rfl).pos
  have hM := fun m => (hb.pos_m m).le
  obtain ⟨hR,hK⟩ := common F ha h1 hH.le hb.pos.le hM
  choose K hk hk' using hK
  refine ⟨he,C,M,scale F ha h1 H C M hH.le hb.pos.le hM,K,
    threshold F ha h1 hH.le hb.pos.le hM,hR,hk,?_⟩
  filter_upwards [hu] with l hl
  obtain ⟨hl',hm,⟨e,hg,hsym⟩,hb'⟩ := hl
  have hp : 0 < l := (show 0 < 3/4*H by positivity).trans_le hl'.1
  obtain ⟨s⟩ := series F he ha h1 hp.le hb' hp hg hsym
  refine ⟨hl',hm,hb',hp,e,hsym,s,?_⟩
  intro m r hr
  exact hk' m (he := he) (hl := hp.le) hb' hp hl'.2.le hg hsym (s.lift m) (s.formal m) hm hr

end Physical
end Gsqg.WaveHigh
