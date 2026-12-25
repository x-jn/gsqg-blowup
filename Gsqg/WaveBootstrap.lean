module

public import Gsqg.WaveConvolution
public import Gsqg.WaveRadius
public import Gsqg.WaveProjected

@[expose] public section

/-!
# First-order wave majorants (Proposition 3.18, Steps 2 and 3)

The resolvent and tame inequalities are applied at each degree. Here we
pass from these coefficientwise inequalities to the finite sums of
(nl:claim) and the absolute sums of (nl:N6b). In particular no product of
two infinite series is needed to bootstrap their convergence.
-/

noncomputable section
namespace Gsqg.WaveBootstrap

open Finset WaveConvolution WaveRadius

/-- In the coefficient recurrence indices are actual degrees, whereas
`WaveRadius.trunc` starts with index zero for the second degree. -/
def shift (X : ℕ → ℝ) (n : ℕ) := X (n+2)

/-- Degrees one through N+1. -/
def full (X : ℕ → ℝ) (r : ℝ) (N : ℕ) :=
  X 1 * r + trunc (shift X) r N

/-- All terms of arity at least d in the first-order tame majorant. -/
def fan (X : ℕ → ℝ) (d n : ℕ) :=
  ∑ i ∈ Icc d n, (i:ℝ)^2 * 8^i * ∑ ν ∈ parts n i, ∏ j, X (ν j).val

/-- The two orientations of the mixed quadratic term. For X = A + B
this overestimates the B,B term by a factor two, and includes no A,A. -/
def cross (X B : ℕ → ℝ) (n : ℕ) :=
  ∑ ν ∈ parts n 2, (X (ν 0).val * B (ν 1).val + B (ν 0).val * X (ν 1).val)

/-- A uniform lower bound on the constant D required for both recursions. -/
def cost (K : ℝ) := max (K * arityCost 2 2) (max (K * 2) (K * arityCost 2 3))

section Scalar

variable {A B X Y : ℕ → ℝ} {μ K r D : ℝ} {N d : ℕ}

theorem full_nonneg (hX : ∀ n, 0 ≤ X n) (hr : 0 ≤ r) (N : ℕ) :
    0 ≤ full X r N :=
  add_nonneg (mul_nonneg (hX 1) hr) (trunc_nonneg (fun n => hX (n+2)) hr N)

theorem full_eq_total (A : ℕ → ℝ) (hB : B 1 = 0) (r : ℝ) (N : ℕ) :
    full (A+B) r N = total (A 1) (shift A) (shift B) r N := by
  change (A 1 + B 1) * r + trunc (fun n => shift A n + shift B n) r N = _
  rw [hB, add_zero, trunc_add, ← add_assoc]
  rfl

/-- Sum an inequality over the output degrees, keeping its constant
independent of the truncation. -/
theorem sum_le (hr : 0 ≤ r) (h : ∀ n, 2 ≤ n → X n ≤ K * Y n) (N : ℕ) :
    trunc (shift X) r N ≤ K * trunc (shift Y) r N := by
  unfold trunc shift
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro n _
  exact (mul_le_mul_of_nonneg_left (h (n+2) (Nat.le_add_left _ _))
    (pow_nonneg hr _)).trans_eq (mul_left_comm _ _ _)

/-- The same threshold 1/32 works for both the quadratic and cubic tails. -/
theorem sum_fan (hX : ∀ n, 0 ≤ X n) (hr : 0 ≤ r) (hd : 2 ≤ d)
    (hs : full X r N ≤ 1/32) :
    trunc (shift (fan X d)) r (N+1) ≤ arityCost 2 d * full X r N ^ d := by
  refine le_trans ?_ (arity 2 d (N+2) (full_nonneg hX hr N) hs)
  simpa only [Nat.add_sub_cancel, full, trunc, shift, fan] using
    weighted X hX hr (N+1) 2 d hd

/-- The mixed term in (nl:P1Q) has at least one input of degree ≥ 2
when B has no linear coefficient. -/
theorem sum_cross (hX : ∀ n, 0 ≤ X n) (hB : ∀ n, 0 ≤ B n)
    (hB1 : B 1 = 0) (hr : 0 ≤ r) (N : ℕ) :
    trunc (shift (cross X B)) r (N+1) ≤ 2 * (full X r N * trunc (shift B) r N) := by
  have h := add_le_add (mixed X B hX hB hr (N+1)) (mixed B X hB hX hr (N+1))
  simp only [Nat.add_sub_cancel, hB1, zero_mul, zero_add] at h
  rw [two_mul, mul_comm (full X r N) (trunc (shift B) r N)]
  conv_rhs => lhs; rw [mul_comm]
  simpa only [trunc, shift, cross, full, Finset.sum_add_distrib, mul_add] using h

/-- The projected quadratic and higher arities in (nl:P1Q), before
absorbing their constants. Applies to either the source or the solution. -/
theorem sum_projected (hX : ∀ n, 0 ≤ X n) (hB : ∀ n, 0 ≤ B n)
    (hB1 : B 1 = 0) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hs : full X r N ≤ 1/32)
    (h : ∀ n, 2 ≤ n → Y n ≤ K * (cross X B n + fan X 3 n)) :
    trunc (shift Y) r (N+1) ≤ K * (2 * (full X r N * trunc (shift B) r N) +
      arityCost 2 3 * full X r N ^ 3) := by
  have ht := sum_le (Y := fun n => cross X B n + fan X 3 n) hr h (N+1)
  change trunc (shift Y) r (N+1) ≤ K *
    trunc (fun n => shift (cross X B) n + shift (fan X 3) n) r (N+1) at ht
  rw [trunc_add] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    (add_le_add (sum_cross hX hB hB1 hr N) (sum_fan hX hr (by norm_num : 2 ≤ 3) hs)) hK)

/-- Uniform finite estimates in (nl:claim). Only the inequalities at
individual degrees are hypotheses. No smallness of the infinite sums is
assumed. -/
theorem low (hA : ∀ n, 0 ≤ A n) (hB : ∀ n, 0 ≤ B n)
    (hB1 : B 1 = 0) (hA1 : A 1 ∈ Set.Icc 1 D)
    (hK : 0 ≤ K) (hD : cost K ≤ D) (hr : 0 ≤ r)
    (hout : ∀ n, 2 ≤ n → B n ≤ K * fan (A+B) 2 n)
    (hres : ∀ n, 2 ≤ n → A n ≤ K * (μ^2)⁻¹ * (cross (A+B) B n + fan (A+B) 3 n)) :
    Low (A 1) μ r D (shift A) (shift B) := by
  have hX (n : ℕ) : 0 ≤ (A+B) n := add_nonneg (hA n) (hB n)
  obtain ⟨h2,h23⟩ := max_le_iff.mp hD
  obtain ⟨hm,h3⟩ := max_le_iff.mp h23
  refine ⟨hA1, fun n => hA (n+2), fun n => hB (n+2), ?_, ?_⟩
  · intro N hs
    rw [← full_eq_total A hB1] at hs ⊢
    refine (sum_le hr hout (N+1)).trans ?_
    exact (mul_le_mul_of_nonneg_left (sum_fan hX hr (le_refl 2) hs) hK).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
  · intro N hs
    rw [← full_eq_total A hB1] at hs ⊢
    have hx := full_nonneg hX hr N
    have hb : 0 ≤ trunc (shift B) r N := trunc_nonneg (fun n => hB (n+2)) hr N
    refine (sum_projected hX hB hB1 (by positivity : 0 ≤ K * (μ^2)⁻¹) hr hs hres).trans ?_
    let x := full (A+B) r N
    let b := trunc (shift B) r N
    calc
      _ = K * 2 * (μ^2)⁻¹ * (x*b) + K * arityCost 2 3 * (μ^2)⁻¹ * x^3 := by
        unfold x b
        ring
      _ ≤ D * (μ^2)⁻¹ * (x*b) + D * (μ^2)⁻¹ * x^3 :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hm (by positivity)) (mul_nonneg hx hb))
          (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h3 (by positivity)) (pow_nonneg hx _))
      _ = _ := (mul_add _ _ _).symm

/-- The resonant series starts at degree three, already at the level of
the majorants. This only uses B₁ = 0 and the projected recurrence. -/
theorem second_eq_zero (hA : 0 ≤ A 2) (hB1 : B 1 = 0)
    (hres : A 2 ≤ K * (μ^2)⁻¹ * (cross X B 2 + fan X 3 2)) :
    A 2 = 0 := by
  have hc : cross X B 2 = 0 := by
    apply Finset.sum_eq_zero
    intro ν hν
    have hn (j : Fin 2) : (ν j).val = 1 := by
      have h := (mem_parts.mp hν).1 j
      omega
    simp [hn, hB1]
  have hf : fan X 3 2 = 0 := by simp [fan]
  exact le_antisymm (by simpa [hc, hf] using hres) hA

/-- The degree ranges and absolute sums of (nl:N6b) at m = 1, together
with the norm estimate in part (c). -/
theorem converges (h : Low (A 1) μ r D (shift A) (shift B)) (hB1 : B 1 = 0)
    (hA2 : A 2 = 0) (hμ : μ ∈ Set.Ioc 0 1) (hr : r ∈ Set.Icc 0 (radius D * μ)) :
    Summable (fun n : ℕ => r^(n+2) * B (n+2)) ∧
    (∑' n : ℕ, r^(n+2) * B (n+2)) ≤ lowCost D * r^2 ∧
    Summable (fun n : ℕ => r^(n+3) * A (n+3)) ∧
    (∑' n : ℕ, r^(n+3) * A (n+3)) ≤ lowCost D * (μ^2)⁻¹ * r^3 ∧
    Summable (fun n : ℕ => r^(n+1) * (A+B) (n+1)) ∧
    (∑' n : ℕ, r^(n+1) * (A+B) (n+1)) ≤ 1/32 := by
  obtain ⟨hb, ht, hs⟩ := h.converges hμ hr
  have hsum : Summable (fun n : ℕ => r^(n+1) * (A+B) (n+1)) := by
    rw [← summable_nat_add_iff 1]
    simp only [Pi.add_apply, mul_add]
    exact hb.resonant.1.add hb.outer.1
  refine ⟨hb.outer.1, hb.outer.2, (summable_nat_add_iff 1).mpr hb.resonant.1,
    ?_, hsum, ?_⟩
  · have hzero : shift A 0 = 0 := hA2
    have hh := hb.resonant.2
    rw [hb.resonant.1.tsum_eq_zero_add, hzero, mul_zero, zero_add] at hh
    exact hh
  · rw [hsum.tsum_eq_zero_add]
    simp only [Nat.zero_add, pow_one, Pi.add_apply, hB1, add_zero, mul_add]
    change r * A 1 + (∑' n : ℕ, (r^(n+2) * shift A n + r^(n+2) * shift B n)) ≤ _
    rw [hb.resonant.1.tsum_add hb.outer.1, ← add_assoc, mul_comm r]
    exact ht.trans hs

end Scalar

section Sources

open WaveCoefficients

variable {E : Type*} [NormedAddCommGroup E]
  {w : ℤ → ℝ} {T : Forms E} {Z : Coeff E} {C K r : ℝ} {N : ℕ}

/-- Sum over degrees 2 through N+2. Each input to the source is a
coefficient of degree at most N+1, as in WaveRadius.Estimates. -/
def sourceNorm (w : ℤ → ℝ) (T : Forms E) (Z : Coeff E) (p : ℕ → Finset ℤ)
    (r : ℝ) (N : ℕ) :=
  trunc (shift (fun n => mass w (p n) (Q T Z n))) r (N+1)

theorem full_X (w : ℤ → ℝ) (Z : Coeff E) (hb : B w Z 1 = 0) (r : ℝ) (N : ℕ) :
    full (X w Z) r N = total (A w Z 1) (shift (A w Z)) (shift (B w Z)) r N := by
  have hx : X w Z = A w Z + B w Z := funext fun n => split_mass _ _ n
  rw [hx, full_eq_total _ hb]

/-- The full source estimate at the lowest regularity, with a constant
depending only on the tame bound and the universal arity sum. -/
theorem source_quad (hs : ∀ n, Function.support (Z n) ⊆ ↑(window n))
    (hT : Tame w C T) (hC : 0 ≤ C) (hw : ∀ k, 0 ≤ w k) (hr : 0 ≤ r)
    (hsmall : full (X w Z) r N ≤ 1/32) :
    sourceNorm w T Z window r N ≤
      C * (2^2 * 8^2) * arityCost 2 2 * full (X w Z) r N ^ 2 := by
  have hx : ∀ n, 0 ≤ X w Z n := fun n => mass_nonneg hw (window n) _
  have hrow (n : ℕ) (_hn : 2 ≤ n) :
      mass w (window n) (Q T Z n) ≤ C * (2^2 * 8^2) * fan (X w Z) 2 n :=
    (massQ hw T Z (window n) n).trans (all_bound hw hT hC hs _ le_rfl n)
  refine (sum_le (X := fun n => mass w (window n) (Q T Z n))
    (Y := fan (X w Z) 2) hr hrow (N+1)).trans ?_
  rw [mul_assoc (C * _)]
  exact mul_le_mul_of_nonneg_left (sum_fan hx hr le_rfl hsmall) (by positivity)

/-- Cubic gain for the fundamental modes of the source. K controls the
full linear norm and the quadratic tail away from the first harmonics. -/
theorem source_cubic (hs : ∀ n, Function.support (Z n) ⊆ ↑(window n))
    (hD : AddsModes T) (hT : Tame w C T) (hC : 0 ≤ C) (hw : ∀ k, 0 ≤ w k)
    (hB1 : B w Z 1 = 0) (hr : 0 ≤ r) (hsmall : full (X w Z) r N ≤ 1/32)
    (hX : full (X w Z) r N ≤ K*r) (hB : trunc (shift (B w Z)) r N ≤ K*r^2) :
    sourceNorm w T Z pOne r N ≤
      C * (2^2 * 8^2) * (2 * K^2 + arityCost 2 3 * K^3) * r^3 := by
  have hx : ∀ n, 0 ≤ X w Z n := fun n => mass_nonneg hw (window n) _
  have hb : ∀ n, 0 ≤ B w Z n := fun n => mass_nonneg hw (pRest n) _
  have hn := full_nonneg hx hr N
  have ht : 0 ≤ trunc (shift (B w Z)) r N := trunc_nonneg (fun n => hb (n+2)) hr N
  have h23 := arityCost_nonneg 2 3
  refine (sum_projected (Y := fun n => mass w (pOne n) (Q T Z n)) hx hb hB1
    (by positivity : 0 ≤ C * (2^2 * 8^2)) hr hsmall (fun _ h => first_bound hD hT hC hw hs h)).trans ?_
  calc
    _ ≤ C * (2^2 * 8^2) * (2 * (K*r * (K*r^2)) + arityCost 2 3 * (K*r)^3) := by
      have hKr := hn.trans hX
      gcongr
    _ = _ := by ring

/-- Absolute sum over degree, arity and ordered composition separately.
Keeping the triangle inequality outside each multilinear summand allows
the rearrangement by degree in Proposition 3.18(c), also at the endpoint. -/
theorem source_absolute (hs : ∀ n, Function.support (Z n) ⊆ ↑(window n))
    (hT : Tame w C T) (hC : 0 ≤ C) (hw : ∀ k, 0 ≤ w k) (hr : 0 ≤ r)
    (hsize : ∀ N, full (X w Z) r N ≤ K) (hsmall : K ≤ 1/32) :
    Summable (fun n : ℕ => r^(n+2) *
      ∑ i ∈ Icc 2 (n+2), allTerms w T Z (window (n+2)) (n+2) i) ∧
    (∑' n : ℕ, r^(n+2) *
      ∑ i ∈ Icc 2 (n+2), allTerms w T Z (window (n+2)) (n+2) i) ≤
      C * (2^2 * 8^2) * arityCost 2 2 * K^2 := by
  let Y (n : ℕ) := ∑ i ∈ Icc 2 n, allTerms w T Z (window n) n i
  have hy (n : ℕ) : 0 ≤ Y n := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mass_nonneg hw _ _
  have hx : ∀ n, 0 ≤ X w Z n := fun n => mass_nonneg hw (window n) _
  have hrow (n : ℕ) (_hn : 2 ≤ n) :
      Y n ≤ C * (2^2 * 8^2) * fan (X w Z) 2 n :=
    all_bound hw hT hC hs _ le_rfl n
  have h22 := arityCost_nonneg 2 2
  refine series_of_trunc (A := shift Y) hr (fun n => hy (n+2)) ?_
  intro N
  cases N with
  | zero =>
    rw [trunc_zero]
    positivity
  | succ N =>
    refine (sum_le hr hrow (N+1)).trans ?_
    rw [mul_assoc (C * _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sum_fan hx hr le_rfl ((hsize N).trans hsmall)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (full_nonneg hx hr N) (hsize N) 2) h22)

theorem source_summable (hs : ∀ n, Function.support (Z n) ⊆ ↑(window n))
    (hT : Tame w C T) (hC : 0 ≤ C) (hw : ∀ k, 0 ≤ w k) (hr : 0 ≤ r)
    (hsize : ∀ N, full (X w Z) r N ≤ K) (hsmall : K ≤ 1/32) :
    Summable (fun n : ℕ => r^n * mass w (window n) (Q T Z n)) := by
  rw [← summable_nat_add_iff 2]
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hr _) (mass_nonneg hw _ _))
    ?_ (source_absolute hs hT hC hw hr hsize hsmall).1
  intro n
  exact mul_le_mul_of_nonneg_left (massQ hw T Z _ _) (pow_nonneg hr _)

end Sources

section Projected

open WaveCoefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  {e ebar : E} {freq R C F M μ r D : ℝ} {S : Pencil E} {T : Forms E} {Z : Coeff E}

/-- Horizontal weight of the wave norm at order (1,1) and radius zero. -/
def weight (freq : ℝ) (k : ℤ) := 1 + freq * |(k : ℝ)|

theorem weight_nonneg (hf : 0 ≤ freq) (k : ℤ) : 0 ≤ weight freq k := by
  unfold weight
  positivity

/-- The normalization and the uniform first-order eigenfunction bound
give constants independent of μ and of the particular λ_f ≤ F. -/
theorem seed_bound (h : Formal freq S T (seed e ebar) Z) (hf : freq ∈ Set.Icc 0 F)
    (hp : ‖e‖ ∈ Set.Icc 1 M) (hm : ‖ebar‖ ≤ M) :
    A (weight freq) Z 1 ∈ Set.Icc 1 (2 * (1+F) * M) := by
  have h1 : 1 ≤ weight freq 1 := le_add_of_nonneg_right (mul_nonneg hf.1 (abs_nonneg _))
  have hm' := weight_nonneg hf.1 (-1)
  have ha := h.first_range h1 hm' hp.1 hp.2 hm
  refine ⟨ha.1, ha.2.trans (mul_le_mul_of_nonneg_right ?_ ((norm_nonneg e).trans hp.2))⟩
  simp only [weight, Int.cast_one, Int.cast_neg, abs_neg, abs_one, mul_one]
  linarith [hf.2]

/-- First-order bootstrap, starting from the formal solution with the
two prescribed seed modes and the degree-independent estimates on its
multilinear forms and resolvent. D may also absorb higher-order leading
constants, but it does not depend on μ. -/
theorem projected_low (h : Formal freq S T (seed e ebar) Z)
    (hi : InvertibleTail S) (he : Estimate freq μ R S)
    (hD : AddsModes T) (hT : Tame (weight freq) C T)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hf : freq ∈ Set.Icc 0 F)
    (hp : ‖e‖ ∈ Set.Icc 1 M) (hm : ‖ebar‖ ≤ M)
    (hd : max (2 * (1+F) * M) (cost (R * (C * (2^2 * 8^2)))) ≤ D) (hr : 0 ≤ r) :
    Low (A (weight freq) Z 1) μ r D
      (shift (A (weight freq) Z)) (shift (B (weight freq) Z)) ∧
    B (weight freq) Z 1 = 0 ∧ A (weight freq) Z 2 = 0 := by
  obtain ⟨ha,hb,hb1,hout,hres⟩ :=
    h.projected hi he hD hT hC hR (weight_nonneg hf.1)
  obtain ⟨hle,hcost⟩ := max_le_iff.mp hd
  have hs := seed_bound h hf hp hm
  refine ⟨low ha hb hb1 ⟨hs.1,hs.2.trans hle⟩ (by positivity) hcost hr hout hres, hb1, ?_⟩
  exact second_eq_zero (X := A (weight freq) Z + B (weight freq) Z)
    (μ := μ) (K := R * (C * (2^2 * 8^2))) (ha 2) hb1 (hres 2 le_rfl)

/-- (nl:N6b) and the smallness bound in (c), with genuine coefficient
rows, the physical weight, and separate starting degrees for P₁ and P₂. -/
theorem projected_converges (h : Formal freq S T (seed e ebar) Z)
    (hi : InvertibleTail S) (he : Estimate freq μ R S)
    (hD : AddsModes T) (hT : Tame (weight freq) C T)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hf : freq ∈ Set.Icc 0 F)
    (hp : ‖e‖ ∈ Set.Icc 1 M) (hm : ‖ebar‖ ≤ M)
    (hd : max (2 * (1+F) * M) (cost (R * (C * (2^2 * 8^2)))) ≤ D)
    (hμ : μ ∈ Set.Ioc 0 1) (hr : r ∈ Set.Icc 0 (radius D * μ)) :
    Summable (fun n : ℕ => r^(n+2) * B (weight freq) Z (n+2)) ∧
    (∑' n : ℕ, r^(n+2) * B (weight freq) Z (n+2)) ≤ lowCost D * r^2 ∧
    Summable (fun n : ℕ => r^(n+3) * A (weight freq) Z (n+3)) ∧
    (∑' n : ℕ, r^(n+3) * A (weight freq) Z (n+3)) ≤ lowCost D * (μ^2)⁻¹ * r^3 ∧
    Summable (fun n : ℕ => r^(n+1) * X (weight freq) Z (n+1)) ∧
    (∑' n : ℕ, r^(n+1) * X (weight freq) Z (n+1)) ≤ 1/32 := by
  obtain ⟨hl,hb,ha⟩ := projected_low h hi he hD hT hC hR hf hp hm hd hr.1
  have hx : X (weight freq) Z = A (weight freq) Z + B (weight freq) Z :=
    funext fun n => split_mass _ _ n
  rw [hx]
  exact converges hl hb ha hμ hr

end Projected

section Endpoint
open WaveCoefficients
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  {freq σ L C r : ℝ} {S : Pencil E} {T : Forms E} {Z : Coeff E} {a : ℤ → E}

/-- Resolve the n h factor by the equation, avoiding any loss of radius
at the endpoint. The linear bound concerns the linearized operator
n h I − S(n,k), uniformly in degree. -/
theorem derivative_row (h : Formal freq S T a Z) (hf : 0 ≤ freq) (hσ : 0 ≤ σ)
    (hlin : ∀ n : ℕ, 1 ≤ n → ∀ k, k ≠ 0 → ∀ u : E,
      ‖((n:ℝ) * σ) • u - S n k u‖ ≤ L * (weight freq k * ‖u‖))
    (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ) * σ * mass (fun _ => 1) (window n) (Z n) ≤
      L * X (weight freq) Z n + mass (weight freq) (window n) (Q T Z n) := by
  unfold X mass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [one_mul]
  by_cases hk : k = 0
  · subst k
    simp only [h.mean, norm_zero, mul_zero, zero_add]
    exact mul_nonneg (weight_nonneg hf _) (norm_nonneg _)
  have ht := (norm_sub_norm_le (((n:ℝ) * σ) • Z n k) (S n k (Z n k))).trans
    (hlin n hn k hk (Z n k))
  rw [h.equation n hn k hk, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ) * σ)] at ht
  have hk' : ‖factor freq k‖ ≤ weight freq k := by
    rw [factor, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hf]
    exact le_add_of_nonneg_left zero_le_one
  exact (sub_le_iff_le_add.mp ht).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk' (norm_nonneg _)))

/-- Uniform derivative majorant on [0,r] for any positive admissible
endpoint, including the critical radius. -/
theorem derivative_summable (h : Formal freq S T a Z) (hf : 0 ≤ freq) (hσ : 0 < σ)
    (hlin : ∀ n : ℕ, 1 ≤ n → ∀ k, k ≠ 0 → ∀ u : E,
      ‖((n:ℝ) * σ) • u - S n k u‖ ≤ L * (weight freq k * ‖u‖))
    (hs : ∀ n, Function.support (Z n) ⊆ ↑(window n))
    (hT : Tame (weight freq) C T) (hC : 0 ≤ C) (hr : 0 < r)
    (hsize : ∀ N, full (X (weight freq) Z) r N ≤ 1/32) :
    Summable (fun n : ℕ => (n+1:ℝ) * r^n * mass (fun _ => 1) (window (n+1)) (Z (n+1))) := by
  have hw := weight_nonneg hf
  have hX : ∀ n, 0 ≤ X (weight freq) Z n := fun n => mass_nonneg hw (window n) _
  have hx : Summable (fun n : ℕ => r^n * X (weight freq) Z n) := by
    rw [← summable_nat_add_iff 2]
    exact (series_of_trunc (A := shift (X (weight freq) Z)) hr.le
      (fun n => hX (n+2)) (fun N =>
        (le_add_of_nonneg_left (mul_nonneg (hX 1) hr.le)).trans (hsize N))).1
  have hq := source_summable hs hT hC hw hr.le hsize le_rfl
  have hg := (summable_nat_add_iff 1).mpr ((hx.mul_left L).add hq)
  have hu : Summable (fun n : ℕ =>
      r^(n+1) * (((n+1:ℕ):ℝ) * σ * mass (fun _ => 1) (window (n+1)) (Z (n+1)))) := by
    apply Summable.of_nonneg_of_le _ _ hg
    · intro n
      exact mul_nonneg (pow_nonneg hr.le _)
        (mul_nonneg (by positivity) (mass_nonneg (fun _ => zero_le_one) _ _))
    · intro n
      refine (mul_le_mul_of_nonneg_left (derivative_row h hf hσ.le hlin (n+1)
        (Nat.succ_pos _)) (pow_nonneg hr.le _)).trans_eq ?_
      simp only [mul_add, mul_left_comm (r^(n+1)) L]
  refine (hu.mul_left (r * σ)⁻¹).congr ?_
  intro n
  simp only [Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

/-- Endpoint derivative estimate for the same projected solution and
the same radius as in (nl:N6b), now with the entire Fourier sum. -/
theorem projected_derivative {e ebar : E} {R F M μ D : ℝ}
    (h : Formal freq S T (seed e ebar) Z)
    (hi : InvertibleTail S) (he : Estimate freq μ R S)
    (hD : AddsModes T) (hT : Tame (weight freq) C T)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hf : freq ∈ Set.Icc 0 F)
    (hp : ‖e‖ ∈ Set.Icc 1 M) (hm : ‖ebar‖ ≤ M)
    (hd : max (2 * (1+F) * M) (cost (R * (C * (2^2 * 8^2)))) ≤ D)
    (hμ : μ ∈ Set.Ioc 0 1) (hr : r ∈ Set.Ioc 0 (radius D * μ)) (hσ : 0 < σ)
    (hlin : ∀ n : ℕ, 1 ≤ n → ∀ k, k ≠ 0 → ∀ u : E,
      ‖((n:ℝ) * σ) • u - S n k u‖ ≤ L * (weight freq k * ‖u‖)) :
    Summable (fun n : ℕ => (n+1:ℝ) * r^n * ∑' k : ℤ, ‖Z (n+1) k‖) := by
  obtain ⟨hl,hb,_⟩ := projected_low h hi he hD hT hC hR hf hp hm hd hr.1.le
  have hsmall := small (zero_le_one.trans (hl.first.1.trans hl.first.2)) hμ
    (show r ∈ Set.Icc 0 (radius D * μ) from ⟨hr.1.le,hr.2⟩)
  have hs (n : ℕ) : Function.support (Z n) ⊆ ↑(window n) := by
    intro k hk
    exact Finset.mem_Icc.mpr (abs_le.mp (h.frequency hi hD n k hk).2.1)
  have ht (N : ℕ) : full (X (weight freq) Z) r N ≤ 1/32 := by
    rw [full_X _ _ hb]
    exact (hl.size hsmall N).2
  apply (derivative_summable h hf.1 hσ hlin hs hT hC hr.1 ht).congr
  intro n
  have hw := h.row_eq hi hD (fun _ => 1) (n+1)
  rw [← split_mass] at hw
  simp only [one_mul] at hw
  exact congrArg ((n+1:ℝ) * r^n * ·) hw.symm

end Endpoint

end Gsqg.WaveBootstrap
