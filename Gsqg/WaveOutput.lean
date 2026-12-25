module

public import Gsqg.WaveSummation

@[expose] public section

/-!
# Summing the nonlinear wave over all outputs

For (nl:wave) the output frequency is determined by the ordered tuple
of input frequencies. The following estimates keep its full weight
before performing any of the degree, arity or frequency summations.
-/

noncomputable section
namespace Gsqg.WaveOutput

open Finset Filter WaveCoefficients WaveBootstrap WaveSummation

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Atoms E} {w : ℤ → ℝ} {C r : ℝ} {Z : Coeff E} {i : ℕ}

theorem weighted_entry_bound (hw : ∀ k, 1 ≤ w k) (hb : AtomBound w C M)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (Z : Coeff E) (k : ℤ) (p : Pair i) :
    w k * ‖entry M Z r k ⟨i,p⟩‖ ≤ C * ((i:ℝ)^2 * 8^i) * ∏ j, joint w Z r (p.1 j,p.2 j) := by
  unfold entry
  split
  · rename_i h
    have hh := hb.estimate i h.1 p.2 (fun j => Z (p.1 j) (p.2 j))
    rw [Finset.prod_mul_distrib] at hh
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr _)]
    simp only [degree, joint, Finset.prod_mul_distrib, prod_pow_eq_pow_sum]
    have hk : ∑ j, p.2 j = k := h.2
    rw [mul_left_comm (C * _), mul_left_comm (w k), ← hk]
    exact mul_le_mul_of_nonneg_left hh (pow_nonneg hr _)
  · rw [norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => joint_nonneg Z hw hr _)

/-- Absolute convergence over arity, all input degrees and all input
frequencies. The radius restriction includes equality. -/
theorem chosen_output (hw : ∀ k, 1 ≤ w k) (hb : AtomBound w C M)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hs : Summable (joint w Z r))
    (hsmall : (∑' p, joint w Z r p) ≤ 1/32) (k : Index → ℤ) :
    Summable (fun p => w (k p) * ‖entry M Z r (k p) p‖) := by
  have hg := joint_nonneg Z hw hr
  let x := ∑' p, joint w Z r p
  have hx : 0 ≤ x := tsum_nonneg hg
  have hgeom : Summable (fun i : ℕ => C * ((i:ℝ)^2 * 8^i) * x^i) := by
    have h : ‖8*x‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      change x ≤ 1/32 at hsmall
      linarith
    refine ((summable_pow_mul_geometric_of_norm_lt_one 2 h).mul_left C).congr ?_
    intro i
    rw [mul_pow]
    ring
  have hu (i : ℕ) (s : Finset (Pair i)) :
      ∑ p ∈ s, w (k ⟨i,p⟩) * ‖entry M Z r (k ⟨i,p⟩) ⟨i,p⟩‖ ≤ C * ((i:ℝ)^2 * 8^i) * x^i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (finite_product hg hs s) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun p _ => weighted_entry_bound hw hb hC hr Z (k ⟨i,p⟩) p
  have hn (p : Index) := mul_nonneg (zero_le_one.trans (hw (k p))) (norm_nonneg (entry M Z r (k p) p))
  apply (summable_sigma_of_nonneg hn).mpr
  exact ⟨fun i => summable_of_sum_le (fun p => hn ⟨i,p⟩) (hu i),
    Summable.of_nonneg_of_le (fun i => tsum_nonneg fun p => hn ⟨i,p⟩)
      (fun i => Real.tsum_le_of_sum_le (fun p => hn ⟨i,p⟩) (hu i)) hgeom⟩

/-- Each input tuple has a unique possible output. Sum the output
weight before taking any of the other sums. -/
theorem every_output (hw : ∀ k, 1 ≤ w k) (hb : AtomBound w C M)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hs : Summable (joint w Z r))
    (hsmall : (∑' p, joint w Z r p) ≤ 1/32) :
    Summable (fun p : Index × ℤ => w p.2 * ‖entry M Z r p.2 p.1‖) := by
  let b := fun p : Index => ∑ j, p.2.2 j
  have hz (p : Index) (k : ℤ) (hk : k ≠ b p) :
      w k * ‖entry M Z r k p‖ = 0 := by
    have hne : ∑ j, p.2.2 j ≠ k := Ne.symm hk
    simp [entry,hne]
  apply (summable_prod_of_nonneg (fun p =>
    mul_nonneg (zero_le_one.trans (hw p.2)) (norm_nonneg (entry M Z r p.2 p.1)))).mpr
  constructor
  · intro p
    exact summable_of_ne_finset_zero (s := {b p}) fun k hk =>
      hz p k (by simpa using hk)
  · exact (chosen_output hw hb hC hr hs hsmall b).congr fun p =>
      (tsum_eq_single (b p) (hz p)).symm


/-- One endpoint majorant for each output frequency and arity. -/
def major (w : ℤ → ℝ) (M : Atoms E) (Z : Coeff E) (R : ℝ) (p : ℤ × ℕ) :=
  ∑' t : Pair p.2, w p.1 * ‖entry M Z R p.1 ⟨p.2,t⟩‖

theorem major_sum (hw : ∀ k, 1 ≤ w k)
    (hs : Summable (fun p : Index × ℤ => w p.2 * ‖entry M Z r p.2 p.1‖)) :
    Summable (major w M Z r) := by
  have hf (k : ℤ) : Summable (fun p => w k * ‖entry M Z r k p‖) :=
    hs.prod_symm.prod_factor k
  have hn : 0 ≤ major w M Z r := fun p =>
    tsum_nonneg fun _ => mul_nonneg (zero_le_one.trans (hw p.1)) (norm_nonneg _)
  apply (summable_prod_of_nonneg hn).mpr
  refine ⟨fun k => (hf k).sigma, hs.prod_symm.prod.congr ?_⟩
  intro k
  exact (hf k).tsum_sigma

variable [CompleteSpace E]

def charge (w : ℤ → ℝ) (M : Atoms E) (Z : Coeff E) (p : ℤ × ℕ) (x : ℝ) :=
  w p.1 * ‖expansion M (series Z x) p.1 p.2‖

theorem dominate (hw : ∀ k, 1 ≤ w k)
    (ht : ∀ i, 2 ≤ i → ∀ t : Fin i → ℤ,
      ∃ f : ContinuousMultilinearMap ℝ (fun _ : Fin i => E) E, ∀ u, f u = M i t u)
    (hs : ∀ k, Summable (fun p => ‖entry M Z r k p‖))
    {x : ℝ} (hx : x ∈ Set.Icc 0 r) (hz : ∀ k, Summable (fun n : ℕ => x^n • Z n k))
    (p : ℤ × ℕ) :
    charge w M Z p x ≤ major w M Z r p := by
  have hb := Summable.of_nonneg_of_le
    (fun t => norm_nonneg (entry M Z x p.1 t)) (fun t => entry_mono M Z p.1 t hx) (hs p.1)
  rw [charge, major, expansion_eq ht hz hb.of_norm p.2, tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (hw _))
  exact (norm_tsum_le_tsum_norm (hb.sigma_factor p.2)).trans
    ((hb.sigma_factor p.2).tsum_le_tsum (fun t => entry_mono M Z p.1 ⟨p.2,t⟩ hx)
      ((hs p.1).sigma_factor p.2))

end General

section Physical

open scoped Gsqg.GraphFront
open WaveTame WaveRadius
open WaveResolvent (Space Bounds)
open Weighted (Front)

variable {α l μ C D H R : ℝ} {ha : 0 < α} {h1 : α < 1}
  {F : Front} {he : F.ε ≤ 1/10} {hl : 0 ≤ l} {M : ℕ → ℝ}
  {v : Space F 1} {Z : Coeff (Space F 1)}
  (h : Solution F he ha h1 l μ hl v Z)
  (hb : Bounds F ha h1 l μ C M) (hh : l ≤ H) (hd : threshold F ha h1 H M ≤ D)
  (hμ : μ ∈ Set.Ioc (0:ℝ) 1) (hR : R ∈ Set.Ioc 0 (radius D * μ)) (hp : 0 < l)

include h hb hh hd hμ hR

/-- All frequencies in the actual solution, before applying any triangle
inequalities to the series. The zero output is included. -/
theorem array_all (x : ℝ) (hx : x ∈ Set.Icc 0 R) :
    Summable (fun p : Index × ℤ => weight l p.2 *
      ‖entry (WaveKernel.matrix F he ha h1 l hl 1 le_rfl) Z x p.2 p.1‖) := by
  obtain ⟨hs,hx'⟩ := input h hb hh hd hμ hR x hx
  exact every_output (weight_one hl) (WaveTame.atoms F he ha h1 l hl)
    (WaveTame.constant_nonneg F α) hx.1 hs hx'

include hp

/-- The sum of weighted norms over all arities and signed output modes
converges uniformly throughout the entire closed amplitude interval. -/
theorem uniform_all :
    let c := charge (weight l) (WaveKernel.matrix F he ha h1 l hl 1 le_rfl) Z
    (∀ x ∈ Set.Icc 0 R, Summable (fun p => c p x)) ∧
    TendstoUniformlyOn (fun s : Finset (ℤ × ℕ) => fun x => ∑ p ∈ s, c p x)
      (fun x => ∑' p, c p x) atTop (Set.Icc 0 R) := by
  intro c
  have hmem : R ∈ Set.Icc 0 R := ⟨hR.1.le, le_rfl⟩
  have hu := major_sum (weight_one hl) (array_all h hb hh hd hμ hR R hmem)
  have hle (p : ℤ × ℕ) (x : ℝ) (hx : x ∈ Set.Icc 0 R) :
      ‖c p x‖ ≤ major (weight l) (WaveKernel.matrix F he ha h1 l hl 1 le_rfl) Z R p := by
    have hn : 0 ≤ c p x := mul_nonneg (weight_nonneg hl _) (norm_nonneg _)
    rw [Real.norm_of_nonneg hn]
    exact dominate (weight_one hl) (WaveKernel.multilinear F he ha h1 l hl)
      (fun k => array h hb hh hd hμ hR k R hmem) hx
      (fun k => WaveEndpoint.summable_series h hb hh hd hμ hR hp k x hx) p
  exact ⟨fun x hx => Summable.of_norm_bounded hu (fun p => hle p x hx),
    tendstoUniformlyOn_tsum hu hle⟩

end Physical

end Gsqg.WaveOutput
