module

public import Gsqg.Plane.Core.Basic
public import Gsqg.OldStrips

@[expose] public section

/-!
# Estimates for the sum of the older fields and the background

Each source has its own radius. We sum the costs of its first derivatives
before replacing the radii in the higher derivatives by the smallest one.
The exterior field is analytic on the fixed central disk, so the final
radius is also capped by one.
-/

noncomputable section

open Set Filter Real
open scoped Topology ContDiff
namespace Gsqg.Plane.Recovery.Old
open OldStrips

variable {α γ A C η T t b ρ H : ℝ} {U : ℕ → Point → Point} {a r : ℕ → ℝ}
  {j : ℕ} {V : Velocity} {W : Point → Point}

structure CenterBound (C H ρ : ℝ) (W : Point → Point) : Prop where
  smooth : ContDiff ℝ ∞ W
  zero : W 0 = 0
  spatial : ∀ {x : Point}, ‖x‖ ≤ ρ → ∀ n : ℕ, ‖iteratedFDeriv ℝ (n+1) W x‖ ≤
    analytic C n * H * (ρ^n)⁻¹

theorem CenterBound.estimates (h : CenterBound C H ρ W) {x : Point} (hx : ‖x‖ ≤ ρ) :
    (∀ n : ℕ, ‖iteratedFDeriv ℝ (n+1) W x‖ ≤ analytic C n * H * (ρ^n)⁻¹) ∧
    ‖W x‖ ≤ analytic C 0 * H * ‖x‖ ∧
    ‖fderiv ℝ W x - fderiv ℝ W 0‖ ≤ analytic C 1 * H / ρ * ‖x‖ ∧
    ‖W x - fderiv ℝ W 0 x‖ ≤ analytic C 1 * H / ρ * ‖x‖^2 := by
  have hd (z : Point) (hz : ‖z‖ ≤ ρ) :
      ‖iteratedFDeriv ℝ 2 W z‖ ≤ analytic C 1 * H / ρ := by
    simpa only [pow_one,div_eq_mul_inv] using h.spatial hz 1
  refine ⟨h.spatial hx, linear h.smooth h.zero (fun z hz => ?_) hx,
    derivative_remainder h.smooth rfl hd hx,quadratic h.smooth h.zero rfl hd hx⟩
  simpa only [pow_zero,inv_one,mul_one] using h.spatial hz 0

theorem analytic_mono (hA : 0 ≤ A) (h : A ≤ C) (n : ℕ) :
    analytic A n ≤ analytic C n :=
  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA h _) (by positivity)

private theorem index_bound (i : ℕ) (hi : i ∈ Finset.range (j+1)) : i ≤ j :=
  Nat.le_of_lt_succ (Finset.mem_range.mp hi)

private theorem sum_bound (hA : 0 < A) (hγ : 0 < γ) (hb : 0 < b) (hl : 8 ≤ log b)
    (ha : ∀ i ≤ j, 0 < a i) (hr : ∀ i ≤ j, 0 < r i)
    (hρ : 0 < ρ) (hn : ∀ i ≤ j, ρ ≤ r i)
    (hc : ∀ i ≤ j, a i * (r i) ^ (-α) ≤ 2 * γ ^ (-α) * Scales.H b i)
    (hs : ∀ i ≤ j, ContDiff ℝ ∞ (U i))
    (hd : ∀ i ≤ j, ∀ {x : Point}, ‖x‖ ≤ r i → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ (n+1) (U i) x‖ ≤ analytic A n * r i ^ (-α) * ((r i)^n)⁻¹)
    {x : Point} (hx : ‖x‖ ≤ ρ) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) (∑ i ∈ Finset.range (j+1), a i • U i) x‖ ≤
      analytic A n * (4 * γ ^ (-α)) * Scales.H b j * (ρ^n)⁻¹ := by
  have hp : 0 ≤ analytic A n := by unfold analytic; positivity
  have hsum : ∑ i ∈ Finset.range (j+1), Scales.H b i ≤ 2 * Scales.H b j := by
    simpa only [pow_one] using Scales.sum_H_pow hl hb (k := 1) le_rfl j
  have hs' (i) (hi : i ∈ Finset.range (j+1)) : ContDiff ℝ ∞ (a i • U i) :=
    contDiff_const.smul (hs i (index_bound i hi))
  rw [iteratedFDeriv_sum_apply (fun i hi => ((hs' i hi).of_le (by simp)).contDiffAt)]
  refine (norm_sum_le _ _).trans ?_
  let E := analytic A n * (ρ^n)⁻¹ * (2 * γ ^ (-α))
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), E * Scales.H b i := by
      apply Finset.sum_le_sum
      intro i hi
      have hij := index_bound i hi
      have hri := hr i hij
      have hai := ha i hij
      rw [iteratedFDeriv_const_smul_apply ((hs i hij).of_le (by simp)).contDiffAt,
        norm_smul, Real.norm_of_nonneg hai.le]
      refine (mul_le_mul_of_nonneg_left (hd i hij (hx.trans (hn i hij)) n) hai.le).trans ?_
      have hpow := inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le (hn i hij) n)
      calc
        _ = analytic A n * ((r i)^n)⁻¹ * (a i * (r i) ^ (-α)) := by ring
        _ ≤ analytic A n * (ρ^n)⁻¹ * (2 * γ ^ (-α) * Scales.H b i) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hp) (hc i hij)
            (by positivity) (by positivity)
        _ = _ := by unfold E; ring
    _ ≤ E * (2 * Scales.H b j) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by unfold E; positivity)
    _ = _ := by unfold E; ring

private theorem background_bound (hv : Core.Background C η T V) (ht : t ∈ Icc 0 T)
    (hη : η ≤ 1) (hC : 0 < C) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    {x : Point} (hx : ‖x‖ ≤ ρ) (b : ℝ) (j n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) (V t) x‖ ≤ analytic C n * Scales.H b j * (ρ^n)⁻¹ := by
  have h := hv.analytic t ht (n+1) (by omega) x (hx.trans (hρ'.trans (by norm_num)))
  change _ ≤ analytic C n * η at h
  have hp : 0 ≤ analytic C n := by unfold analytic; positivity
  have hinv : 1 ≤ (ρ^n)⁻¹ := by
    simpa only [inv_one] using
      inv_anti₀ (pow_pos hρ n) (pow_le_one₀ hρ.le hρ' (n := n))
  exact h.trans ((mul_le_mul_of_nonneg_left (hη.trans (Scales.one_le_H b j)) hp).trans
    (le_mul_of_one_le_right (mul_nonneg hp (Scales.H_pos b j).le) hinv))

def combined (α γ A C : ℝ) := max A C * (1 + (4 * γ ^ (-α) + 1))

theorem combined_pos (α : ℝ) (hγ : 0 < γ) (hA : 0 < A) (C : ℝ) :
    0 < combined α γ A C := by
  unfold combined
  have : 0 < max A C := lt_max_of_lt_left hA
  positivity

theorem combine (hA : 0 < A) (hγ : 0 < γ) (hb : 0 < b) (hl : 8 ≤ log b)
    (ha : ∀ i ≤ j, 0 < a i) (hr : ∀ i ≤ j, 0 < r i)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hn : ∀ i ≤ j, ρ ≤ r i)
    (hc : ∀ i ≤ j, a i * (r i) ^ (-α) ≤ 2 * γ ^ (-α) * Scales.H b i)
    (hs : ∀ i ≤ j, ContDiff ℝ ∞ (U i)) (hz : ∀ i ≤ j, U i 0 = 0)
    (hd : ∀ i ≤ j, ∀ {x : Point}, ‖x‖ ≤ r i → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ (n+1) (U i) x‖ ≤ analytic A n * r i ^ (-α) * ((r i)^n)⁻¹)
    (hv : Core.Background C η T V) (ht : t ∈ Icc 0 T) (hη : η ≤ 1) (hC : 0 < C) :
    CenterBound (combined α γ A C) (Scales.H b j) ρ
      ((∑ i ∈ Finset.range (j+1), a i • U i) + V t) := by
  have hV : ContDiff ℝ ∞ (V t) :=
    hv.smooth.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
      (fun _ => ⟨ht,trivial⟩)
  have hU : ContDiff ℝ ∞ (∑ i ∈ Finset.range (j+1), a i • U i) := by
    rw [show (∑ i ∈ Finset.range (j+1), a i • U i) =
      (fun x => ∑ i ∈ Finset.range (j+1), a i • U i x) by
        funext x; rw [Finset.sum_apply]; rfl]
    exact ContDiff.sum fun i hi => (contDiff_const (c := a i)).smul (hs i (index_bound i hi))
  refine ⟨hU.add hV,?_,?_⟩
  · have hz' : V t 0 = 0 := norm_le_zero_iff.mp (by simpa using hv.small t ht 0)
    rw [Pi.add_apply, hz', add_zero, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => by
      rw [Pi.smul_apply, hz i (index_bound i hi), smul_zero]
  · intro x hx n
    rw [iteratedFDeriv_add_apply (hU.of_le (by simp)).contDiffAt (hV.of_le (by simp)).contDiffAt]
    have hH := Scales.H_pos b j
    have ht₁ := sum_bound hA hγ hb hl ha hr hρ hn hc hs hd hx n
    have ht₂ := background_bound hv ht hη hC hρ hρ' hx b j n
    refine ((norm_add_le _ _).trans (add_le_add ht₁ ht₂)).trans ?_
    have hmax : 0 < max A C := lt_max_of_lt_left hA
    have hm : analytic A n * (4 * γ ^ (-α)) + analytic C n ≤
        analytic (combined α γ A C) n := by
      refine (add_le_add
        (mul_le_mul_of_nonneg_right (analytic_mono hA.le (le_max_left A C) n)
          (by positivity)) (analytic_mono hC.le (le_max_right A C) n)).trans ?_
      exact (show _ = analytic (max A C) n * (4 * γ ^ (-α) + 1) by ring).le.trans
        (merge hmax (by positivity) n)
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hH.le) (by positivity)

end Gsqg.Plane.Recovery.Old
