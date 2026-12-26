module

public import Gsqg.Plane.SobolevScaleTransfer
public import Gsqg.Plane.Frequency
public import Gsqg.Plane.Exterior.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Flattening a Schwartz background on a fixed inner ball

All unweighted positive-order derivatives of the normalized background are
small. Its value may be arbitrarily large. Removing the local oscillation
costs a function tending to zero in the full Schwartz topology. The exterior
gradient estimate uses the amplitude and gradient of the *same* component.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Gsqg.Plane.Insertion

open Frequency Spatial Exterior

variable {α δ N ε R : ℝ} {χ f : Data}

/-- A window applied to the oscillation about the distinguished point. -/
def window (χ g : Data) : Data :=
  SchwartzMap.smulLeftCLM ℝ (χ : E → ℝ) g - g 0 • χ

theorem window_apply (χ g : Data) (x : E) :
    window χ g x = (g x - g 0) * χ x := by
  change SchwartzMap.smulLeftCLM ℝ (χ : E → ℝ) g x - g 0 * χ x = _
  rw [clip_apply]
  ring

theorem window_central {g : Data} (hχ : Central χ) (hg : Central g) :
    Central (window χ g) := by
  intro x
  rw [window_apply, window_apply, hχ x, hg x]

def windowCost (χ : Data) (k n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    (SchwartzMap.seminorm ℝ k (n-i) χ + SchwartzMap.seminorm ℝ (k+1) (n-i) χ)

theorem windowCost_nonneg (χ : Data) (k n : ℕ) : 0 ≤ windowCost χ k n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))

theorem window_bound (χ g : Data) (k n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ i ∈ Finset.Icc 1 (n+1), ∀ x : E, ‖iteratedFDeriv ℝ i (g : E → ℝ) x‖ ≤ M) :
    SchwartzMap.seminorm ℝ k n (window χ g) ≤ M * windowCost χ k n := by
  have h1 : ∀ x : E, ‖fderiv ℝ (g : E → ℝ) x‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_one] using hv 1 (by simp)
  let a : E → ℝ := fun z => g z - g 0
  have ha : ContDiff ℝ n a := (g.smooth n).sub contDiff_const
  have he : (window χ g : E → ℝ) = (fun y => a y * χ y) := funext (window_apply χ g)
  refine SchwartzMap.seminorm_le_bound ℝ _ _ _
    (mul_nonneg hM (windowCost_nonneg χ k n)) ?_
  intro x
  rw [he]
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_mul_le ha (χ.smooth n) x (n := n) le_rfl) (by positivity)).trans ?_
  unfold windowCost
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hb : ‖iteratedFDeriv ℝ i a x‖ ≤ M * (1 + ‖x‖) := by
    by_cases h : i = 0
    · rw [h, norm_iteratedFDeriv_zero]
      have hmean := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => g.differentiable z) (fun z _ => h1 z) (mem_univ (0 : E)) (mem_univ x)
      simp only [sub_zero] at hmean
      exact hmean.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hM)
    · have hp : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr h
      dsimp only [a]
      rw [iteratedFDeriv_sub_const_apply hp]
      exact (hv i (Finset.mem_Icc.mpr ⟨hp, Nat.le_succ_of_le hi'⟩) x).trans
        (le_mul_of_one_le_right hM (le_add_of_nonneg_right (norm_nonneg _)))
  calc
    _ ≤ ‖x‖ ^ k * ((n.choose i : ℝ) * (M * (1 + ‖x‖)) *
        ‖iteratedFDeriv ℝ (n-i) (χ : E → ℝ) x‖) := by gcongr
    _ = M * ((n.choose i : ℝ) *
        (‖x‖ ^ k * ‖iteratedFDeriv ℝ (n-i) (χ : E → ℝ) x‖ +
         ‖x‖ ^ (k+1) * ‖iteratedFDeriv ℝ (n-i) (χ : E → ℝ) x‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (SchwartzMap.le_seminorm ℝ k (n-i) χ x)
        (SchwartzMap.le_seminorm ℝ (k+1) (n-i) χ x)) (Nat.cast_nonneg _)) hM

/-- The total extension to nonpositive lengths is used only to state a
one-sided limit. Admissible perturbations always have positive length. -/
def flatten (α N : ℝ) (χ f : Data) (δ : ℝ) : Data :=
  if hd : 0 < δ then window χ (background α N hd f) else 0

theorem flatten_pos (hd : 0 < δ) :
    flatten α N χ f δ = window χ (background α N hd f) :=
  dite_eq_left hd

theorem flatten_zero (hu : α < 1) (hN : 1 ≤ N) (χ f : Data) :
    Tendsto (flatten α N χ f) (𝓝[>] 0) (𝓝 0) := by
  rw [(schwartz_withSeminorms ℝ E ℝ).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  have hb := windowCost_nonneg χ k n
  let M := ε / (windowCost χ k n + 1)
  have hM : 0 < M := by unfold M; positivity
  filter_upwards [background_jets_small hu hM f (n+1), self_mem_nhdsWithin] with δ hδ hd
  have hd' : 0 < δ := hd
  rw [sub_zero, flatten_pos hd']
  refine (window_bound χ _ k n hM.le (fun i hi x => (hδ i hi N hN hd' x).le)).trans_lt ?_
  calc
    _ < M * (windowCost χ k n + 1) := (mul_lt_mul_of_pos_left (lt_add_one _) hM)
    _ = ε := div_mul_cancel₀ ε (by positivity)

end Gsqg.Plane.Insertion
