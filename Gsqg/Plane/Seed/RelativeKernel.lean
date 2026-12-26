module

public import Gsqg.Plane.Seed.RelativeDefs
public import Gsqg.Plane.Seed.WaveExact
public import Gsqg.Plane.Seed.Kernel

/-!
# Comparison with the wave in a material frame

Only the comparison wave is even. Its velocity therefore vanishes at the
origin. The transported band enters through velocity increments, and its
gradient is compared directly with that of the untruncated wave.
-/

@[expose] public section
noncomputable section

open Set
namespace Gsqg.Plane.Seed

open Core (relativeK)
open SlabKernel

variable {α B : ℝ} {q : Field}

structure Band (B : ℝ) (q : Field) : Prop where
  continuous : Continuous q
  range : ∀ z, q z ∈ Icc (0 : ℝ) 1
  support : ∀ z : Point, B ≤ |z.2| → q z = 0

theorem Layer.band (h : Layer B q) : Band B q :=
  ⟨h.continuous,h.range,h.support⟩

theorem Band.bound (h : Band B q) (z : Point) : |q z| ≤ 1 :=
  (abs_of_nonneg (h.range z).1).trans_le (h.range z).2

theorem Layer.relativeK_eq (h : Layer B q) (α : ℝ) : relativeK α q = Local.K α q := by
  have h₀ : Local.K α q 0 = 0 :=
    zero_of_odd (by simpa only [neg_zero] using h.odd_velocity α 0)
  funext z
  rw [relativeK,h₀,sub_zero]

structure RelativeControl (α C : ℝ) : Prop where
  positive : 0 < C
  slab : ∀ {B : ℝ} {q : Field}, 1 ≤ B → Band B q →
    ∀ x, ‖relativeK α q x‖ ≤ C * B
  weighted : ∀ {B δ : ℝ} {q W : Field}, 1 ≤ B → 0 ≤ δ →
    Band B q → Layer B W → Close δ q W →
    ∀ x, ‖relativeK α q x - Local.K α W x‖ ≤ C * B * δ * (1 + ‖x‖)
  gradient : ∀ {B δ : ℝ} {q W : Field}, 1 ≤ B → 0 ≤ δ →
    Band B q → Layer B W → Close δ q W →
    (∀ z : Point, ‖z‖ ≤ 1/8 → q z = 1) → (∀ z : Point, |z.2| ≤ 17/20 → W z = 1) →
    ‖fderiv ℝ (Local.K α q) 0 - fderiv ℝ (Local.K α W) 0‖ ≤ C * B * δ

theorem RelativeControl.plain {C : ℝ} (k : RelativeControl α C)
    (hB : 1 ≤ B) (hq : Layer B q) (x : Point) : ‖Local.K α q x‖ ≤ C * B := by
  rw [← hq.relativeK_eq α]
  exact k.slab hB hq.band x

theorem relative_control (ha : 0 < α) (hu : α < 1) : ∃ C, RelativeControl α C := by
  obtain ⟨D,hD,hs⟩ := weighted_layer ha hu
  obtain ⟨E,hE,he⟩ := anchored_difference ha hu
  obtain ⟨F,hF,hf⟩ := gradient_layer ha hu
  let C := max (2*D) (max E F)
  have h₁ : 2*D ≤ C := le_max_left _ _
  have h₂ : E ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : F ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hp := hF.trans_le h₃
  have aux {d B : ℝ} (hd : d ≤ C) (hB : 1 ≤ B) : d * B ^ (1-α) ≤ C * B :=
    mul_le_mul hd (power_width ha hB) (Real.rpow_nonneg (zero_le_one.trans hB) _) hp.le
  refine ⟨C,hp,?_,?_,?_⟩
  · intro B q hB hq x
    have hw (z : Point) : |q z| ≤ 1 * (1 + ‖z‖) := by
      rw [one_mul]
      exact (hq.bound z).trans (le_add_of_nonneg_right (norm_nonneg _))
    have h (y : Point) := (hs (zero_lt_one.trans_le hB) zero_le_one zero_le_one
      hq.continuous.measurable hq.support hq.bound hw y).1
    exact (norm_sub_le _ _).trans ((add_le_add (h x) (h 0)).trans
      ((by ring : _ = 2*D*B^(1-α)).trans_le (aux h₁ hB)))
  · intro B δ q W hB hδ hq hW h x
    rw [← hW.relativeK_eq α]
    refine (he (zero_lt_one.trans_le hB) zero_le_one hδ hq.continuous.measurable
      hW.continuous.measurable hq.bound hW.band.bound hq.support hW.support h x).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (aux h₂ hB) hδ) (by positivity)
  · intro B δ q W hB hδ hq hW h hqp hWp
    exact (hf (zero_lt_one.trans_le hB) hδ hq.continuous hW.continuous hq.range hW.range
      hq.support hW.support hqp (small_plateau hWp) h).trans
        (mul_le_mul_of_nonneg_right (aux h₃ hB) hδ)

end Gsqg.Plane.Seed
