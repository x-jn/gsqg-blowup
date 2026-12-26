module

public import Gsqg.Plane.Seed.Advection

/-!
# Comparison with the single infinite horizontal wave

A priori bounds on the difference of the two scalars imply bounds on
the difference of their velocities in the same linear weight. Along the
true trajectories only the spatial derivative of the reference wave is
needed. All constants are independent of the initial horizontal radius.
-/

@[expose] public section
noncomputable section

open Set Filter Real

namespace Gsqg.Plane.Seed
open FirstStretch (full time)

variable {α A C L T t δ R : ℝ} {W : Path} {q f : Field} {v Φ Ψ : Velocity}

def growth (C T : ℝ) := C * width C T + 1
def distortion (C T : ℝ) := exp (growth C T * T)
def gain (C A T : ℝ) :=
  4 * distortion C T * exp (2 * (A * growth C T) * distortion C T * T)
def impact (C A T : ℝ) := growth C T * gain C A T

theorem growth_pos (hC : 0 < C) (T : ℝ) : 0 < growth C T := by
  unfold growth width
  positivity

theorem distortion_pos (C T : ℝ) : 0 < distortion C T := exp_pos _

theorem gain_pos (C A T : ℝ) : 0 < gain C A T := by
  unfold gain distortion
  positivity

theorem impact_pos (hC : 0 < C) (A T : ℝ) : 0 < impact C A T :=
  mul_pos (growth_pos hC T) (gain_pos C A T)

namespace Run

theorem radial (r : Run α δ T q f v Φ Ψ) (k : KernelControl α C)
    (ht : t ∈ Icc 0 T) (z : Point) :
    ‖v t z‖ ≤ growth C T * (1 + ‖z‖) := by
  have hB : 1 ≤ width C T :=
    (by norm_num : (1:ℝ) ≤ 2).trans (width_large k.positive r.flow.positive.le)
  refine (r.speed k ht hB (r.confined k t ht) z).trans ?_
  have hδ : δ ≤ 1 := r.launch.small.trans (by norm_num)
  have hh : 0 ≤ C * width C T := mul_nonneg k.positive.le (zero_le_one.trans hB)
  unfold growth
  linarith only [mul_nonneg hh (norm_nonneg z),
    mul_le_mul_of_nonneg_right hδ (show 0 ≤ 1 + ‖z‖ by positivity)]

theorem weight (r : Run α δ T q f v Φ Ψ) (k : KernelControl α C)
    (ht : t ∈ Icc 0 T) {u : ℝ} (hu : u ∈ Icc 0 t) (y : Point) :
    1 + ‖Φ u y‖ ≤ distortion C T * (1 + ‖Φ t y‖) :=
  backward_weight (growth_pos k.positive T) ht hu (r.flow.trajectory y)
    (fun _ hs => r.radial k hs _)

theorem discrepancy (r : Run α δ T q f v Φ Ψ) (k : KernelControl α C)
    (ht : t ∈ Icc 0 T) (hR : δ ≤ R) {U : Field} (hu : Layer 2 U)
    (hc : Close R (q ∘ Ψ t) U) (z : Point) :
    ‖v t z - Local.K α U z‖ ≤ growth C T * R * (1 + ‖z‖) := by
  have hb := width_large k.positive r.flow.positive.le
  have hw := k.weighted (by linarith : 1 ≤ width C T) (r.launch.positive.le.trans hR)
    (r.confined k t ht) (hu.mono hb) hc z
  refine (norm_sub_le_norm_sub_add_norm_sub (v t z) (Local.K α (q ∘ Ψ t) z) _).trans
    ((add_le_add (r.residual t ht z) hw).trans ?_)
  unfold growth
  linarith only [mul_le_mul_of_nonneg_right hR (show 0 ≤ 1 + ‖z‖ by positivity)]

variable (r : Run α δ (time L) q (W 0) v Φ Ψ)
  (k : KernelControl α C) (m : Motion α A L W)
include r k m

theorem compare (hA : 0 < A) (ht : t ∈ full L) (z : Point) :
    δ + |q (Ψ t z) - W t z| ≤ gain C A (time L) * δ * (1 + ‖z‖) := by
  let T := time L
  let g := fun s y => q y - W s (Φ s y)
  let w := fun s y => 1 + ‖Φ s y‖
  have hd := r.launch.positive
  have hg := growth_pos k.positive T
  have hj := distortion_pos C T
  have hw (s : ℝ) (_ : s ∈ Icc 0 T) (y : Point) (_ : y ∈ univ) :
      0 < w s y := by unfold w; positivity
  have hcomp (s : ℝ) (hs : s ∈ Icc 0 T) (u : ℝ) (hu : u ∈ Icc 0 s)
      (y : Point) (_ : y ∈ univ) : w u y ≤ distortion C T * w s y :=
    r.weight k hs hu y
  have hi (y : Point) (_ : y ∈ univ) : δ + ‖g 0 y‖ ≤ 2 * δ * w 0 y := by
    simp only [g,w,r.flow.initial,id_eq,Real.norm_eq_abs]
    linarith only [r.launch.close y,mul_nonneg hd.le (norm_nonneg y)]
  have hb (s : ℝ) (hs : s ∈ Icc 0 T) (y : Point) (_ : y ∈ univ) :
      δ + ‖g s y‖ ≤ (δ+1) * w s y := by
    unfold g w
    rw [Real.norm_eq_abs]
    exact (add_le_add_right (unit_sub (r.launch.seed.range y) ((m.layer s hs).range _)) δ).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _)))
  have hder (s : ℝ) (hs : s ∈ Icc 0 T) (R : ℝ) (_ : 0 ≤ R)
      (h : ∀ y ∈ univ, δ + ‖g s y‖ ≤ R * w s y) (y : Point) (_ : y ∈ univ) :
      ∃ d, HasDerivWithinAt (fun a => g a y) d (Icc 0 T) s ∧
        ‖d‖ ≤ A * growth C T * R * w s y := by
    have hpoint (x : Point) : δ + |q (Ψ s x) - W s x| ≤ R * (1 + ‖x‖) := by
      simpa only [g,w,r.flow.right s hs x,Real.norm_eq_abs] using h (Ψ s x) (mem_univ _)
    have hR : δ ≤ R := by
      have := hpoint 0
      rw [norm_zero, add_zero, mul_one] at this
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans this
    have hc : Close R (q ∘ Ψ s) (W s) :=
      fun x => (le_add_of_nonneg_left hd.le).trans (hpoint x)
    obtain ⟨d,hd',hb'⟩ := m.along s hs (r.flow.trajectory y s hs)
    refine ⟨-d, hd'.const_sub _, ?_⟩
    rw [norm_neg,Real.norm_eq_abs]
    exact hb'.trans ((mul_le_mul_of_nonneg_left
      (r.discrepancy k hs hR (m.layer s hs) hc _) hA.le).trans_eq
        (by unfold w T; ring))
  have he := weighted_envelope univ g w (show 0 ≤ 2*δ by positivity) hj.le
    (mul_nonneg hA.le hg.le) hw hcomp hi hb hder t ht (Ψ t z) (mem_univ _)
  simp only [g,w,r.flow.right t ht z,Real.norm_eq_abs] at he
  exact he.trans_eq (by unfold gain T; ring)

theorem close (hA : 0 < A) (ht : t ∈ full L) :
    Close (gain C A (time L) * δ) (q ∘ Ψ t) (W t) :=
  fun z => (le_add_of_nonneg_left r.launch.positive.le).trans (r.compare k m hA ht z)

theorem velocity (hA : 0 < A) (ht : t ∈ full L) (z : Point) :
    ‖v t z - Local.K α (W t) z‖ ≤ impact C A (time L) * δ * (1 + ‖z‖) := by
  have h := r.compare k m hA ht 0
  rw [norm_zero,add_zero,mul_one] at h
  have hR : δ ≤ gain C A (time L) * δ := (le_add_of_nonneg_right (abs_nonneg _)).trans h
  rw [impact,mul_assoc _ _ δ]
  exact r.discrepancy k ht hR (m.layer t ht) (r.close k m hA ht) z

end Run
end Gsqg.Plane.Seed
