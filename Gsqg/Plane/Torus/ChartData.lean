module

public import Gsqg.Plane.Torus.ChartBasic
public import Gsqg.Plane.Torus.Basic

/-!
# Passing a compact exterior correction to the enlarged torus

On each copy the inverse physical scaling cancels the chart dilation.
Thus the amplitude and slope bounds are independent of the period.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Torus

open Local

variable {S R δ ε : ℝ} {q : Data}

theorem repeats_of_periodic {b : Field} (hd : 0 < δ) (hp : Periodic b) :
    Repeats δ (fun y => b (δ • L.symm y)) := by
  intro y k
  change b (δ • L.symm (y + L (period δ k))) = b (δ • L.symm y)
  rw [map_add L.symm, L.symm_apply_apply, period, smul_add, smul_inv_smul₀ hd.ne', hp]

/-- A single-copy correction provides an exterior component, with all
images included and the same two bounds as the unperiodized correction. -/
theorem lift_component (hr : 0 < R) (hS : 10*R ≤ S) (hd : 0 < δ) (hb : δ*S < 1)
    (hq : ∀ y : E, S < ‖y‖ → q y = 0) (he : 0 < ε)
    (h0 : ∀ y, ‖y‖ ≤ 5*R → q y = 0)
    (hj : ∀ i : ℕ, i ≤ 1 → ∀ y, ‖iteratedFDeriv ℝ i (q : E → ℝ) y‖ ≤ ε) :
    Component δ R ε ε (fun y => lift δ q (δ • L.symm y)) := by
  have hp : 0 < S := lt_of_lt_of_le (by positivity) hS
  refine ⟨he, he, repeats_of_periodic hd (lift_smooth hp hd hb hq).2, ?_, ?_, ?_⟩
  · intro y hy
    have hh : δ * ‖y‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith only [hy,hr,hS] : ‖y‖ ≤ S) hd.le).trans hb.le
    rw [lift_inner_ball hp hd hb hq y hh, h0 y hy]
  · intro y
    obtain ⟨i, hi⟩ := lift_inner_repr hd q y
    rw [hi]
    simpa only [norm_iteratedFDeriv_zero] using
      hj 0 (by decide) (y - L (δ⁻¹ • lattice i))
  · refine lift_inner_lip hp hd hb hq ?_
    intro y
    simpa only [norm_iteratedFDeriv_one] using hj 1 le_rfl y

end Gsqg.Plane.Torus
