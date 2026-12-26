module

public import Gsqg.Plane.Local.Basic
public import Gsqg.Plane.Torus.CorrectLines

/-!
# Finite-mode correction on the torus

Apply the planar line cancellation operator to the finitely many
directions selected by integer modes. The result is uniform in the
concentration scale.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Torus

def Correct.axis (k : Mode) : E := Local.L ((k.1 : ℝ), (k.2 : ℝ))

/-- Cancel the planar angular Fourier transform on all prescribed lines,
with one operator and one support radius independent of the input and
of the length scale. The correction may be arbitrarily small at every
derivative order in the corresponding unweighted uniform seminorm. -/
theorem correction (F : Finset Mode) {R ε : ℝ} (hr : 0 < R) (he : 0 < ε) :
    ∃ S : ℝ, R ≤ S ∧ ∃ A : Data →L[ℝ] Data,
      (∀ f : Data, Central f → Central (A f)) ∧
      ∀ f : Data, (∀ y : E, R < ‖y‖ → f y = 0) →
        (∀ y : E, S < ‖y‖ → A f y = 0) ∧
        (∀ y : E, ‖y‖ ≤ R → A f y = f y) ∧
        (∀ i : ℕ, ∀ y : E, ‖iteratedFDeriv ℝ i ((A f - f : Data) : E → ℝ) y‖ ≤
          ε * SchwartzMap.seminorm ℝ 0 i f) ∧
        (∀ k ∈ F, ∀ δ : ℝ, Plane.fourier (A f)
          (δ • Local.L ((k.1 : ℝ), (k.2 : ℝ))) = 0) := by
  classical
  let D := F.image Correct.axis
  have hc : 0 < (2 : ℝ) ^ D.card + 1 := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos he hc)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨S, hS, A, hz, hp, _, ha⟩ := Correct.dyadic D R m (max R 0) (le_max_left ..)
  refine ⟨S,(le_max_left ..).trans hS.le,A,hp,?_⟩
  intro f hf
  obtain ⟨hs, hw, hj⟩ := ha f hf
  rw [max_eq_left hr.le] at hw
  refine ⟨hs, hw, ?_, fun k hk => hz f (Correct.axis k) (Finset.mem_image_of_mem _ hk)⟩
  intro i y
  exact (hj i _ (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f i) y).trans
    (mul_le_mul_of_nonneg_right ((lt_div_iff₀ hc).mp hm).le (apply_nonneg _ _))

end Gsqg.Plane.Torus
