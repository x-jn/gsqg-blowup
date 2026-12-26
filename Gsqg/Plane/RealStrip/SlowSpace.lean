module

public import Gsqg.Plane.RealStrip.SlowSymmetry
public import Mathlib.Topology.Instances.RealVectorSpace

@[expose] public section

/-!
# The closed real subspace of the slow Fourier space
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.SlowSymmetry
open VerticalJet SlowStrip
open LevelGraph (bands)
variable {m : ℕ} {p : Scales} {ε : ℝ}

/-- Evaluation before taking the imaginary part is complex linear. -/
def evaluation (p : Scales) (m : ℕ) (t : p.I) (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    p.Fourier (domain ε) m →L[ℂ] ℂ :=
  (coordCLM (domain ε) m 0 ⟨y,mem hy⟩).comp (SlowProduct.Product.evalSpace _ t x)

theorem evaluation_apply (t : p.I) (x : ℝ) {y : ℝ} (hy : y ∈ bands ε)
    (f : p.Fourier (domain ε) m) :
    evaluation p m t x hy f = value f t x y := by
  rw [value_mem _ _ _ hy]
  rfl

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
def subspace (p : Scales) (ε : ℝ) (m : ℕ) : Submodule ℝ (p.Fourier (domain ε) m) where
  carrier := {f | Valid f}
  zero_mem' := zero
  add_mem' := by
    intro f g hf hg t x y hy
    rw [← evaluation_apply t x hy, map_add, evaluation_apply, evaluation_apply,
      Complex.add_im, hf t x y hy, hg t x y hy, add_zero]
  smul_mem' := by
    intro c f hf t x y hy
    rw [← evaluation_apply t x hy,
      map_real_smul (evaluation p m t x hy) (evaluation p m t x hy).continuous c f, evaluation_apply]
    simp [Complex.real_smul, hf t x y hy]

theorem closed_subspace (p : Scales) (ε : ℝ) (m : ℕ) :
    IsClosed (subspace p ε m : Set (p.Fourier (domain ε) m)) := closed

end Gsqg.Plane.RealStrip.SlowSymmetry
