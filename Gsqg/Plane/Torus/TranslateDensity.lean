module

public import Gsqg.Plane.Torus.Translate
public import Gsqg.Plane.Torus.SobolevDensity

/-!
# Periodic Sobolev density with a prescribed center of reflection

A real target, expressed in the original angular coordinates, is even
about c exactly when its coefficients in coordinates based at c are
invariant under negating the frequency. This change of coordinates
preserves the Sobolev error mode by mode.
-/

@[expose] public section
noncomputable section

open scoped Real ENNReal
namespace Gsqg.Plane.Torus

/-- Real periodic Sobolev data with an optional reflection about c.
The coefficients are in the original coordinates. -/
structure CenteredHs (e : Bool) (c : Point) (s : ℝ) (a : Mode → ℂ) : Prop where
  real : Synthesis.Symmetric a
  even : e = true → ∀ k, a (-k) * torusPhase (-k) c = a k * torusPhase k c
  finite : Summable (spectralEnergy s a)

/-- The prescribed values and the error are both measured in the
original coordinates, with no phase adjustment in the conclusion. -/
def CenteredDensityStatement (e : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ s : ℝ, s < 1 + α →
    ∀ c : Point, ∀ a : Mode → ℂ, CenteredHs e c s a →
    ∀ ε τ : ℝ, 0 < ε → 0 < τ → ∀ F : Finset Mode,
      ∃ g : Field, SmoothPeriodic g ∧ (e = true → ∀ z, g (c-z) = g (c+z)) ∧
        CenteredHs e c s (Gsqg.fourier g) ∧ (∀ k ∈ F, Gsqg.fourier g k = a k) ∧
        Summable (spectralEnergy s (Gsqg.fourier g - a)) ∧
        (2 * π)^2 * (∑' k, spectralEnergy s (Gsqg.fourier g - a) k) < ε^2 ∧
        0 < Gsqg.lifetime α g ∧ Gsqg.lifetime α g < ENNReal.ofReal τ

namespace Translation

variable {c : Point} {e : Bool} {s : ℝ} {a : Mode → ℂ}

def recenter (c : Point) (a : Mode → ℂ) (k : Mode) : ℂ :=
  a k * Synthesis.basis k c

theorem spectral (c : Point) (a : Mode → ℂ) (s : ℝ) :
    spectralEnergy s (recenter c a) = spectralEnergy s a := by
  funext k
  simp only [spectralEnergy,recenter,norm_mul,Synthesis.basis_norm,mul_one]

theorem shifted (ha : CenteredHs e c s a) : RealHs e s (recenter c a) := by
  refine ⟨?_,ha.even,?_⟩
  · intro k
    simp only [recenter,map_mul,ha.real k,Synthesis.conj_basis]
  · rw [spectral]
    exact ha.finite

theorem nonzero (k : Mode) (c : Point) : Synthesis.basis k c ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [Synthesis.basis_norm]; exact one_ne_zero)

theorem shifted_iff : RealHs e s (recenter c a) ↔ CenteredHs e c s a := by
  refine ⟨fun h => ⟨?_,h.even,?_⟩,shifted⟩
  · intro k
    apply mul_right_cancel₀ (nonzero (-k) c)
    simpa only [recenter,map_mul,Synthesis.conj_basis] using h.real k
  · rw [← spectral c]
    exact h.finite

/-- On smooth representatives the Fourier condition is exactly
reflection in physical coordinates about the prescribed point. -/
theorem centered_iff {f : Field} (hf : SmoothPeriodic f) :
    CenteredHs e c s (Gsqg.fourier f) ↔ (e = true → ∀ z, f (c-z) = f (c+z)) := by
  let g : Field := fun x => f (c+x)
  have hg : SmoothPeriodic g := regular hf c
  have hid : recenter c (Gsqg.fourier f) = Gsqg.fourier g :=
    funext fun k => (fourier hf c k).symm
  rw [← shifted_iff,hid]
  constructor
  · intro ha he z
    have hr : (fun x => g (-x)) = g :=
      FourierUnique.fourier_injective (hg.1.continuous.comp continuous_neg) hg.1.continuous
        (Reflection.periodic_reflect hg.2) hg.2
        (fun k => (Reflection.fourier_reflect g k).trans (ha.even he k))
    exact congrFun hr z
  · intro hf'
    exact Density.finite_energy hg (fun he z => hf' he z) s

theorem difference (c : Point) (a d : Mode → ℂ) (s : ℝ) :
    spectralEnergy s (recenter c d - recenter c a) = spectralEnergy s (d-a) := by
  have h : recenter c d - recenter c a = recenter c (d-a) := by
    funext k
    simp only [recenter,Pi.sub_apply,sub_mul]
  rw [h,spectral]

end Translation

open Translation (recenter)

/-- Translating the original-coordinate density theorem imposes the
optional symmetry at any desired point of the torus. -/
theorem centered_density {e : Bool} (h : DensityStatement e) :
    CenteredDensityStatement e := by
  intro α ha hu s hs c a hm ε τ he ht F
  obtain ⟨f,hf,_,hv,hF,hsm,hb,hlo,hhi⟩ :=
    h α ha hu s hs (recenter c a) (Translation.shifted hm) ε τ he ht F
  let g : Field := fun x => f (-c+x)
  have hg : SmoothPeriodic g := Translation.regular hf (-c)
  have hid : recenter c (Gsqg.fourier g) = Gsqg.fourier f := by
    funext k
    rw [recenter,← Translation.fourier hg c k]
    simp only [g,neg_add_cancel_left]
  have henergy : spectralEnergy s (Gsqg.fourier g - a) =
      spectralEnergy s (Gsqg.fourier f - recenter c a) := by
    rw [← Translation.difference c,hid]
  have hcen : CenteredHs e c s (Gsqg.fourier g) := by
    rw [← Translation.shifted_iff,hid]
    exact hv
  refine ⟨g,hg,(Translation.centered_iff hg).mp hcen,hcen,?_,?_,?_,?_⟩
  · intro k hk
    exact mul_right_cancel₀ (Translation.nonzero k c) ((congrFun hid k).trans (hF k hk))
  · rwa [henergy]
  · rwa [henergy]
  · unfold g
    rw [Translation.lifetime]
    exact ⟨hlo,hhi⟩

theorem centered_density_of_insertion {e : Bool} (h : Statement e) :
    CenteredDensityStatement e :=
  centered_density (density_of_insertion h)

end Gsqg.Plane.Torus
