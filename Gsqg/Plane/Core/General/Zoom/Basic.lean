module

public import Gsqg.Plane.Core.General.Basic
public import Gsqg.Plane.Local.Kernel

/-!
# Scaling an external field and a family in a material frame

The velocity and the background are compared relative to the same
trajectory. The constant subtracted from the convolution scales with
the same spatial factor as the full convolution.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Core

variable {α C η T σ : ℝ} {V : Velocity}

/-- Additivity of the actual velocity difference after checking both
uncentered convolutions. -/
theorem relativeK_add (ha : 0 < α) (hb : α < 1) {f g : Field}
    (hf : Local.BddInput f) (hg : Local.BddInput g) :
    relativeK α (f + g) = relativeK α f + relativeK α g := by
  funext z
  simp only [relativeK, Local.K_add ha hb hf hg, Pi.add_apply]
  abel

theorem relativeK_smul (ha : 0 < α) (hb : α < 1) {f : Field}
    (hf : Local.BddInput f) (c : ℝ) :
    relativeK α (c • f) = c • relativeK α f := by
  funext z
  simp only [relativeK, Local.K_smul ha hb hf c, Pi.smul_apply, smul_sub]

namespace General

theorem Background.zoom (h : Background C η T V) (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    Background C η T (Core.zoom σ V) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let g : Local.Z → Local.Z := fun p => (p.1, σ • p.2)
    have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk (contDiff_snd.const_smul σ)
    have hm : MapsTo g (Local.Slab T) (Local.Slab T) := fun _ hp => ⟨hp.1,trivial⟩
    exact (h.smooth.comp hg.contDiffOn hm).const_smul σ⁻¹
  · intro t ht z
    rw [fderiv_zoom hσ]
    exact h.free t ht _
  · intro t ht z
    rw [Core.zoom, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
    refine (mul_le_mul_of_nonneg_left (h.small t ht _) (inv_nonneg.mpr hσ.le)).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg hσ.le, mul_left_comm, inv_mul_cancel_left₀ hσ.ne']
  · intro t ht s hs
    rw [fderiv_zoom hσ, fderiv_zoom hσ, smul_zero]
    exact h.rate _ ht _ hs
  · intro t ht n hn z hz
    rw [iteratedFDeriv_zoom h.smooth σ ht n, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hs : ‖σ • z‖ ≤ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hσ.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hσ').trans hz
    have hp : σ⁻¹ * σ ^ n ≤ 1 :=
      (inv_mul_le_iff₀ hσ).mpr (by rw [mul_one]; exact pow_le_of_le_one hσ.le hσ' hn.ne')
    exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans (h.analytic _ ht _ hn _ hs)

variable {X : Type} [TopologicalSpace X] {f : X → Field}

/-- A family satisfying the physical law gives a family satisfying the
same law on the rescaled trial data. -/
def Family.zoom (F : Family α C η T f) (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    Family α C η T (fun x => scaledSeed α σ (f x)) where
  v x := Core.zoom σ (F.v x)
  V x := Core.zoom σ (F.V x)
  Φ x := Core.zoom σ (F.Φ x)
  Ψ x := Core.zoom σ (F.Ψ x)
  flow x := (F.flow x).zoom hσ
  fixed x t ht := by
    rw [Core.zoom, smul_zero, F.fixed x t ht, smul_zero]
  background x := (F.background x).zoom hσ hσ'
  law x t ht := by
    funext z
    rw [scaledSeed_comp_zoom α hσ, Pi.add_apply, relativeK_scaledSeed α hσ,
      Core.zoom, F.law x t ht, Pi.add_apply, smul_add]
    rfl
  continuous_V := F.continuous_V.zoom σ
  continuous_Φ := F.continuous_Φ.zoom σ
  continuous_Ψ := F.continuous_Ψ.zoom σ
  continuous_DV := by
    simp only [fderiv_zoom hσ, smul_zero]
    exact F.continuous_DV

end General

end Gsqg.Plane.Core
