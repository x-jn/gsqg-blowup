module

public import Gsqg.Plane.Seed.MotionDefs
public import Gsqg.Plane.Seed.KernelBounds
public import Gsqg.FirstScale

/-!
# Passing the first matrix bounds to the full kernel

The trace and entry bounds are closed under matrix limits. Uniform
Lipschitz bounds pass to these limits as well. We prove the existence
of the derivative separately, using the plateau and the integrable
derivative tail, so the result includes both time endpoints.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Gsqg.Plane.Seed.WaveFlow

open MovingFrame (Mat traceless)
open Stretch (entries)
open FirstStretch (full)
open SlabKernel (J Bounds)

variable {α A C K L a b c r t : ℝ} {W : Path}

/-- The five inequalities and the trace relation persist as the
cutoff length tends to infinity. -/
theorem closed_values {M : ℝ → Mat} {N : Mat}
    (hm : Tendsto M atTop (𝓝 N))
    (h : ∀ᶠ d in atTop, traceless (M d) ∧
      FirstScale.entryBounds c A r 0 (entries (M d)).b (entries (M d)).a (entries (M d)).c) :
    traceless N ∧ FirstScale.entryBounds c A r 0 (entries N).b (entries N).a (entries N).c := by
  have h₁ : Tendsto (fun d => M d (1,0)) atTop (𝓝 (N (1,0))) :=
    (ContinuousLinearMap.apply ℝ Point (1,0)).continuous.continuousAt.tendsto.comp hm
  have h₂ : Tendsto (fun d => M d (0,1)) atTop (𝓝 (N (0,1))) :=
    (ContinuousLinearMap.apply ℝ Point (0,1)).continuous.continuousAt.tendsto.comp hm
  refine ⟨tendsto_nhds_unique_of_eventuallyEq (h₁.fst_nhds.add h₂.snd_nhds)
    tendsto_const_nhds (h.mono fun _ hd => hd.1),?_,?_,?_,?_,?_⟩
  · exact ge_of_tendsto h₂.fst_nhds (h.mono fun _ hd => hd.2.1)
  · exact le_of_tendsto h₂.fst_nhds (h.mono fun _ hd => hd.2.2.1)
  · exact le_of_tendsto h₁.fst_nhds.abs (h.mono fun _ hd => hd.2.2.2.1)
  · exact ge_of_tendsto h₁.snd_nhds (h.mono fun _ hd => hd.2.2.2.2.1)
  · exact le_of_tendsto h₁.snd_nhds (h.mono fun _ hd => hd.2.2.2.2.2)

/-- At a one-sided differentiability point the same sharp bound follows
from the Lipschitz constant as at an interior point. -/
theorem slope_bound {I : Set ℝ} {M : ℝ → Mat} {D : Mat}
    (hi : UniqueDiffWithinAt ℝ I t) (hd : HasDerivWithinAt M D I t)
    (hl : ∀ u ∈ I, ‖M u-M t‖ ≤ K * |u-t|) : ‖D‖ ≤ K := by
  have : (𝓝[I \ {t}] t).NeBot := accPt_principal_iff_nhdsWithin.mp hi.accPt
  apply le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp hd).norm
  have hs : ∀ᶠ u in 𝓝[I \ {t}] t, u ∈ I ∧ u ≠ t := self_mem_nhdsWithin
  filter_upwards [hs] with u hu
  rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀
    (norm_pos_iff.mpr (sub_ne_zero.mpr hu.2)),mul_comm]
  exact hl u hu.1

/-- A constant trajectory tests the ordinary time derivative and costs
only the bounded reference velocity. -/
theorem scalar_derivative (hker : KernelControl α C)
    (hw : Motion α A L W) (hA : 0 ≤ A)
    (hi : UniqueDiffOn ℝ (full L)) (ht : t ∈ full L) (z : Point) :
    let D := derivWithin (fun u => W u z) (full L) t
    HasDerivWithinAt (fun u => W u z) D (full L) t ∧ |D| ≤ A * (C*2) ∧
      (‖z‖ ≤ 1/8 → D = 0) := by
  intro D
  obtain ⟨d,hd,hb⟩ := hw.along t ht (hasDerivWithinAt_const t (full L) z)
  have he : D = d := hd.derivWithin (hi _ ht)
  refine ⟨he.symm ▸ hd,?_,?_⟩
  · simp only [zero_sub,norm_neg] at hb
    rw [he]
    exact hb.trans (mul_le_mul_of_nonneg_left
      (hker.slab (by norm_num) (hw.layer t ht) z) hA)
  · intro hz
    have h : EqOn (fun u => W u z) (fun _ => 1) (full L) := fun u hu =>
      hw.plateau u hu z ((norm_snd_le z).trans (hz.trans (by norm_num)))
    exact (derivWithin_congr h (h ht)).trans
      ((hasDerivWithinAt_const t (full L) (1:ℝ)).derivWithin (hi _ ht))

/-- Dominated convergence for the slopes of a time-dependent integral.
The domination is required only for the time derivative. -/
private theorem integral_derivative {F G : ℝ → Point → Mat} {H : Point → ℝ}
    (ht : t ∈ Icc a b) (hF : ∀ u ∈ Icc a b, Integrable (F u))
    (hD : ∀ z, ∀ u ∈ Icc a b, HasDerivWithinAt (fun v => F v z) (G u z) (Icc a b) u)
    (hi : Integrable H) (hG : ∀ z, ∀ u ∈ Icc a b, ‖G u z‖ ≤ H z) :
    HasDerivWithinAt (fun u => ∫ z, F u z) (∫ z, G t z) (Icc a b) t := by
  let S := fun u z => slope (fun v => F v z) t u
  have hu : ∀ᶠ u in 𝓝[Icc a b \ {t}] t, u ∈ Icc a b ∧ u ≠ t := self_mem_nhdsWithin
  have he : Tendsto (fun u => ∫ z, S u z) (𝓝[Icc a b \ {t}] t) (𝓝 (∫ z, G t z)) := by
    refine tendsto_integral_filter_of_dominated_convergence H ?_ ?_ hi ?_
    · filter_upwards [hu] with u h
      exact (((hF u h.1).sub (hF t ht)).smul ((u-t)⁻¹)).aestronglyMeasurable
    · filter_upwards [hu] with u h
      refine .of_forall fun z => ?_
      rw [show S u z = slope (fun v => F v z) t u from rfl,slope_def_module,norm_smul,
        norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h.2)),mul_comm]
      exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le (hD z) (hG z) ht h.1
    · exact .of_forall fun z => hasDerivWithinAt_iff_tendsto_slope.mp (hD z t ht)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine he.congr' ?_
  filter_upwards [hu] with u h
  simp only [S,slope_def_module,integral_smul,integral_sub (hF u h.1) (hF t ht)]

/-- The coarse time bound from the velocity is used only for
differentiability. The sharp derivative estimate follows by passing
to the limit in the finite-cutoff Lipschitz inequality. -/
theorem differentiable_matrix {N : ℝ → Mat}
    (ha : 0 < α) (hker : KernelControl α C) (hk : Bounds α K)
    (hw : Motion α A L W) (hA : 0 ≤ A) (hi : UniqueDiffOn ℝ (full L))
    (hI : ∀ t ∈ full L, Integrable (fun z => (W t z - 1) • fderiv ℝ (J α 0) (-z)))
    (hN : ∀ t ∈ full L, N t = ∫ z, (W t z - 1) • fderiv ℝ (J α 0) (-z)) :
    DifferentiableOn ℝ N (full L) := by
  let D := fun t z => derivWithin (fun u => W u z) (full L) t
  let F := fun t z => (W t z - 1) • fderiv ℝ (J α 0) (-z)
  let G := fun t z => D t z • fderiv ℝ (J α 0) (-z)
  let H := fun z => A * (C*2) * (K * Kernel.tail α (1/8) z)
  have hC := hker.positive
  have hK := hk.pos
  have hH : Integrable H :=
    ((Kernel.tail_integral ha (by norm_num : (0:ℝ) < 1/8)).1.const_mul K).const_mul _
  have hD (z : Point) (t) (ht : t ∈ full L) :
      HasDerivWithinAt (fun u => F u z) (G t z) (full L) t :=
    ((scalar_derivative hker hw hA hi ht z).1.sub_const 1).smul_const (fderiv ℝ (J α 0) (-z))
  have hG (z : Point) (t) (ht : t ∈ full L) : ‖G t z‖ ≤ H z := by
    obtain ⟨_,hd,hzero⟩ := scalar_derivative hker hw hA hi ht z
    by_cases hz : ‖z‖ ≤ 1/8
    · have he : D t z = 0 := hzero hz
      rw [show G t z = D t z • fderiv ℝ (J α 0) (-z) from rfl,he,zero_smul,norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg hK.le (Kernel.tail_nonneg ..))
    have hn : 0 < ‖z‖ := by linarith
    unfold G H
    rw [norm_smul,Real.norm_eq_abs,Kernel.tail,
      indicator_of_mem (show ‖z‖ ∈ Ioi (1/8:ℝ) from not_le.mp hz)]
    refine mul_le_mul hd ?_ (norm_nonneg _) (by positivity)
    refine (hk.grad _ le_rfl _ (neg_ne_zero.mpr (norm_pos_iff.mp hn))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hn ?_ (by linarith)) hK.le)
    simpa only [norm_neg] using Kernel.norm_le_radius (-z)
  intro t ht
  exact ((integral_derivative ht hI hD hH hG).congr hN (hN t ht)).differentiableWithinAt


end Gsqg.Plane.Seed.WaveFlow
