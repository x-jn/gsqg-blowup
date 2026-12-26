module

public import Gsqg.FirstMatrix

/-!
# A smooth wave on one horizontal strip

Spatial derivatives up to each fixed order have a common bound on the
closed time interval. The bound may depend on the chosen scale. It is
obtained on a single horizontal period and the finite vertical support.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace Gsqg.Plane.Seed

open FirstStretch (full)

structure WaveSmooth (L f : ℝ) (W : Path) : Prop where
  joint : ContDiffOn ℝ ∞ (Function.uncurry W) (full L ×ˢ univ)
  periodic : ∀ t ∈ full L, ∀ x y, W t (x+2*Real.pi/f,y) = W t (x,y)
  bounded : ∀ n : ℕ, ∃ K : ℝ, ∀ t ∈ full L, ∀ z, ‖iteratedFDeriv ℝ n (W t) z‖ ≤ K

variable {W : Path} {L f : ℝ}

theorem WaveSmooth.smooth (h : WaveSmooth L f W) {t : ℝ} (ht : t ∈ full L) :
    ContDiff ℝ ∞ (W t) :=
  h.joint.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
    (fun _ => ⟨ht,trivial⟩)

namespace Reference

/-- The relative time derivative never enters the restriction to spatial jets. -/
theorem spatial_jets (hL : 0 < L)
    (h : ContDiffOn ℝ ∞ (Function.uncurry W) (full L ×ˢ univ)) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Point => iteratedFDeriv ℝ n (W z.1) z.2)
      (full L ×ˢ univ) := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ Point ℝ).symm.contDiff.comp_contDiffOn h
  | succ n ih =>
    let B : Point →L[ℝ] ℝ × Point := (0 : Point →L[ℝ] ℝ).prod (.id ℝ Point)
    have hu := (FirstMatrix.unique hL).prod (uniqueDiffOn_univ (E := Point))
    have hD := (ih.fderivWithin hu (m := ∞) (by simp)).clm_comp (contDiffOn_const (c := B))
    refine ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Point) ℝ).symm.contDiff
      |>.comp_contDiffOn hD).congr ?_
    rintro ⟨t,z⟩ hz
    have hd := (ih.differentiableOn (by simp) (t,z) hz).hasFDerivWithinAt
    have hf := hd.comp_hasFDerivAt z
      ((hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z))
      (Eventually.of_forall fun _ => ⟨hz.1,trivial⟩)
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, Function.comp_apply]
    exact congrArg _ hf.fderiv

theorem smooth_wave (hL : 0 < L) (hf : 0 < f)
    (h : ContDiffOn ℝ ∞ (Function.uncurry W) (full L ×ˢ univ))
    (hp : ∀ t ∈ full L, ∀ x y, W t (x+2*Real.pi/f,y) = W t (x,y))
    (hs : ∀ t ∈ full L, ∀ z : Point, 23/20 ≤ |z.2| → W t z = 0) :
    WaveSmooth L f W := by
  refine ⟨h,hp,?_⟩
  intro n
  let p := 2*Real.pi/f
  have hpos : 0 < p := div_pos Real.two_pi_pos hf
  have hc : IsCompact (full L ×ˢ (Icc 0 p ×ˢ Icc (-2:ℝ) 2)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn
    ((spatial_jets hL h n).continuousOn.mono (prod_mono_right (subset_univ _)))
  refine ⟨max K 0,?_⟩
  rintro t ht ⟨x,y⟩
  by_cases hy : |y| ≤ 2
  · have hper : Function.Periodic
        (fun X => iteratedFDeriv ℝ n (W t) (X,y)) p := by
      intro X
      change iteratedFDeriv ℝ n (W t) (X+p,y) = _
      rw [show (X+p,y) = (X,y) + (p,0) by simp,
        ← iteratedFDeriv_comp_add_right, show (fun z => W t (z + (p,0))) = W t from by
          funext ⟨u,v⟩; change W t (u+p,v+0) = _; rw [add_zero]; exact hp t ht u v]
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hpos x 0
    rw [zero_add] at hk
    rw [← hper.sub_zsmul_eq (x := x) k]
    exact (hK (t,x-k • p,y) ⟨ht,Ico_subset_Icc_self hk,abs_le.mp hy⟩).trans (le_max_left _ _)
  · have hzero : W t =ᶠ[𝓝 (x,y)] fun _ => 0 := by
      filter_upwards [(continuous_snd.abs.continuousAt.eventually
        (lt_mem_nhds (show (23:ℝ)/20 < |(x,y).2| from by dsimp; linarith)))] with z hz
      exact hs t ht z hz.le
    rw [(hzero.iteratedFDeriv ℝ n).eq_of_nhds]
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero,norm_zero]; exact le_max_right _ _
    | succ n => rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; exact le_max_right _ _

end Reference
end Gsqg.Plane.Seed
