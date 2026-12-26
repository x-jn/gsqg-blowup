module

public import Gsqg.Plane.Recovery.OldGeneralFrame
public import Gsqg.Plane.Recovery.OffsetField
public import Gsqg.Plane.Recovery.FarSplit
public import Gsqg.Plane.Core.General.Packets

/-!
# Joint continuity of the old field in material coordinates

The forward flow carries the initial common support into a fixed compact
ball locally in the parameters and time. The relative velocity subtracts the value at the same
trial and time. The shift is applied only after subtraction of the
observed linear part in the moving frame.
-/

@[expose] public section
noncomputable section

open Set Metric Real MeasureTheory

namespace Gsqg.Plane.Recovery.Offset
open Core.General (Scene Space)
open Core.Terminal (joint)
open StripSpace (Parameters)

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

variable {p : Core.Plan} {a : Parameters} {n : ℕ} {d : Scene p a} {A : Set (Space p a)}

private theorem prefix_inputs (d : Scene p a) (hr : p.Ready a) (n : ℕ) :
    Continuous (fun z : Space p a × Point => Core.General.prefixField d.q d.σ z.1 n z.2) ∧
    ∃ K : Set Point, IsCompact K ∧ ∀ x : Space p a, ∀ y,
      Core.General.prefixField d.q d.σ x n y ≠ 0 → y ∈ K := by
  obtain ⟨hs,hc⟩ := d.seed.scaled_regular a.α d.scale
  refine ⟨(hs.continuous.comp continuous_snd).add (hr.block_continuous n),
    ⟨_,hc.isCompact.union (isCompact_closedBall (0 : Point) (π/2)),?_⟩⟩
  intro x y hy
  by_cases h : Core.scaledSeed a.α d.σ d.q y = 0
  · right
    refine mem_closedBall_zero_iff.mpr (hr.block_support x n y fun he => hy ?_)
    rw [Core.General.prefixField,h,he,add_zero]
  · exact Or.inl (subset_closure h)

/-- The tube lemma gives a common support near any parameter, without
requiring compactness of the whole space of trials. -/
private theorem transported_K {X : Type*} [TopologicalSpace X] {α : ℝ}
    {g : X → Field} {Φ : X × Point → Point} {K : Set Point}
    (ha : 0 < α) (hu : α < 1)
    (hg : Continuous (fun z : X × Point => g z.1 z.2)) (hΦ : Continuous Φ)
    (hK : IsCompact K) (hsub : ∀ x y, g x y ≠ 0 → ∃ z ∈ K, Φ (x,z) = y) :
    Continuous (fun z : X × Point => Local.K α (g z.1) z.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨R,hR⟩ := (((isCompact_singleton (x := p.1)).prod hK).image hΦ).isBounded.subset_ball 0
  obtain ⟨u,v,ho,_,hp,hv,hm⟩ := generalized_tube_lemma (isCompact_singleton (x := p.1))
    hK (isOpen_ball.preimage hΦ) (image_subset_iff.mp hR)
  have hs (x : X) (hx : x ∈ u) (y : Point) (hy : g x y ≠ 0) :
      y ∈ closedBall (0 : Point) R := by
    obtain ⟨z,hz,rfl⟩ := hsub x y hy
    exact ball_subset_closedBall (show Φ (x,z) ∈ ball 0 R from hm (mk_mem_prod hx (hv hz)))
  have hc : ContinuousOn (fun z : X × Point => Local.K α (g z.1) z.2) (u ×ˢ univ) := by
    simp only [K_eq]
    exact continuousOn_convolution_right_with_param
      (ContinuousLinearMap.lsmul ℝ ℝ (E := Point)).flip (s := u) (g := g)
      (isCompact_closedBall 0 R) (fun x y hx hy => by_contra fun hn => hy (hs x hx y hn))
      (Far.plane_local ha hu) hg.continuousOn
  exact hc.continuousAt ((ho.prod isOpen_univ).mem_nhds
    (mk_mem_prod (singleton_subset_iff.mp hp) (mem_univ _)))

theorem continuous_prefixFieldVelocity (d : Scene p a) (hr : p.Ready a) (n : ℕ) :
    Continuous (fun z : (Space p a × p.I) × Point =>
      prefixFieldVelocity d z.1.1 z.1.2 n z.2) := by
  obtain ⟨hc,K,hK,hsub⟩ := prefix_inputs d hr n
  let g := fun z : Space p a × p.I =>
    Core.General.prefixField d.q d.σ z.1 n ∘ d.family.Ψ z.1 z.2
  have hg : Continuous (fun z : (Space p a × p.I) × Point => g z.1 z.2) :=
    hc.comp (continuous_fst.fst.prodMk (joint d.family.Ψ d.family.continuous_Ψ))
  have h := transported_K (g := g) hr.box.αpos hr.box.αlt hg
    (joint d.family.Φ d.family.continuous_Φ) hK (fun z y hy =>
      ⟨d.family.Ψ z.1 z.2 y,hsub z.1 _ hy,(d.family.flow z.1).right _ z.2.property y⟩)
  have h0 := h.comp ((continuous_fst (Y := Point)).prodMk (continuous_const (y := (0 : Point))))
  exact (h.sub h0).add (joint d.family.V d.family.continuous_V)

namespace FieldContinuous

variable (hr : p.Ready a) (hj : d.JointM) (s : d.Stage n A)

include hr hj

theorem old_joint :
    Continuous (fun z : (A × p.I) × Point => old d z.1.1.val (s.frame z.1.1) z.1.2 z.2) := by
  have hA := matrix_A hr hj s
  have h := (continuous_prefixFieldVelocity d hr n).comp
    ((continuous_fst.fst.subtypeVal.prodMk continuous_fst.snd).prodMk hA)
  exact ((matrix_B hr hj s).comp continuous_fst).clm_apply
    (h.sub (((hj.on_set n A).comp continuous_fst).clm_apply hA))

theorem old_shift_joint :
    Continuous (fun z : (A × p.I) × Point =>
      old d z.1.1.val (s.frame z.1.1) z.1.2 (z.2 - s.shift z.1.1 z.1.2)) :=
  (old_joint hr hj s).comp
    (continuous_fst.prodMk (continuous_snd.sub ((shift_joint s).comp continuous_fst)))

end FieldContinuous
end Gsqg.Plane.Recovery.Offset
