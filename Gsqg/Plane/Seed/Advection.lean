module

public import Gsqg.Plane.Seed.Cutoff
public import Gsqg.Plane.Seed.Envelope
public import Gsqg.Plane.Core.Tail

/-!
# Vertical support during the perturbed evolution

Only particles starting in the initial support enter the first estimate.
The external field has size at most δ times the radius of a particle, and
the initial horizontal radius is twice the reciprocal of δ.
-/

@[expose] public section
noncomputable section

open Set Filter Metric Real
open scoped ContDiff

namespace Gsqg.Plane.Seed

variable {δ α C T t B : ℝ} {q f : Field} {v Φ Ψ V w : Velocity}

structure Run (α δ T : ℝ) (q f : Field) (v Φ Ψ : Velocity) : Prop where
  launch : Launch δ q f
  flow : Core.Flow T v Φ Ψ
  residual : ∀ t ∈ Icc 0 T, ∀ z, ‖v t z - Local.K α (q ∘ Ψ t) z‖ ≤ δ * (1 + ‖z‖)

theorem Launch.run (hq : Launch δ q f) (hφ : Core.Flow T v Φ Ψ)
    (hV : Core.Background C δ T V)
    (hw : ∀ t ∈ Icc 0 T, ∀ z, ‖w t z‖ ≤ δ)
    (hv : ∀ t ∈ Icc 0 T, v t = Local.K α (q ∘ Ψ t) + V t + w t) :
    Run α δ T q f v Φ Ψ := by
  refine ⟨hq,hφ,?_⟩
  intro t ht z
  rw [hv t ht,Pi.add_apply,Pi.add_apply,add_assoc,add_sub_cancel_left]
  exact (norm_add_le _ _).trans ((add_le_add (hV.small t ht z) (hw t ht z)).trans_eq (by ring))

def width (C T : ℝ) := 4 * exp (2 * (C+3) * T)

theorem width_large (hC : 0 < C) (hT : 0 ≤ T) : 2 ≤ width C T := by
  have h := one_le_exp (show 0 ≤ 2 * (C+3) * T by positivity)
  unfold width
  linarith

namespace Run

variable (r : Run α δ T q f v Φ Ψ)
include r

theorem layer (ht : t ∈ Icc 0 T)
    (hs : ∀ y ∈ closedBall (0 : Point) (2 * δ⁻¹), 2 + ‖Φ t y - y‖ ≤ B) :
    Layer B (q ∘ Ψ t) := by
  have hq := r.launch
  refine ⟨((r.flow.transported ht hq.seed.smooth hq.compact).1.continuous),
    fun z => hq.seed.range _, ?_, ?_⟩
  · intro z hz
    change q (Ψ t z) = 0
    by_contra h
    have hmem : Ψ t z ∈ closedBall (0 : Point) (2 * δ⁻¹) :=
      mem_closedBall_zero_iff.mpr (le_of_not_ge fun hy => h (hq.seed.support _ hy))
    have h₂ : |(Ψ t z).2| < 2 := lt_of_not_ge fun hy => h (hq.narrow.support _ hy)
    have h₃ := hs _ hmem
    rw [r.flow.right t ht z] at h₃
    have h₄ : |z.2 - (Ψ t z).2| ≤ ‖z - Ψ t z‖ := by
      simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (z - Ψ t z)
    linarith only [h₂,h₃,h₄,hz,abs_sub_abs_le_abs_sub z.2 (Ψ t z).2]
  · intro z
    have ho : Ψ t (-z) = -(Ψ t z) := by
      apply (r.flow.left t ht).injective
      rw [r.flow.right t ht, r.flow.forward_odd t ht, r.flow.right t ht]
    simp only [Function.comp_apply,ho,hq.seed.even]

theorem speed (k : KernelControl α C) (ht : t ∈ Icc 0 T) (hB : 1 ≤ B)
    (hl : Layer B (q ∘ Ψ t)) (z : Point) :
    ‖v t z‖ ≤ δ * (1 + ‖z‖) + C * B :=
  (norm_le_norm_sub_add _ (Local.K α (q ∘ Ψ t) z)).trans
    (add_le_add (r.residual t ht z) (k.slab hB hl z))

theorem confined (k : KernelControl α C) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Layer (width C T) (q ∘ Ψ t) := by
  let s := closedBall (0 : Point) (2 * δ⁻¹)
  let g := fun u y => Φ u y - y
  have hd := r.launch.positive
  have hδ : δ ≤ 1 := r.launch.small.trans (by norm_num)
  have hh : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ s) :=
    (r.flow.forward.continuousOn.mono
      (show Icc 0 T ×ˢ s ⊆ Local.Slab T from fun _ h => ⟨h.1,trivial⟩)).sub continuousOn_snd
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Point) (2 * δ⁻¹))).exists_bound_of_continuousOn hh
  have hC := k.positive
  have hb (u : ℝ) (hu : u ∈ Icc 0 T) (y : Point) (hy : y ∈ s) :
      2 + ‖g u y‖ ≤ (2 + M) * 1 := by
    rw [mul_one]
    exact add_le_add_right (hM (u,y) ⟨hu,hy⟩) _
  have hi (y : Point) (_ : y ∈ s) : 2 + ‖g 0 y‖ ≤ 2 * 1 := by
    simp [g,r.flow.initial]
  have hder (u : ℝ) (hu : u ∈ Icc 0 T) (R : ℝ) (_ : 0 ≤ R)
      (h : ∀ y ∈ s, 2 + ‖g u y‖ ≤ R * 1) (y : Point) (hy : y ∈ s) :
      ∃ d, HasDerivWithinAt (fun a => g a y) d (Icc 0 T) u ∧
        ‖d‖ ≤ (C+3) * R * 1 := by
    refine ⟨v u (Φ u y), (r.flow.trajectory y u hu).sub_const y, ?_⟩
    simp only [g, mul_one] at h
    have hsize := h y hy
    have hR : 1 ≤ R := by linarith [norm_nonneg (Φ u y-y)]
    have hl := r.layer hu h
    have hstart : δ * ‖y‖ ≤ 2 := by
      refine (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hd.le).trans_eq ?_
      rw [mul_left_comm, mul_inv_cancel₀ hd.ne', mul_one]
    have hmove := mul_le_of_le_one_left (norm_nonneg (Φ u y-y)) hδ
    have hrad := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (Φ u y) y) hd.le
    exact (r.speed k hu hR hl _).trans (by linarith only [hsize,hstart,hmove,hrad,hδ,hR])
  have he := weighted_envelope s g (fun _ _ => 1) (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ C+3)
    (fun _ _ _ _ => zero_lt_one) (fun _ _ _ _ _ _ => by norm_num) hi hb hder
  apply r.layer ht
  intro y hy
  have := he t ht y hy
  simpa only [g, width, mul_one, show (2:ℝ) * 2 = 4 by norm_num] using this

end Run
end Gsqg.Plane.Seed
