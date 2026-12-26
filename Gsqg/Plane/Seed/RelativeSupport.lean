module

public import Gsqg.Plane.Seed.RelativeKernel
public import Gsqg.Plane.Seed.Plateau

/-!
# Stability in moving coordinates

A trajectory bound on the initial horizontal window controls the height
of the transported support. There is no reflection assumption on the
flow, and the error field is allowed linear growth away from the origin.
-/

@[expose] public section
noncomputable section

open Set Metric

namespace Gsqg.Plane.Seed
open Core (relativeK)

variable {δ α C T t B : ℝ} {q f : Field} {v Φ Ψ V w : Velocity}

structure Journey (α δ T : ℝ) (q f : Field) (v Φ Ψ : Velocity) : Prop where
  launch : Launch δ q f
  flow : Core.Motion T v Φ Ψ
  residual : ∀ t ∈ Icc 0 T, ∀ z, ‖v t z - relativeK α (q ∘ Ψ t) z‖ ≤ δ * (1 + ‖z‖)

theorem Launch.journey (hq : Launch δ q f) (hφ : Core.Motion T v Φ Ψ)
    (hV : ∀ t ∈ Icc 0 T, ∀ z, ‖V t z‖ ≤ δ * ‖z‖)
    (hw : ∀ t ∈ Icc 0 T, ∀ z, ‖w t z‖ ≤ δ)
    (hv : ∀ t ∈ Icc 0 T, v t = relativeK α (q ∘ Ψ t) + V t + w t) :
    Journey α δ T q f v Φ Ψ := by
  refine ⟨hq,hφ,?_⟩
  intro t ht z
  rw [hv t ht,Pi.add_apply,Pi.add_apply,add_assoc,add_sub_cancel_left]
  exact (norm_add_le _ _).trans ((add_le_add (hV t ht z) (hw t ht z)).trans_eq (by ring))

namespace Journey

section Height

variable (r : Journey α δ T q f v Φ Ψ)
include r

theorem band (ht : t ∈ Icc 0 T)
    (hs : ∀ y ∈ closedBall (0 : Point) (2 * δ⁻¹), 2 + ‖Φ t y - y‖ ≤ B) :
    Band B (q ∘ Ψ t) := by
  have hq := r.launch
  refine ⟨(r.flow.transported ht hq.seed.smooth hq.compact).1.continuous,
    fun z => hq.seed.range _, ?_⟩
  intro z hz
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

theorem speed (k : RelativeControl α C) (ht : t ∈ Icc 0 T) (hB : 1 ≤ B)
    (hl : Band B (q ∘ Ψ t)) (z : Point) :
    ‖v t z‖ ≤ δ * (1 + ‖z‖) + C * B :=
  (norm_le_norm_sub_add _ (relativeK α (q ∘ Ψ t) z)).trans
    (add_le_add (r.residual t ht z) (k.slab hB hl z))

theorem confined (k : RelativeControl α C) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Band (width C T) (q ∘ Ψ t) := by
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
    have hl := r.band hu h
    have hstart : δ * ‖y‖ ≤ 2 := by
      refine (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hd.le).trans_eq ?_
      rw [mul_left_comm, mul_inv_cancel₀ hd.ne', mul_one]
    have hmove := mul_le_of_le_one_left (norm_nonneg (Φ u y-y)) hδ
    have hrad := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (Φ u y) y) hd.le
    exact (r.speed k hu hR hl _).trans (by linarith only [hsize,hstart,hmove,hrad,hδ,hR])
  have he := weighted_envelope s g (fun _ _ => 1) (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ C+3)
    (fun _ _ _ _ => zero_lt_one) (fun _ _ _ _ _ _ => by norm_num) hi hb hder
  apply r.band ht
  intro y hy
  have := he t ht y hy
  simpa only [g, width, mul_one, show (2:ℝ) * 2 = 4 by norm_num] using this

end Height

open FirstStretch (time full)
variable {A D L R : ℝ} {W : Path}

section Comparison

theorem radial (r : Journey α δ T q f v Φ Ψ) (k : RelativeControl α C)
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

theorem weight (r : Journey α δ T q f v Φ Ψ) (k : RelativeControl α C)
    (ht : t ∈ Icc 0 T) {u : ℝ} (hu : u ∈ Icc 0 t) (y : Point) :
    1 + ‖Φ u y‖ ≤ distortion C T * (1 + ‖Φ t y‖) :=
  backward_weight (growth_pos k.positive T) ht hu (r.flow.trajectory y)
    (fun _ hs => r.radial k hs _)

theorem discrepancy (r : Journey α δ T q f v Φ Ψ) (k : RelativeControl α C)
    (ht : t ∈ Icc 0 T) (hR : δ ≤ R) {U : Field} (hu : Layer 2 U)
    (hc : Close R (q ∘ Ψ t) U) (z : Point) :
    ‖v t z - Local.K α U z‖ ≤ growth C T * R * (1 + ‖z‖) := by
  have hb := width_large k.positive r.flow.positive.le
  have hw := k.weighted (by linarith : 1 ≤ width C T) (r.launch.positive.le.trans hR)
    (r.confined k t ht) (hu.mono hb) hc z
  refine (norm_sub_le_norm_sub_add_norm_sub (v t z) (relativeK α (q ∘ Ψ t) z) _).trans
    ((add_le_add (r.residual t ht z) hw).trans ?_)
  unfold growth
  linarith only [mul_le_mul_of_nonneg_right hR (show 0 ≤ 1 + ‖z‖ by positivity)]

variable (r : Journey α δ (time L) q (W 0) v Φ Ψ)
  (k : RelativeControl α C) (m : Motion α A L W)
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

end Comparison

section Plateau

variable (r : Journey α δ (time L) q (W 0) v Φ Ψ)
  (k : RelativeControl α C) (m : Motion α A L W)
  (hA : 0 < A) (b : Budget C A D L δ)
include r k m hA b

/-- The constant in this bound is independent of L. This is essential for
the time Lipschitz estimate on the observation. -/
theorem far_speed (ht : t ∈ full L) (z : Point) (hz : 1/16 ≤ Kernel.radius z) :
    ‖v t z‖ ≤ speedBound C * ‖z‖ := by
  have hh : 1 ≤ 32 * ‖z‖ := by linarith only [hz,Kernel.radius_le z]
  have hp : 0 < 1+2*C := by have := k.positive; positivity
  have he := (r.velocity k m hA ht z).trans
    (mul_le_of_le_one_left (show 0 ≤ 1 + ‖z‖ by positivity) b.speed)
  have hw := k.plain (by norm_num) (m.layer t ht) z
  unfold speedBound
  exact (norm_le_norm_sub_add _ (Local.K α (W t) z)).trans (by
    linarith only [he, hw, mul_le_mul_of_nonneg_left hh hp.le])

/-- On the disk of radius three times 1/16 the full transported scalar is one. -/
theorem plateau_wide (ht : t ∈ full L) (z : Point) (hz : ‖z‖ ≤ 3/16) :
    q (Ψ t z) = 1 := by
  let y := Ψ t z
  have hT := r.flow.positive
  have hsub : Icc 0 t ⊆ full L := Icc_subset_Icc_right ht.2
  have hrad (s : ℝ) (hs : s ∈ Icc 0 t) :
      1 + ‖Φ s y‖ ≤ 2 * distortion C (time L) := by
    have he : Φ t y = z := r.flow.right t ht z
    have hr := r.weight k ht hs y
    rw [he] at hr
    exact hr.trans (by linarith only
      [mul_le_mul_of_nonneg_left (by linarith : 1 + ‖z‖ ≤ 2) (distortion_pos C (time L)).le])
  have hy := hrad 0 (left_mem_Icc.mpr ht.1)
  rw [r.flow.initial,id_eq] at hy
  have hsmall : ‖y‖ ≤ δ⁻¹ := (le_add_of_nonneg_left zero_le_one).trans (hy.trans b.radius)
  have hder (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (fun u => (Φ u y).2) (v s (Φ s y)).2 (Icc 0 t) s := by
    simpa using ((r.flow.trajectory y s (hsub hs)).mono hsub).hasFDerivWithinAt.snd.hasDerivWithinAt
  have hv (s : ℝ) (hs : s ∈ Ico 0 t) : ‖(v s (Φ s y)).2‖ ≤ 2 * (128 * time L)⁻¹ := by
    have hs' := Ico_subset_Icc_self hs
    have hu := hsub hs'
    let U := Local.K α (W s) (Φ s y)
    have herr : ‖v s (Φ s y) - U‖ ≤ (128 * time L)⁻¹ :=
      (r.velocity k m hA hu (Φ s y)).trans ((mul_le_mul_of_nonneg_left (hrad s hs')
        (mul_pos (impact_pos k.positive A (time L)) b.positive).le).trans b.vertical)
    have hsnd : ‖(v s (Φ s y)).2 - U.2‖ ≤ (128 * time L)⁻¹ :=
      (norm_snd_le (v s (Φ s y) - U)).trans herr
    have href : ‖U.2‖ ≤ (128 * time L)⁻¹ := m.vertical s hu _
    exact (norm_le_norm_sub_add _ U.2).trans (by linarith only [hsnd,href])
  have hinc := norm_image_sub_le_of_norm_deriv_le_segment' hder hv t (right_mem_Icc.mpr ht.1)
  rw [r.flow.initial,id_eq,show Φ t y = z from r.flow.right t ht z,
    sub_zero,Real.norm_eq_abs,abs_sub_comm] at hinc
  have hall : 2 * (128 * time L)⁻¹ * t ≤ 1/64 :=
    (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2 * (128 * time L)⁻¹)).trans_eq
      (by field_simp; ring)
  have hzz : |z.2| ≤ 3/16 := (norm_snd_le z).trans hz
  have hyy : |y.2| ≤ 17/20 := by
    linarith only [hinc,hall,hzz,abs_sub_abs_le_abs_sub y.2 z.2]
  exact (r.launch.agree y hsmall).trans (m.plateau 0 (left_mem_Icc.mpr hT.le) y hyy)

/-- The smaller disk used by the first-stage observations. -/
theorem plateau (ht : t ∈ full L) (z : Point) (hz : ‖z‖ ≤ 1/8) :
    q (Ψ t z) = 1 :=
  r.plateau_wide k m hA b ht z (hz.trans (by norm_num))

end Plateau
end Journey
end Gsqg.Plane.Seed
