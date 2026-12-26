module

public import Gsqg.Plane.Seed.Stability

/-!
# The recovered constant patch

The vertical displacement of the reference wave is small on the whole
time interval. Linear growth of the true velocity bounds the initial
radius of any particle that ends in the central patch.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace Gsqg.Plane.Seed
open FirstStretch (full time error)

variable {α A C D L δ t : ℝ} {W : Path} {q : Field} {v Φ Ψ : Velocity}

/-- The same δ controls the reciprocal cutoff radius and the two small
velocity errors. D is the constant in the external analytic bounds. -/
structure Budget (C A D L δ : ℝ) : Prop where
  positive : 0 < δ
  half : δ ≤ 1/2
  radius : 2 * distortion C (time L) ≤ δ⁻¹
  speed : impact C A (time L) * δ ≤ 1
  vertical : impact C A (time L) * δ * (2 * distortion C (time L)) ≤ (128 * time L)⁻¹
  observe : (C * width C (time L) * gain C A (time L) + D^2) * δ ≤ error L / 4

theorem budget (C A D : ℝ) (hL : 0 < L) : ∀ᶠ δ : ℝ in 𝓝[>] 0, Budget C A D L δ := by
  have ht : 0 < time L := by unfold time; positivity
  have he : 0 < error L := Real.exp_pos _
  have hs (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ δ : ℝ in 𝓝[>] 0, a * δ ≤ b := by
    have h : Tendsto (fun x : ℝ => a*x) (𝓝[>] 0) (𝓝 (a*0)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul a
    exact h.eventually (ge_mem_nhds (by simpa using hb : a * 0 < b))
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  filter_upwards [hp,hs 1 (by norm_num : (0:ℝ) < 1/2),
    hs (2 * distortion C (time L)) zero_lt_one,
    hs (impact C A (time L)) zero_lt_one,
    hs (impact C A (time L) * (2 * distortion C (time L)))
      (by positivity : 0 < (128 * time L)⁻¹),
    hs (C * width C (time L) * gain C A (time L) + D^2)
      (by positivity : 0 < error L / 4)] with δ hd hhalf hr hv hu ho
  exact ⟨hd,by simpa using hhalf,by rwa [← one_div, le_div_iff₀ hd],hv,by rwa [mul_right_comm],ho⟩

def speedBound (C : ℝ) := 32 * (1 + 2*C) + 1

theorem speedBound_pos (hC : 0 < C) : 0 < speedBound C := by
  unfold speedBound
  positivity

namespace Run

variable (r : Run α δ (time L) q (W 0) v Φ Ψ)
  (k : KernelControl α C) (m : Motion α A L W)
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
  have hw := k.slab (by norm_num) (m.layer t ht) z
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

end Run
end Gsqg.Plane.Seed
