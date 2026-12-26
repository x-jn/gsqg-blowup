module

public import Gsqg.Plane.Recovery.TimePath
public import Gsqg.Plane.Recovery.OldKernel
public import Gsqg.Plane.Core.Tail
public import Gsqg.Plane.Seed.MotionTransport
public import Gsqg.OldStrips

/-!
# Time increments of a centered planar integral

Pull the integral back to the labels at time zero. A label at which the
density differs from one stays outside the instantaneous plateau, so the
path estimate applies there. The majorant is the pullback of a radial
tail. Its mass uses area preservation only at the left endpoint.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Recovery.Time

open Set MeasureTheory MovingFrame
open scoped ContDiff

variable {α A S B R : ℝ} {r : ℝ → ℝ} {Φ Ψ u : Velocity} {f : Field}

private theorem scalar_control (hf : ∀ z, f z ∈ Icc (0 : ℝ) 1)
    (x : Point) (m : Mat) : ‖(f x-1) • m‖ ≤ ‖m‖ := by
  rw [norm_smul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [(hf x).1, (hf x).2]

private theorem outside (flow : Core.Motion S u Φ Ψ) (hr : ∀ t ∈ Icc 0 S, 0 < r t)
    (hp : ∀ t ∈ Icc 0 S, ∀ z, Kernel.radius z < 2*r t → f (Ψ t z) = 1)
    {x : Point} (hx : f x ≠ 1) {t : ℝ} (ht : t ∈ Icc 0 S) :
    r t < ‖Φ t x‖ ∧ r t ≤ Kernel.radius (Φ t x) ∧ Φ t x ≠ 0 := by
  have h : 2*r t ≤ Kernel.radius (Φ t x) := by
    by_contra! h
    apply hx
    simpa only [flow.left t ht x] using hp t ht (Φ t x) h
  have hpos := hr t ht
  have hlt : r t < ‖Φ t x‖ := by linarith only [h, hpos, OldStrips.radius_le (Φ t x)]
  exact ⟨hlt, by linarith only [h, hpos], norm_pos_iff.mp (hpos.trans hlt)⟩

/-- A rate for an integral with a matrix kernel singular only at zero.
The inner constant part of the scalar is removed before taking the integral. -/
theorem integral_rate_motion (ha : 0 < α) (hA : 0 ≤ A)
    {g : Point → Mat} (hgm : Measurable g)
    (hgb : ∀ z, z ≠ 0 → ‖g z‖ ≤ A * ‖z‖ ^ (-2-α))
    (hgd : ∀ z, z ≠ 0 → DifferentiableAt ℝ g z ∧
      ‖fderiv ℝ g z‖ ≤ A * ‖z‖ ^ (-3-α))
    (flow : Core.Motion S u Φ Ψ) (hB : 0 ≤ B)
    (hr : ∀ t ∈ Icc 0 S, 0 < r t ∧ r t ^ (-α) ≤ R)
    (hf : Continuous f) (hb : ∀ z, f z ∈ Icc (0 : ℝ) 1)
    (hp : ∀ t ∈ Icc 0 S, ∀ z, Kernel.radius z < 2*r t → f (Ψ t z) = 1)
    (hv : ∀ t ∈ Icc 0 S, ∀ z, r t ≤ Kernel.radius z → ‖u t z‖ ≤ B * ‖z‖)
    {M : ℝ → Mat}
    (hM : ∀ t ∈ Icc 0 S, M t = ∫ z : Point, (f (Ψ t z) - 1) • g (0-z)) :
    ∀ t ∈ Icc 0 S, ∀ s ∈ Icc 0 S, ‖M t - M s‖ ≤
      (A * (1/2 : ℝ) ^ (-2-α) * (8/α)) * B * R * |t-s| := by
  let I (t : ℝ) (x : Point) := (f x - 1) • g (-(Φ t x))
  let L (t : ℝ) (x : Point) := Kernel.tail α (r t) (Φ t x)
  have ho {x : Point} (hx : f x ≠ 1) {t : ℝ} (ht : t ∈ Icc 0 S) :=
    outside flow (fun a h => (hr a h).1) hp hx ht
  have he {x : Point} (hx : f x ≠ 1) {t : ℝ} (ht : t ∈ Icc 0 S) :
      L t x = ‖Φ t x‖ ^ (-2-α) := by
    exact indicator_of_mem (show ‖Φ t x‖ ∈ Ioi (r t) from (ho hx ht).1) _
  have hL (t : ℝ) (ht : t ∈ Icc 0 S) : Integrable (L t) :=
    (flow.preserving t ht).integrable_comp_of_integrable (Kernel.tail_integral ha (hr t ht).1).1
  have hI (t : ℝ) (ht : t ∈ Icc 0 S) : Integrable (I t) := by
    have hm : Measurable (I t) :=
      (hf.measurable.sub measurable_const).smul (hgm.comp (flow.preserving t ht).measurable.neg)
    apply ((hL t ht).const_mul A).mono' hm.aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    change ‖(f x-1) • g (-(Φ t x))‖ ≤ A * L t x
    by_cases hx : f x = 1
    · rw [hx, sub_self, zero_smul, norm_zero]
      exact mul_nonneg hA (Kernel.tail_nonneg _ _ _)
    · rw [he hx ht]
      refine (scalar_control hb x _).trans ?_
      simpa only [norm_neg] using hgb _ (neg_ne_zero.mpr (ho hx ht).2.2)
  have hemb (t : ℝ) (ht : t ∈ Icc 0 S) : MeasurableEmbedding (Φ t) :=
    (flow.homeomorph ht).measurableEmbedding
  have hchange (t : ℝ) (ht : t ∈ Icc 0 S) : M t = ∫ x, I t x := by
    rw [hM t ht, ← (flow.preserving t ht).integral_comp (hemb t ht)]
    simp only [I, flow.left t ht _, zero_sub]
  apply global_rate (B := B)
  intro s hs t ht hst hshort
  let D := A * (1/2 : ℝ) ^ (-2-α) * B * (t-s)
  have hD : 0 ≤ D := mul_nonneg (by positivity) (sub_nonneg.mpr hst)
  have hsub : Icc s t ⊆ Icc 0 S := Icc_subset_Icc hs.1 ht.2
  have hi (x : Point) : ‖I t x - I s x‖ ≤ D * L s x := by
    unfold I
    rw [← smul_sub (f x - 1) (g (-(Φ t x))) (g (-(Φ s x)))]
    by_cases hx : f x = 1
    · rw [hx, sub_self, zero_smul, norm_zero]
      exact mul_nonneg hD (Kernel.tail_nonneg _ _ _)
    · rw [he hx hs]
      refine (scalar_control hb x _).trans ?_
      exact path_rate ha hA hB hgd hst hshort
        (y := fun a => Φ a x) (v := fun a => u a (Φ a x))
        (fun a h => (flow.trajectory x a (hsub h)).mono hsub)
        (fun a h => hv a (hsub h) _ (ho hx (hsub h)).2.1)
        (fun a h => (ho hx (hsub h)).2.2)
  have hl : (∫ x, L s x) = 8 / α * r s ^ (-α) :=
    ((flow.preserving s hs).integral_comp (hemb s hs) (Kernel.tail α (r s))).trans
      (Kernel.tail_integral ha (hr s hs).1).2
  rw [hchange t ht, hchange s hs, ← integral_sub (hI t ht) (hI s hs)]
  refine (norm_integral_le_of_norm_le ((hL s hs).const_mul D) (ae_of_all _ hi)).trans ?_
  rw [integral_const_mul, hl]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hr s hs).2 (by positivity : 0 ≤ 8 / α)) hD).trans_eq
      (by unfold D; ring)

/-- The symmetric flow is a special case of the same integral estimate. -/
theorem integral_rate (ha : 0 < α) (hA : 0 ≤ A)
    {g : Point → Mat} (hgm : Measurable g)
    (hgb : ∀ z, z ≠ 0 → ‖g z‖ ≤ A * ‖z‖ ^ (-2-α))
    (hgd : ∀ z, z ≠ 0 → DifferentiableAt ℝ g z ∧
      ‖fderiv ℝ g z‖ ≤ A * ‖z‖ ^ (-3-α))
    (flow : Core.Flow S u Φ Ψ) (hB : 0 ≤ B)
    (hr : ∀ t ∈ Icc 0 S, 0 < r t ∧ r t ^ (-α) ≤ R)
    (hf : Continuous f) (hb : ∀ z, f z ∈ Icc (0 : ℝ) 1)
    (hp : ∀ t ∈ Icc 0 S, ∀ z, Kernel.radius z < 2*r t → f (Ψ t z) = 1)
    (hv : ∀ t ∈ Icc 0 S, ∀ z, r t ≤ Kernel.radius z → ‖u t z‖ ≤ B * ‖z‖)
    {M : ℝ → Mat}
    (hM : ∀ t ∈ Icc 0 S, M t = ∫ z : Point, (f (Ψ t z) - 1) • g (0-z)) :
    ∀ t ∈ Icc 0 S, ∀ s ∈ Icc 0 S, ‖M t - M s‖ ≤
      (A * (1/2 : ℝ) ^ (-2-α) * (8/α)) * B * R * |t-s| :=
  integral_rate_motion ha hA hgm hgb hgd flow.toMotion hB hr hf hb hp hv hM

/-- Bounds for the matrix kernel and its first derivative in the product norm. -/
theorem matrix_kernel (ha : 0 < α) (hu : α < 1) :
    ∃ A : ℝ, 0 < A ∧
      (∀ z : Point, z ≠ 0 → ‖fderiv ℝ (HeatAnalytic.plane α) z‖ ≤ A * ‖z‖ ^ (-2-α)) ∧
      (∀ z : Point, z ≠ 0 → DifferentiableAt ℝ (fderiv ℝ (HeatAnalytic.plane α)) z ∧
        ‖fderiv ℝ (fderiv ℝ (HeatAnalytic.plane α)) z‖ ≤ A * ‖z‖ ^ (-3-α)) := by
  obtain ⟨C, hC, h⟩ := Old.plane_bounds ha hu
  refine ⟨max (C^2) (C^3 * 2), by positivity, ?_, ?_⟩
  · intro z hz
    have h₁ := h z hz 1
    rw [norm_iteratedFDeriv_one, show -1-α-((1:ℕ):ℝ) = -2-α by push_cast; ring] at h₁
    refine h₁.trans (mul_le_mul ?_ ?_ (Real.rpow_nonneg (Kernel.radius_pos hz).le _)
      (by positivity))
    · simpa only [Nat.factorial_one, Nat.cast_one, mul_one] using
        (le_max_left (C^2) (C^3 * 2))
    · exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz)
        (Kernel.norm_le_radius z) (by linarith)
  · intro z hz
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ (HeatAnalytic.plane α)) z :=
      (Old.plane_smooth α hz).fderiv_right (by simp)
    refine ⟨hd.differentiableAt (by simp), ?_⟩
    have h₂ := h z hz 2
    rw [show (2 : ℕ) = 1+1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one,
      show -1-α-((1+1:ℕ):ℝ) = -3-α by push_cast; ring] at h₂
    refine h₂.trans (mul_le_mul ?_ ?_ (Real.rpow_nonneg (Kernel.radius_pos hz).le _)
      (by positivity))
    · simpa only [show (1+1 : ℕ).factorial = 2 from rfl, Nat.cast_ofNat] using
        (le_max_right (C^2) (C^3 * 2))
    · exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz)
        (Kernel.norm_le_radius z) (by linarith)

end Gsqg.Plane.Recovery.Time
