module

public import Gsqg.Plane.Seed.MotionDefs
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Cutting off only the initial wave

The discrepancy of the initial values in the linear weight is bounded by
the reciprocal of the horizontal radius. The narrow vertical support is
unchanged by this operation.
-/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace Gsqg.Plane.Seed

variable {δ α A L B D : ℝ} {q f : Field} {W : Path}

theorem Layer.mono (h : Layer B q) (hBD : B ≤ D) : Layer D q :=
  { h with support := fun z hz => h.support z (hBD.trans hz) }

theorem unit_sub {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |x-y| ≤ 1 := by
  exact abs_le.mpr ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩

/-- One smooth even horizontal cutoff, independent of every scale. -/
def taper : ContDiffBump (0 : ℝ) := ⟨1,2,zero_lt_one,one_lt_two⟩

/-- A prepared scalar with cutoff radius δ⁻¹. -/
structure Launch (δ : ℝ) (q f : Field) : Prop where
  positive : 0 < δ
  small : δ ≤ 1/2
  seed : Core.Seed (2 * δ⁻¹) q
  narrow : Layer 2 q
  close : Close δ q f
  agree : ∀ z : Point, ‖z‖ ≤ δ⁻¹ → q z = f z
  profile : ∀ z : Point, q z = taper (δ * z.1) * f z

theorem Launch.compact (h : Launch δ q f) : HasCompactSupport q :=
  HasCompactSupport.intro (isCompact_closedBall 0 (2 * δ⁻¹))
    (fun z hz => h.seed.support z (le_of_not_ge fun hu => hz (mem_closedBall_zero_iff.mpr hu)))

theorem Motion.launch (h : Motion α A L W) (hL : 0 < L)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    ∃ q, Launch δ q (W 0) := by
  have ht : 0 ∈ FirstStretch.full L :=
    left_mem_Icc.mpr (by unfold FirstStretch.time; positivity)
  have hw := h.layer 0 ht
  have hi : 2 ≤ δ⁻¹ := (le_inv_comm₀ (by norm_num) hd).mpr (by norm_num; exact hd')
  let χ : ContDiffBump (0 : ℝ) := ⟨δ⁻¹,2*δ⁻¹,by positivity,by linarith⟩
  have hχ (x : ℝ) : χ x = taper (δ * x) := by
    rw [χ.apply, taper.apply]
    simp only [χ,taper, mul_div_cancel_right₀ _ (inv_ne_zero hd.ne'), div_one, inv_inv,
      inv_one, sub_zero, smul_eq_mul, one_mul]
  let u := fun z : Point => χ z.1 * W 0 z
  have hs : ContDiff ℝ ∞ u := (χ.contDiff.comp contDiff_fst).mul h.initial
  have hr (z : Point) : u z ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg χ.nonneg (hw.range z).1,
      (mul_le_of_le_one_left (hw.range z).1 χ.le_one).trans (hw.range z).2⟩
  have he (z : Point) : u (-z) = u z := by
    rw [show u (-z) = χ (-z.1) * W 0 (-z) from rfl, χ.neg, hw.even]
  have hy (z : Point) (hz : 2 ≤ |z.2|) : u z = 0 := by
    unfold u
    rw [hw.support z hz, mul_zero]
  have hc (z : Point) (hz : 2 * δ⁻¹ ≤ ‖z‖) : u z = 0 := by
    rw [Prod.norm_def] at hz
    rcases le_max_iff.mp hz with hx|hx
    · unfold u
      rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx), zero_mul]
    · exact hy z ((show 2 ≤ 2 * δ⁻¹ by linarith).trans hx)
  have hag (z : Point) (hz : ‖z‖ ≤ δ⁻¹) : u z = W 0 z := by
    have hx : z.1 ∈ closedBall 0 χ.rIn :=
      mem_closedBall_zero_iff.mpr ((norm_fst_le z).trans hz)
    unfold u
    rw [χ.one_of_mem_closedBall hx, one_mul]
  have hp : ∀ᶠ z : Point in 𝓝 0, u z = 1 := by
    filter_upwards [ball_mem_nhds (0 : Point) (show (0:ℝ) < 1/2 by norm_num)] with z hz
    have hz' := (mem_ball_zero_iff.mp hz).le
    rw [hag z (hz'.trans (by linarith))]
    exact h.plateau 0 ht z ((norm_snd_le z).trans (hz'.trans (by norm_num)))
  refine ⟨u,hd,hd',⟨by linarith, hs, he, hr, hc, hp⟩,⟨hs.continuous,hr,hy,he⟩,?_,hag,
    fun z => congrArg (· * W 0 z) (hχ z.1)⟩
  intro z
  by_cases hz : ‖z‖ ≤ δ⁻¹
  · rw [hag z hz, sub_self, abs_zero]
    positivity
  · have hb : 1 ≤ δ * ‖z‖ := by
      rw [← mul_inv_cancel₀ hd.ne', mul_le_mul_iff_right₀ hd]
      exact le_of_not_ge hz
    exact (unit_sub (hr z) (hw.range z)).trans (hb.trans (by linarith))

end Gsqg.Plane.Seed
