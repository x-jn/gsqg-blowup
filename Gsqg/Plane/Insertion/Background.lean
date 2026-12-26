module

public import Gsqg.Plane.Insertion.Flatten

/-!
# A small exterior strain for the flattened background

The bound is uniform in the length. We never bound the whole normalized
background by a constant independent of the length.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace Gsqg.Plane.Insertion

open Spatial Frequency Exterior

variable {α R δ N ε : ℝ} {f χ : Data}

/-- The cutoff equals one up to 5R and vanishes beyond 10R. -/
def cutoff (hR : 0 < R) : Data := bumpData (core (show 0 < 5*R by positivity))

theorem cutoff_central (hR : 0 < R) : Central (cutoff hR) := bump_central _

theorem cutoff_unit (hR : 0 < R) {z : E} (hz : ‖z‖ ≤ 5*R) : cutoff hR z = 1 :=
  core_one _ hz

theorem cutoff_range (hR : 0 < R) (z : E) : 0 ≤ cutoff hR z ∧ cutoff hR z ≤ 1 :=
  ⟨(core (show 0 < 5*R by positivity)).nonneg, (core (show 0 < 5*R by positivity)).le_one⟩

theorem cutoff_zero (hR : 0 < R) {z : E} (hz : 10 * R ≤ ‖z‖) : cutoff hR z = 0 := by
  apply (core (show 0 < 5*R by positivity)).zero_of_le_dist
  rw [dist_zero_right]
  change 2 * (5*R) ≤ ‖z‖
  linarith

def flatPart (α N : ℝ) (hδ : 0 < δ) (χ f : Data) : Data :=
  background α N hδ f - window χ (background α N hδ f)

theorem bg_central (α : ℝ) (hN : 0 < N) (hδ : 0 < δ) (hf : Central f) :
    Central (background α N hδ f) := by
  intro x
  rw [background_apply α hN, background_apply α hN, smul_neg, hf]

theorem central_sub {u v : Data} (hu : Central u) (hv : Central v) : Central (u-v) := by
  intro x
  change u (-x) - v (-x) = u x - v x
  rw [hu, hv]

theorem flatPart_center (α N : ℝ) (hδ : 0 < δ) (χ f : Data) :
    flatPart α N hδ χ f 0 = background α N hδ f 0 := by
  change background α N hδ f 0 - window χ (background α N hδ f) 0 = _
  rw [window_apply, sub_self, zero_mul, sub_zero]

theorem flatPart_osc (α N : ℝ) (hδ : 0 < δ) (χ f : Data) (x : E) :
    flatPart α N hδ χ f x - flatPart α N hδ χ f 0 =
      (background α N hδ f x - background α N hδ f 0) * (1 - χ x) := by
  rw [flatPart_center]
  change (background α N hδ f x - window χ (background α N hδ f) x) - _ = _
  rw [window_apply]
  ring

/-- The positive derivatives needed by the first-order product estimate
have a common bound, including the fixed transition annulus. -/
theorem jet_le (α : ℝ) (hN : 0 < N) (hδ : 0 < δ) (hd : δ ≤ 1)
    (f : Data) {B : ℝ} (hB : ∀ k ∈ Finset.Icc 1 2, SchwartzMap.seminorm ℝ 0 k f ≤ B)
    (i : ℕ) (hi : i ∈ Finset.Icc 1 2) (x : E) :
    ‖iteratedFDeriv ℝ i (background α N hδ f : E → ℝ) x‖ ≤
      δ * (B / (N * δ ^ α)) := by
  have hp : δ ^ i ≤ δ := by
    simpa using pow_le_pow_of_le_one hδ.le hd (Finset.mem_Icc.mp hi).1
  rw [background_jet α hN, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.rpow_sub hδ, Real.rpow_natCast]
  calc
    _ ≤ (δ / δ ^ α / N) * B :=
      mul_le_mul (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hp
          (by positivity)) hN.le)
        ((SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f i _).trans (hB i hi))
        (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

theorem flatPart_derivative (α : ℝ) (hN : 0 < N) (hδ : 0 < δ) (hd : δ ≤ 1)
    (χ f : Data) {B : ℝ} (hp : 0 < B)
    (hB : ∀ k ∈ Finset.Icc 1 2, SchwartzMap.seminorm ℝ 0 k f ≤ B) (x : E) :
    ‖fderiv ℝ (flatPart α N hδ χ f : E → ℝ) x‖ ≤
      δ * ((2 + windowCost χ 0 1) * B / (N * δ ^ α)) := by
  let g := background α N hδ f
  let b := window χ g
  let bnd := δ * (B / (N * δ ^ α))
  have h0 : 0 ≤ bnd := by unfold bnd; positivity
  have hder (i) (hi : i ∈ Finset.Icc 1 2) (z : E) :
      ‖iteratedFDeriv ℝ i (g : E → ℝ) z‖ ≤ bnd := jet_le α hN hδ hd f hB i hi z
  have h1 := hder 1 (by simp) x
  rw [norm_iteratedFDeriv_one] at h1
  have h2 := (SchwartzMap.norm_fderiv_le_seminorm ℝ b x).trans
    (window_bound χ g 0 1 h0 hder)
  change ‖fderiv ℝ ((g : E → ℝ) - (b : E → ℝ)) x‖ ≤ _
  rw [fderiv_sub (g.differentiable x) (b.differentiable x)]
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
  calc
    _ ≤ bnd + bnd * windowCost χ 0 1 + bnd := le_add_of_nonneg_right h0
    _ = _ := by unfold bnd; ring

theorem flatPart_amplitude (α : ℝ) (hN : 0 < N) (hδ : 0 < δ) (hR : 0 < R)
    (f : Data) {B : ℝ} (hp : 0 < B) (hB : SchwartzMap.seminorm ℝ 0 0 f ≤ B) (x : E) :
    |flatPart α N hδ (cutoff hR) f x - flatPart α N hδ (cutoff hR) f 0| ≤
      (2 + windowCost (cutoff hR) 0 1) * B / (N * δ ^ α) := by
  have hdiv (z : E) : |background α N hδ f z| ≤ B / (N * δ ^ α) := by
    rw [background_apply α hN, abs_div, abs_of_pos (show 0 < N * δ ^ α by positivity)]
    exact div_le_div_of_nonneg_right ((SchwartzMap.norm_le_seminorm ℝ f _).trans hB) (by positivity)
  obtain ⟨hle,hge⟩ := cutoff_range hR x
  rw [flatPart_osc, abs_mul, abs_of_nonneg (sub_nonneg.mpr hge)]
  refine (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ hle)).trans ?_
  refine (abs_sub _ _).trans ((add_le_add (hdiv x) (hdiv 0)).trans ?_)
  rw [← add_div, ← two_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (windowCost_nonneg _ _ _)) hp.le) (by positivity)

theorem strain_factor (α : ℝ) (hN : 0 < N) (hδ : 0 < δ) {C : ℝ} (hC : 0 < C) :
    (C / (N * δ ^ α)) ^ (1 - α) * (δ * (C / (N * δ ^ α))) ^ α = C / N := by
  have hm : 0 < C / (N * δ ^ α) := by positivity
  rw [Real.mul_rpow hδ.le hm.le, ← mul_assoc, mul_comm _ (δ ^ α),
      mul_assoc, ← Real.rpow_add hm, sub_add_cancel, Real.rpow_one]
  field_simp

/-- The projection of the background is ready for the exterior transport
argument on *every* inner length in (0,1], once N is large enough. -/
theorem background_ready (α : ℝ) (hR : 0 < R) (hε : 0 < ε) (hf : Central f) :
    ∀ᶠ N : ℝ in atTop, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ ≤ 1 →
      Ready α R ε (flatPart α N hδ (cutoff hR) f) := by
  let p := fun i => SchwartzMap.seminorm ℝ 0 i f
  have hp (i : ℕ) : 0 ≤ p i := apply_nonneg _ _
  let B := (1 + p 0) + p 1 + p 2
  have hB : 0 < B := by unfold B; linarith [hp 0,hp 1,hp 2]
  have hB0 : p 0 ≤ B := by unfold B; linarith [hp 1,hp 2]
  have hb : ∀ i ∈ Finset.Icc 1 2, p i ≤ B := by
    intro i hi
    obtain ⟨u,v⟩ := Finset.mem_Icc.mp hi
    interval_cases i <;> unfold B <;> linarith [hp 0,hp 1,hp 2]
  let C := (2 + windowCost (cutoff hR) 0 1) * B
  have hC : 0 < C := mul_pos (by linarith [windowCost_nonneg (cutoff hR) 0 1]) hB
  filter_upwards [eventually_gt_atTop (C / ε)] with N hlarge
  have hN := (div_pos hC hε).trans hlarge
  intro δ hδ hd
  have hg := bg_central α hN hδ hf
  refine ⟨central_sub hg (window_central (cutoff_central hR) hg), ?_, ?_⟩
  · intro z hz
    apply sub_eq_zero.mp
    rw [flatPart_osc, cutoff_unit hR hz, sub_self, mul_zero]
  · refine ⟨C / (N * δ ^ α), δ * (C / (N * δ ^ α)), by positivity, by positivity,
       flatPart_amplitude α hN hδ hR f hB hB0,
       flatPart_derivative α hN hδ hd _ f hB hb, ?_⟩
    rw [strain_factor α hN hδ hC]
    exact (div_le_iff₀ hN).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hε).mp hlarge).le)

end Gsqg.Plane.Insertion
