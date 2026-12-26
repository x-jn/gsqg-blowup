module

public import Gsqg.Plane.SobolevScaleTransfer

/-!
# Simultaneous smallness in subcritical Hölder spaces

For every fixed positive Hölder exponent strictly below α the same
profiles used in the Sobolev argument work. Only two uniform jet bounds
are needed. All constants are chosen before the trial is selected.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ENNReal

namespace Gsqg.Plane

namespace Insertion

open Spatial

variable {α β ε δ B N s r P : ℝ} {q : Data}

def TwoJets (B : ℝ) (q : Data) : Prop :=
  ∀ i : ℕ, i ≤ 1 → ∀ x : E, ‖iteratedFDeriv ℝ i (q : E → ℝ) x‖ ≤ B

theorem twoJets_of_data (q : Data) : ∃ B : ℝ, 0 < B ∧ TwoJets B q := by
  let p := SchwartzMap.seminorm ℝ 0 0 q
  let r := SchwartzMap.seminorm ℝ 0 1 q
  have hp : 0 ≤ p := apply_nonneg _ _
  have hr : 0 ≤ r := apply_nonneg _ _
  refine ⟨p + r + 1, by positivity, ?_⟩
  intro i hi x
  refine (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ q i x).trans ?_
  interval_cases i
  · change p ≤ _
    linarith
  · change r ≤ _
    linarith

theorem TwoJets.mono {D : ℝ} (h : TwoJets B q) (hb : B ≤ D) : TwoJets D q :=
  fun i hi z => (h i hi z).trans hb

theorem TwoJets.sup (h : TwoJets B q) (x : E) : |q x| ≤ B := by
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h 0 (by decide) x

theorem TwoJets.oscillation (h : TwoJets B q) (hb : 0 < B) (hβ : 0 < β) (hu : β < 1)
    (x y : E) : |q y - q x| ≤ (2 * B) * ‖y - x‖ ^ β := by
  have hD := h 1 le_rfl
  simp only [norm_iteratedFDeriv_one] at hD
  rcases le_total 1 ‖y - x‖ with hl|hl
  · have hp : 1 ≤ ‖y - x‖ ^ β := Real.one_le_rpow hl hβ.le
    refine (abs_sub _ _).trans ?_
    nlinarith [h.sup y, h.sup x]
  · have hm : ‖q y - q x‖ ≤ B * ‖y-x‖ :=
      (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => q.differentiable z) (fun z _ => hD z) (mem_univ _) (mem_univ _)
    rw [Real.norm_eq_abs] at hm
    have hp : ‖y - x‖ ≤ ‖y - x‖ ^ β := by
      rcases (norm_nonneg (y-x)).eq_or_lt with hh|hh
      · rw [← hh, Real.zero_rpow hβ.ne']
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_ge hh hl hu.le)
    exact hm.trans (mul_le_mul (by linarith) hp (norm_nonneg _) (by positivity))

theorem uniform_holder (ha : 0 < α) (hu : α < 1) (hβ : 0 < β) (hl : β < α)
    (hn : 0 < N) (hb : 0 < B) (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ hd : 0 < δ, ∀ q : Data, TwoJets B q →
      HolderSmall β ε (perturb α N hd q) := by
  have small {p : ℝ} (hp : 0 < p) (D : ℝ) :
      ∀ᶠ δ : ℝ in 𝓝[>] 0, N * δ ^ p * D < ε := by
    have ht : Tendsto (fun δ : ℝ => N * δ ^ p * D) (𝓝 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hp.ne', mul_zero, zero_mul] using
        ((Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).tendsto.const_mul N).mul_const D
    exact (ht.eventually_lt_const hε).filter_mono nhdsWithin_le_nhds
  filter_upwards [small ha B, small (sub_pos.mpr hl) (2 * B)] with δ hs ht
  intro hd q hq
  have hA : 0 < N * δ ^ α := by positivity
  constructor
  · intro x
    rw [perturb_apply, abs_mul, abs_of_pos hA]
    exact (mul_le_mul_of_nonneg_left (hq.sup _) hA.le).trans_lt hs
  intro x y
  rw [perturb_apply, perturb_apply, ← mul_sub, abs_mul, abs_of_pos hA]
  refine (mul_le_mul_of_nonneg_left (hq.oscillation hb hβ (hl.trans hu) _ _) hA.le).trans ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le,
    Real.mul_rpow (inv_pos.mpr hd).le (norm_nonneg _), Real.inv_rpow hd.le]
  have hle := mul_le_mul_of_nonneg_right ht.le (Real.rpow_nonneg (norm_nonneg (y-x)) β)
  rw [Real.rpow_sub hd] at hle
  convert hle using 1
  ring

theorem perturb_eq (α N : ℝ) (hd : 0 < δ) (q : Data) :
    perturb α N hd q = concentrate (N * δ ^ α) hd q := by
  ext z
  rw [perturb_apply, concentrate_apply]

theorem shrink_eventually (hr : 0 < r) (R : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, R * δ < r := by
  have ht : Tendsto (fun δ : ℝ => R * δ) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using (tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul R
  exact (ht.eventually_lt_const hr).filter_mono nhdsWithin_le_nhds

end Insertion
end Gsqg.Plane
