module

public import Gsqg.Plane.Recovery.Time
public import Gsqg.Plane.Recovery.TimeSpeed
public import Gsqg.Plane.Core.Terminal.Formula

/-!
# Time rate of the actual observed matrix

For wave i the material speed costs Hᵢ and the weighted kernel mass
costs Hᵢ. The geometric sum has size Hₙ². This estimate holds on the
whole slab and the constant is chosen before the initial scale.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Recovery.Time

open Set Core Scales MovingFrame

theorem observed {α γ : ℝ} (ha : 0 < α) (hu : α < 1) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {a : StripSpace.Parameters} {R σ b c η : ℝ} {q : Field} {x : a.enlarge.space}
      {Φ Ψ u V : Velocity} {n : ℕ} {r : ℕ → ℝ → ℝ},
      a.α = α → Box a → Seed R q → 0 < σ → σ ≤ 1 → 0 < b → 8 ≤ Real.log b → η ≤ 1 →
      Flow (b^40) u Φ Ψ → Background c η (b^40) V →
      (∀ t ∈ Icc 0 (b^40), u t = Local.K a.α ((scaledSeed a.α σ q + rest a x 0) ∘ Ψ t) + V t) →
      Plateaux a q σ γ b x Ψ n r →
      ∀ t ∈ Icc 0 (b^40), ∀ s ∈ Icc 0 (b^40),
        ‖observe a.α (prefixField a q σ x n) Ψ V t -
          observe a.α (prefixField a q σ x n) Ψ V s‖ ≤ C * H b n ^ 2 * |t-s| := by
  obtain ⟨B,hB,hvel⟩ := speed ha hu hγ
  obtain ⟨A,hA,hsingle⟩ := single ha hu
  refine ⟨2 * (A * B * (2 * γ ^ (-α))) + 1, by positivity, ?_⟩
  intro a R σ b c η q x Φ Ψ u V n r hα h hq hσ hσ' hb hlog hη flow bg law hp t ht s hs
  have hv := hvel hα h hq hσ hσ' hb hlog hη flow bg law hp
  subst α
  let D := A * B * (2 * γ ^ (-a.α))
  have hD : 0 < D := by unfold D; positivity
  let M (i : ℕ) (w : ℝ) := fderiv ℝ (Local.K a.α (wave a q σ x i ∘ Ψ w)) 0
  let g (i : ℕ) := height a σ x i • M i t - height a σ x i • M i s
  have hterm (i : ℕ) (hi : i ≤ n) : ‖g i‖ ≤ D * |t-s| * H b i ^ 2 := by
    have hm := h.height_pos hσ x i
    have hH := H_pos b i
    have hr (w : ℝ) (hw : w ∈ Icc 0 (b^40)) :
        0 < r i w ∧ r i w ^ (-a.α) ≤ 2 * γ ^ (-a.α) * H b i / height a σ x i :=
      ⟨hp.pos i hi w hw, (le_div_iff₀ hm).mpr
        ((mul_comm _ _).le.trans (hp.cost i hi w hw))⟩
    have hrate := hsingle flow (mul_nonneg hB.le hH.le)
      (by positivity : 0 ≤ 2 * γ ^ (-a.α) * H b i / height a σ x i) hr
      (h.wave_smooth hq σ x i).continuous (h.wave_compact hq hσ x i)
      (h.wave_range hq σ x i) (fun w hw z hz => hp.plateau i hi w hw z hz.le)
      (hv i hi) t ht s hs
    unfold g
    rw [← smul_sub (height a σ x i) (M i t) (M i s), norm_smul, Real.norm_of_nonneg hm.le]
    refine (mul_le_mul_of_nonneg_left hrate hm.le).trans_eq ?_
    unfold D
    field_simp
  have hsum := scale_sum (g := g) hb hlog (k := 2) (by norm_num)
    (mul_nonneg hD.le (abs_nonneg (t-s))) hterm
  have hV : ‖fderiv ℝ (V t) 0 - fderiv ℝ (V s) 0‖ ≤ H b n ^ 2 * |t-s| :=
    (bg.rate t ht s hs).trans (mul_le_mul_of_nonneg_right
      (hη.trans (one_le_pow₀ (one_le_H b n))) (abs_nonneg _))
  rw [h.observe_sum hq hσ x n flow bg ht, h.observe_sum hq hσ x n flow bg hs,
    add_sub_add_comm, ← Finset.sum_sub_distrib]
  exact (norm_add_le _ _).trans ((add_le_add hV hsum).trans_eq (by unfold D; ring))

end Gsqg.Plane.Recovery.Time
