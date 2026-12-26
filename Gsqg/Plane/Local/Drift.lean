module

public import Gsqg.Plane.Local.Particle

/-!
# Physical drift of a concentrated packet

The background and the packet are both rearranged by the physical
flow. The interpolation bound for the packet yields a gain of one
power of the length after substituting its amplitude and mass.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Gsqg.Plane.Local

variable {α S T C N δ : ℝ} {f b : Data} {θ : ScalarPath} {u : VectorPath}

/-- The interpolation factor is exactly linear in the packet length. -/
theorem packet_balance (ha : 0 < α) (hb : α < 1) (hC : 0 ≤ C)
    (hN : 0 < N) (hδ : 0 < δ) :
    (C * (N * δ^α)) ^ ((1+α)/2) * (C * (N * δ^α) * δ^2) ^ ((1-α)/2) =
      C * N * δ := by
  have hM : 0 ≤ C * (N * δ^α) := by positivity
  have hp : 0 ≤ (1+α)/2 := by linarith
  have hq : 0 ≤ (1-α)/2 := by linarith
  rw [Real.mul_rpow hM (sq_nonneg _), ← mul_assoc,
    ← Real.rpow_add_of_nonneg hM hp hq,
    show (1+α)/2 + (1-α)/2 = 1 by ring, Real.rpow_one,
    ← Real.rpow_two, ← Real.rpow_mul hδ.le, show 2 * ((1-α)/2) = 1-α by ring,
    ← mul_assoc C, mul_assoc (C*N), ← Real.rpow_add hδ, show α + (1-α) = 1 by ring, Real.rpow_one]

theorem scaled_interpolation (ha : 0 < α) (hb : α < 1)
    (hC : 0 ≤ C) (hN : 0 < N) (hδ : 0 < δ)
    (hsup : SchwartzMap.seminorm ℝ 0 0 b ≤ C * (N * δ^α))
    (h₁ : (∫ y, ‖b y‖) ≤ C * (N * δ^α) * δ^2) :
    velocityConstant α * (SchwartzMap.seminorm ℝ 0 0 b)^((1+α)/2) *
      (∫ y, ‖b y‖)^((1-α)/2) ≤ velocityConstant α * C * N * δ := by
  have hn : 0 ≤ ∫ y, ‖b y‖ := integral_nonneg fun _ => norm_nonneg _
  have h₀ := (velocityConstant_pos ha hb).le
  rw [mul_assoc, mul_assoc (velocityConstant α * C), mul_assoc (velocityConstant α),
    ← mul_assoc C, ← packet_balance ha hb hC hN hδ]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (Real.rpow_le_rpow (apply_nonneg _ _) hsup (by linarith))
    (Real.rpow_le_rpow hn h₁ (by linarith))
    (Real.rpow_nonneg hn _) (by positivity)) h₀


theorem scaled_speed (ha : 0 < α) (hb : α < 1) (h : Solves α (f+b) S θ u)
    (hC : 0 ≤ C) (hN : 0 < N) (hδ : 0 < δ)
    (hsup : SchwartzMap.seminorm ℝ 0 0 b ≤ C * (N * δ^α))
    (h₁ : (∫ y, ‖b y‖) ≤ C * (N * δ^α) * δ^2)
    {t : ℝ} (ht : t ∈ Icc 0 S) (x : E) :
    ‖u t x‖ ≤ datumSize α f + velocityConstant α * C * N * δ :=
  (split_speed ha hb h ht x).trans
    (add_le_add_right (scaled_interpolation ha hb hC hN hδ hsup h₁) _)

theorem scaled_speed_before (ha : 0 < α) (hb : α < 1) (h : RegularBefore α (f+b) S θ u)
    (hC : 0 ≤ C) (hN : 0 < N) (hδ : 0 < δ)
    (hsup : SchwartzMap.seminorm ℝ 0 0 b ≤ C * (N * δ^α))
    (h₁ : (∫ y, ‖b y‖) ≤ C * (N * δ^α) * δ^2)
    {t : ℝ} (ht : t ∈ Ico 0 S) (x : E) :
    ‖u t x‖ ≤ datumSize α f + velocityConstant α * C * N * δ :=
  (split_speed_before ha hb h ht x).trans
    (add_le_add_right (scaled_interpolation ha hb hC hN hδ hsup h₁) _)

/-- The position estimate at horizon `T/N` splits into a background
term controlled by `N` and a packet term controlled by `δ`. -/
theorem drift_formula (α C δ T : ℝ) (hN : 0 < N) (f : Data) :
    (datumSize α f + velocityConstant α * C * N * δ) * (T / N) =
      datumSize α f * T / N + velocityConstant α * C * T * δ := by
  field_simp


/-- The center lies on the actual physical flow on every shorter slab.
At the endpoint there is a vector limit with the same displacement bound. -/
theorem exists_scaled_particle (ha : 0 < α) (hb : α < 1)
    (hS : 0 < S) (hST : S ≤ T / N) (h : RegularBefore α (f+b) S θ u)
    (x₀ : E) (hC : 0 ≤ C) (hN : 0 < N) (hδ : 0 < δ)
    (hsup : SchwartzMap.seminorm ℝ 0 0 b ≤ C * (N * δ^α))
    (h₁ : (∫ y, ‖b y‖) ≤ C * (N * δ^α) * δ^2) :
    let V := datumSize α f + velocityConstant α * C * N * δ
    ∃ X : ℝ → E, ∃ x : E, X 0 = x₀ ∧
      (∀ R : ℝ, ∀ hR : 0 < R, ∀ hRS : R < S, ∀ t ∈ Icc 0 R,
        X t = (physical ha hb (h R hR hRS)).forwardE t x₀) ∧
      (∀ t ∈ Ico 0 S, ‖X t - x₀‖ ≤ V * (T/N)) ∧
      Tendsto X (𝓝[<] S) (𝓝 x) ∧ ‖x-x₀‖ ≤ V * (T/N) ∧
      (∀ t ∈ Ico 0 S, ‖x - X t‖ ≤ V * (S-t)) := by
  let V := datumSize α f + velocityConstant α * C * N * δ
  have hV : 0 ≤ V := by
    have h0 := velocityConstant_pos ha hb
    exact add_nonneg (datumSize_nonneg ha hb f) (by positivity)
  have hv (t : ℝ) (ht : t ∈ Ico 0 S) (x : E) : ‖u t x‖ ≤ V :=
    scaled_speed_before ha hb h hC hN hδ hsup h₁ ht x
  obtain ⟨x,hx,hstep⟩ := particle_limit ha hb hS h x₀ hV hv
  have h₀ := particle_zero ha hb hS h x₀
  have hz : (0:ℝ) ∈ Ico 0 S := left_mem_Ico.mpr hS
  refine ⟨particle ha hb h x₀,x,h₀,fun _ hR hRS _ ht => particle_eq ha hb h x₀ hR hRS ht,
    ?_,hx,?_,hstep⟩
  · intro t ht
    have he := particle_step ha hb h x₀ hV hv ht hz
    rw [h₀,sub_zero,abs_of_nonneg ht.1] at he
    exact he.trans (mul_le_mul_of_nonneg_left (ht.2.le.trans hST) hV)
  · have he := hstep 0 hz
    rw [h₀,sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left hST hV)


/-- A single rectangular range of speeds and lengths keeps the whole
transported ball inside any prescribed radius, with positive margin. -/
theorem drift_threshold (ha : 0 < α) (hb : α < 1) (f : Data) (hC : 0 ≤ C) (hT : 0 < T)
    {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) :
    ∃ N₀ δ₀ : ℝ, 0 < N₀ ∧ 0 < δ₀ ∧ ∀ N ≥ N₀, ∀ δ ∈ Ioc 0 δ₀,
      (datumSize α f + velocityConstant α * C * N * δ) * (T/N) + δ * R < r := by
  let D := velocityConstant α * C * T + R
  have hD : 0 ≤ D := by
    have hc := velocityConstant_pos ha hb
    unfold D
    positivity
  have hd := datumSize_nonneg ha hb f
  have hh := half_pos hr
  let N₀ := datumSize α f * T / (r/2) + 1
  have hn : 0 < N₀ := by unfold N₀; positivity
  refine ⟨N₀,(r/2)/(D+1),hn,by positivity,?_⟩
  intro N hN δ hδ
  have hN' := hn.trans_le hN
  have hbg : datumSize α f * T / N < r/2 := by
    apply (div_lt_iff₀ hN').mpr
    rw [mul_comm (r/2) N]
    exact (div_lt_iff₀ hh).mp ((lt_add_one _).trans_le hN)
  have hp : δ * D ≤ r/2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.1.le).trans
      ((le_div_iff₀ (by positivity : 0 < D+1)).mp hδ.2)
  rw [drift_formula _ _ _ _ hN']
  unfold D at hp
  linarith

end Gsqg.Plane.Local

