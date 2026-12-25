module

public import Gsqg.WeightedProjection
public import Gsqg.FrozenParam

@[expose] public section

/-!
# Uniform estimates and parameter dependence of the projections

Lemma 2.8(i), (iii) and (v). The two signs use the same normalized real
pair. All quantitative estimates below use the actual L² product norm.
-/

noncomputable section
open Set Filter InnerProductSpace
open scoped InnerProductSpace Topology ContDiff

namespace Gsqg.WeightedProjection

open Weighted WeightedBlock ModeScale

variable {F : Front} {P : Data} {p : H F × H F} {τ u d c C δ k L : ℝ}

/-- The input to the two component bounds in 2.8(v). -/
def forcing (F : Front) (κ : ℝ) (A B : H F) : Pair F :=
  WithLp.toLp 2 ((κ : ℂ) • A, (κ : ℂ) • B)

theorem coeff_forcing (p : H F × H F) (hu : u ≠ 0) {κ : ℝ} (hk : 0 ≤ κ) (A B : H F) :
    ‖coeff F p u (forcing F κ A B)‖ ≤
      κ * (‖p.2‖ * ‖A‖ + ‖p.1‖ / |u| * ‖B‖) / 2 := by
  rw [coeff_apply, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
    Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by positivity)]
  refine (norm_sub_le _ _).trans ?_
  change ‖(u : ℂ) * ⟪p.2,(κ : ℂ) • A⟫_ℂ‖ + ‖Complex.I * ⟪p.1,(κ : ℂ) • B⟫_ℂ‖ ≤ _
  rw [inner_smul_right, inner_smul_right, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg hk]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) p.2 A) hk) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) p.1 B) hk)).trans ?_
  exact le_of_eq (by field_simp)

theorem root_bounds (hc : 0 < c) (hC : 0 < C) (ht : Unstable F P d c C τ) :
    √c * √|m F P| * √(θ P) ≤ τ ∧
    τ ≤ √(2*C) * √|m F P| * √(θ P) := by
  have h₁ := Real.sqrt_le_sqrt ht.lower
  have h₂ := Real.sqrt_le_sqrt ht.upper
  rw [Real.sqrt_sq ht.positive.le, Real.sqrt_mul (by positivity), Real.sqrt_mul hc.le] at h₁
  rw [Real.sqrt_sq ht.positive.le, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity)] at h₂
  exact ⟨h₁,h₂⟩

def cost (c C : ℝ) := max (2 * √C * (1 / √c)) (max (4*C / √c) (√(2*C) / c))

theorem component_scales (hc : 0 < c) (hC : 0 < C) (hm : m F P < 0)
    (ht : Unstable F P d c C τ) (hs : Sizes F P p c C (X d c C k L) δ) :
    ‖p.1‖ * ‖p.2‖ ≤ cost c C ∧
    ‖p.1‖ ^ 2 / τ ≤ cost c C * √(θ P / |m F P|) ∧
    τ * ‖p.2‖ ^ 2 ≤ cost c C * √(|m F P| / θ P) := by
  obtain ⟨hlo,hhi⟩ := root_bounds hc hC ht
  have hθ := θ_pos P
  have hn : 0 < |m F P| := abs_pos.mpr hm.ne
  have hx : ‖p.1‖ ≤ 2 * (√C * √(θ P)) :=
    hs.width.2.trans (mul_le_mul_of_nonneg_left hs.upper (by norm_num))
  have hy : ‖p.2‖ ≤ 1 / √c / √(θ P) :=
    (le_div_iff₀ (by positivity)).mpr hs.height.2
  refine ⟨?_,?_,?_⟩
  · refine (mul_le_mul hx hy (norm_nonneg _) (by positivity)).trans
      (le_trans (le_of_eq ?_) (le_max_left _ _))
    field_simp
  · rw [Real.sqrt_div hθ.le]
    refine (div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hx 2)
      (by positivity) hlo).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      ((le_max_left (4*C / √c) _).trans (le_max_right _ _)) (by positivity))
    rw [mul_pow, mul_pow, Real.sq_sqrt hC.le]
    field_simp
    ring
  · rw [Real.sqrt_div hn.le]
    refine (mul_le_mul hhi (pow_le_pow_left₀ (norm_nonneg _) hy 2) (sq_nonneg _)
      (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      ((le_max_right _ (√(2*C) / c)).trans (le_max_right _ _)) (by positivity))
    rw [div_pow, div_pow, Real.sq_sqrt hc.le]
    field_simp

/-- Both bounds from 2.8(v), with a common constant for both signs.
Here A and B are the two unscaled components of the forcing. -/
theorem forcing_estimates (hc : 0 < c) (hC : 0 < C) (hm : m F P < 0)
    (ht : Unstable F P d c C τ) (hs : Sizes F P p c C (X d c C k L) δ)
    (hu : |u| = τ) (A B : H F) :
    let z := coeff F p u (forcing F P.κ A B)
    ‖z • p.1‖ ≤ cost c C / 2 * P.κ * (‖A‖ + √(θ P / |m F P|) * ‖B‖) ∧
    ‖z • ((τ : ℂ) • p.2)‖ ≤ cost c C / 2 * P.κ * (√(|m F P| / θ P) * ‖A‖ + ‖B‖) := by
  intro z
  obtain ⟨hxy,hx,hy⟩ := component_scales hc hC hm ht hs
  have hτ := ht.positive
  have hk := P.hk
  have h := coeff_forcing p (abs_pos.mp (hu.symm ▸ hτ)) hk.le A B
  rw [hu] at h
  constructor
  · rw [norm_smul]
    refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_
    rw [div_eq_mul_inv ‖p.1‖]
    rw [div_eq_mul_inv] at hx
    linarith only [mul_le_mul_of_nonneg_right hxy (show 0 ≤ P.κ*‖A‖ by positivity),
      mul_le_mul_of_nonneg_right hx (show 0 ≤ P.κ*‖B‖ by positivity)]
  · rw [norm_smul,norm_smul,Complex.norm_real, Real.norm_of_nonneg hτ.le]
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    have he : P.κ * (‖p.2‖ * ‖A‖ + ‖p.1‖ / τ * ‖B‖) / 2 * (τ * ‖p.2‖) =
        P.κ / 2 * (τ * ‖p.2‖^2 * ‖A‖ + ‖p.1‖ * ‖p.2‖ * ‖B‖) := by
      field_simp
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right hxy (show 0 ≤ P.κ*‖B‖ by positivity),
      mul_le_mul_of_nonneg_right hy (show 0 ≤ P.κ*‖A‖ by positivity)]

theorem cost_pos (hc : 0 < c) (hC : 0 < C) : 0 < cost c C :=
  lt_max_of_lt_left (by positivity)

theorem norm_split (p : H F × H F) (hu : |u| = τ) (ht : 0 < τ) :
    ‖proj F p u‖ = (τ * ‖p.2‖^2 + ‖p.1‖^2 / τ) / 2 := by
  rw [proj_norm, ← sq_abs u, hu]
  field_simp
  ring

theorem proj_upper (hc : 0 < c) (hC : 0 < C) (hm : m F P < 0)
    (ht : Unstable F P d c C τ) (hs : Sizes F P p c C (X d c C k L) δ)
    (hu : |u| = τ) :
    ‖proj F p u‖ ≤ cost c C / 2 * (√(|m F P| / θ P) + √(θ P / |m F P|)) := by
  obtain ⟨_,hx,hy⟩ := component_scales hc hC hm ht hs
  rw [norm_split p hu ht.positive]
  linarith only [hx,hy]

def lowerCost (c C : ℝ) := min c (c / (4*C)) / (2 * √(2*C))

theorem lowerCost_pos (hc : 0 < c) (hC : 0 < C) : 0 < lowerCost c C := by
  unfold lowerCost
  positivity

theorem proj_lower (h : Control F P d c C δ k L) (hm : m F P < 0)
    (ht : Unstable F P d c C τ) (hp : RealPair F P τ p)
    (hs : Sizes F P p c C (X d c C k L) δ) (hu : |u| = τ) :
    lowerCost c C * (√(|m F P| / θ P) + √(θ P / |m F P|)) ≤ ‖proj F p u‖ := by
  have hc := h.bounds.hc
  have hC : 0 < C := by linarith only [h.bounds.hC]
  have hn : 0 < |m F P| := abs_pos.mpr hm.ne
  have hθ := θ_pos P
  have hτ := ht.positive
  have hi := (root_bounds hc hC ht).2
  have hl := (h.eigenmode_bounds ht hp hs Complex.norm_I).1
  rw [eigenmode_sq Complex.norm_I] at hl
  rw [proj_norm, ← sq_abs u, hu, Real.sqrt_div hn.le, Real.sqrt_div hθ.le]
  refine le_trans (le_of_eq ?_) (div_le_div₀ (by positivity) hl (by positivity)
    (mul_le_mul_of_nonneg_left hi zero_le_two))
  unfold lowerCost
  field_simp
  rw [Real.sq_sqrt hn.le, Real.sq_sqrt hθ.le]
  ring

/-- Simultaneous quantitative statements. The negative branch uses the same
pair, so the sign convention does not change either constant. -/
structure ProjectionBounds (F : Front) (P : Data) (p : H F × H F) (τ c C : ℝ) : Prop where
  exactNorm : ∀ u, |u| = τ → ‖proj F p u‖ =
    (‖p.1‖^2 + τ^2 * ‖p.2‖^2) / (2*τ)
  lower : ∀ u, |u| = τ → lowerCost c C * (√(|m F P| / θ P) + √(θ P / |m F P|)) ≤
    ‖proj F p u‖
  upper : ∀ u, |u| = τ → ‖proj F p u‖ ≤
    cost c C / 2 * (√(|m F P| / θ P) + √(θ P / |m F P|))
  forced : ∀ u, |u| = τ → ∀ A B : H F,
    let X := forcing F P.κ A B
    let z := coeff F p u X
    proj F p u X = z • eigenmode F p u Complex.I ∧
    ‖z • p.1‖ ≤ cost c C / 2 * P.κ * (‖A‖ + √(θ P / |m F P|) * ‖B‖) ∧
    ‖z • ((τ : ℂ) • p.2)‖ ≤ cost c C / 2 * P.κ * (√(|m F P| / θ P) * ‖A‖ + ‖B‖)

theorem bounds_of_control (h : Control F P d c C δ k L) (he : δ ≤ threshold d c C k L)
    (hm : m F P < 0) (ht : Unstable F P d c C τ) (hp : RealPair F P τ p) :
    ProjectionBounds F P p τ c C := by
  have hc := h.bounds.hc
  have hC : 0 < C := by linarith only [h.bounds.hC]
  have hs := h.sizes he ht.positive hp
  exact ⟨fun u hu => by rw [proj_norm, ← sq_abs u, hu],
    fun _ => proj_lower h hm ht hp hs, fun _ => proj_upper hc hC hm ht hs,
    fun _ hu A B => ⟨proj_apply .., forcing_estimates hc hC hm ht hs hu A B⟩⟩

/-- Uniform constants for the physical kernel. Only negativity of the
bottom of D is used to specify the unstable band. The projection is
evaluated at the canonical analytic mode, without assumptions on its size. -/
theorem physical_estimates {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∃ ε c C : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ 0 < c ∧ 0 < C ∧
      0 < lowerCost c C ∧ 0 < cost c C ∧
      ∀ F : Front, F.ε ≤ ε → ∀ r : Regime, r.α = α →
      let P := physical r
      let τ := √(Dispersion.square F P)
      let p := Dispersion.modes F P
      m F P < 0 → Unstable F P (d₀ α) c C τ ∧ RealPair F P τ p ∧
        ProjectionBounds F P p τ c C := by
  obtain ⟨c,C,k,L,hc,hC,_,_,hb⟩ := uniform_control ha h1
  obtain ⟨ε,hε,hε',he⟩ := choose_thickness h1 (threshold_pos (d₀_pos ha h1) hc hC k L)
  refine ⟨ε,c,C,hε,hε',hc,hC,lowerCost_pos hc hC,cost_pos hc hC,?_⟩
  intro F hf r hr P τ p hm
  have he' := he _ ⟨F.small.1,hf⟩
  have h := hb F (he'.trans (min_le_left _ _)) r hr
  obtain ⟨_,_,ht,hp⟩ := Dispersion.front_root h.bounds hm
  exact ⟨ht,hp,bounds_of_control h he' hm ht hp⟩

end Gsqg.WeightedProjection
