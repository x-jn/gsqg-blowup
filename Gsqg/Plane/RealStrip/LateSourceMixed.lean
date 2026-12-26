module

public import Gsqg.Plane.RealStrip.LateSourcePhysical
public import Gsqg.Plane.RealStrip.Comparison

@[expose] public section

/-!
# Source comparison with zero exterior fields

Evaluate the two sources at the same correction. The multiplier on this
correction cancels before Fourier inversion. Only the mixed internal
potential, the slow shear product and the exterior potential remain.
Their representatives may differ by horizontal constants. The comparison
of the completed representatives uses every nonzero frequency.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateSourceMixed

open Weighted (Front)
open LateSpace (Params)
open Correction (Space)
open Gsqg.LateSourceAggregate (Source Price)
open Gsqg.LateSourceScale (Realizes)
open Gsqg.Plane.RealStrip.LateSourcePhysical (Potential source)
open StripTimes (q q_pos q_ge_one nextScale epsilon)
open StripLinearLow (tiny)

set_option maxRecDepth 6500
set_option maxHeartbeats 650000

variable {F : Front} {p : Params} {lam : ℝ → ℝ} {U V : Gsqg.LateSourceScale.Field F p}
    {u v : Source F} {r s a b c l α d : ℝ}

/-- The budget before paying for the second weight on the late window. -/
def Piece (p : Params) (lam : ℝ → ℝ) (U : Gsqg.LateSourceScale.Field F p) (r : ℝ) : Prop :=
  ∃ h, Realizes p h U ∧ Price p lam h (2 * (tiny p.L)⁻¹ * r) (2 * r)

theorem Piece.add (hu : Piece p lam U r) (hv : Piece p lam V s)
    (hl : ∀ t ∈ Icc p.a (-p.T), 0 ≤ lam t) :
    Piece p lam (U + V) (r + s) := by
  obtain ⟨f,hf,pf⟩ := hu
  obtain ⟨g,hg,pg⟩ := hv
  refine ⟨f+g,hf.add hg,?_⟩
  rw [mul_add,mul_add]
  exact pf.add pg hl

theorem Piece.price (h : Piece p lam U r) (hu : Realizes p u U) :
    Price p lam u (2 * (tiny p.L)⁻¹ * r) (2 * r) := by
  obtain ⟨_,hf,hp⟩ := h
  exact hp.congr (hu.agrees hf)

/-- The singular scalar is part of the common discrepancy and cancels
at every frequency before estimating the regular part. -/
theorem source_sub (ha : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d)
    (lam : ℝ → ℝ) (R S : Space F p → Source F) (z : Space F p) :
    source ha h₁ hd lam R z - source ha h₁ hd lam S z = R z - S z :=
  add_sub_add_left_eq_sub _ _ _

theorem difference {A Q H X A₀ Q₀ H₀ X₀ : Gsqg.LateSourceScale.Field F p}
    (hl : ∀ t ∈ Icc p.a (-p.T), 0 ≤ lam t)
    (hu : Realizes p u (A + Q + H + X)) (hv : Realizes p v (A₀ + Q₀ + H₀ + X₀))
    (hlin : A = A₀) (he : X₀ = 0)
    (hq : Piece p lam (Q - Q₀) a) (hs : Piece p lam (H - H₀) b)
    (hx : Piece p lam X c) :
    Price p lam (u - v) (2 * (tiny p.L)⁻¹ * (a+b+c)) (2 * (a+b+c)) := by
  have h := hu.sub hv
  have htotal : (A + Q + H + X) - (A₀ + Q₀ + H₀ + X₀) = (Q - Q₀) + (H - H₀) + X := by
    rw [hlin,he]
    abel
  rw [htotal] at h
  exact ((hq.add hs hl).add hx hl).price h

theorem windows {M : ℝ}
    (hL : p.L = nextScale l) (hr : 2 * r ≤ M * epsilon l ^ 2)
    (h : Price p lam u (2 * (tiny p.L)⁻¹ * r) (2 * r)) :
    Price p lam u (M * epsilon l ^ (3/2:ℝ)) (M * epsilon l ^ 2) := by
  refine h.raise ?_ hr
  have ht : 0 < tiny p.L := Real.exp_pos _
  calc
    _ = (tiny p.L)⁻¹ * (2*r) := by ring
    _ ≤ (tiny p.L)⁻¹ * (M * epsilon l ^ 2) :=
      mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr ht.le)
    _ = M * epsilon l ^ (3/2:ℝ) := by
      rw [epsilon_squared,← hL,mul_left_comm M,inv_mul_cancel_left₀ ht.ne']

/-- The four controls have individual budgets on the late interval.
The earlier interval keeps the full second power of the strip error. -/
theorem compare (ha : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d)
    {P P₀ : Potential F p} {z : Space F p} {R S : Space F p → Source F}
    (hl : ∀ t ∈ Icc p.a (-p.T), 0 ≤ lam t)
    (hu : Realizes p (R z) (P.total z)) (hv : Realizes p (S z) (P₀.total z))
    (hlin : P.linear = P₀.linear) (he : P₀.exterior z = 0)
    (hq : Piece p lam (P.quadratic z - P₀.quadratic z) a)
    (hs : Piece p lam (P.shear z - P₀.shear z) b)
    (hx : Piece p lam (P.exterior z) c)
    {M : ℝ} (hL : p.L = nextScale l) (hr : 2 * (a+b+c) ≤ M * epsilon l ^ 2) :
    Price p lam (source ha h₁ hd lam R z - source ha h₁ hd lam S z)
      (M * epsilon l ^ (3/2:ℝ)) (M * epsilon l ^ 2) := by
  rw [source_sub]
  unfold Potential.total at hu hv
  exact windows hL hr (difference hl hu hv hlin he hq hs hx)

/-- A common degree absorbs the three polynomial losses and the fixed constants. -/
def degree (n m j : ℕ) : ℕ := max n (max m j) + 1

/-- The mixed internal series and the shear product both retain ε³.
The exterior composition needs only ε². The threshold depends solely
on the fixed constants and polynomial degrees. -/
theorem budget {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (n m j : ℕ) :
    ∀ᶠ l : ℝ in atTop,
      2 * (C * epsilon l ^ 3 * q l ^ n + q l ^ m * epsilon l ^ 3 +
        E * epsilon l ^ 2 * q l ^ j) ≤ q l ^ degree n m j * epsilon l ^ 2 := by
  filter_upwards [eventually_ge_atTop (0:ℝ),
    StripTimes.tendsto_q.eventually_ge_atTop (2*(C+1+E))] with l hl hq
  let N := max n (max m j)
  have hp := q_pos l
  have he := epsilon_pos l
  have he₁ : epsilon l ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (Real.rpow_nonneg hl _) _))
  have he₂ : epsilon l ^ 3 ≤ epsilon l ^ 2 := by
    rw [pow_succ (epsilon l) 2]
    exact mul_le_of_le_one_right (sq_nonneg _) he₁
  have hpow (i : ℕ) (hi : i ≤ N) := pow_le_pow_right₀ (q_ge_one l) hi
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left he₂ hC)
    (hpow n (le_max_left _ _)) (by positivity) (by positivity)
  have h₂ := mul_le_mul (hpow m ((le_max_left _ _).trans (le_max_right _ _)))
    he₂ (by positivity) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left
    (hpow j ((le_max_right _ _).trans (le_max_right _ _)))
    (show 0 ≤ E * epsilon l ^ 2 by positivity)
  calc
    _ ≤ 2 * (C * epsilon l ^ 2 * q l ^ N + q l ^ N * epsilon l ^ 2 +
        E * epsilon l ^ 2 * q l ^ N) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) (by norm_num)
    _ = 2*(C+1+E) * (q l ^ N * epsilon l ^ 2) := by ring
    _ ≤ q l * (q l ^ N * epsilon l ^ 2) := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = _ := by
      change _ = q l ^ (N+1) * epsilon l ^ 2
      rw [pow_succ (q l) N,← mul_assoc,mul_comm (q l)]

/-- Supply the two budgets directly to the comparison of the selected
solutions. All exponents are fixed before the choice of datum. -/
theorem uniform (F : Front) {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (n m j : ℕ)
    (ha : 0 < α) (h₁ : α < 1) :
    ∀ᶠ l : ℝ in atTop, ∀ {p : Params} {lam : ℝ → ℝ} {d : ℝ} (hd : 8 ≤ d)
      {P P₀ : Potential F p}
      {z : Space F p} {R S : Space F p → Source F} {b : ℝ},
      p.L = nextScale l → p.Q = q l → (∀ t ∈ Icc p.a (-p.T), 0 ≤ lam t) →
      Realizes p (R z) (P.total z) → Realizes p (S z) (P₀.total z) →
      P.linear = P₀.linear → P₀.exterior z = 0 →
      Piece p lam (P.quadratic z - P₀.quadratic z) (C * epsilon l ^ 3 * p.Q ^ n) →
      Piece p lam (P.shear z - P₀.shear z) b → b ≤ q l ^ m * epsilon l ^ 3 →
      Piece p lam (P.exterior z) (E * epsilon l ^ 2 * p.Q ^ j) →
      Price p lam (source ha h₁ hd lam R z - source ha h₁ hd lam S z)
        (q l ^ degree n m j * epsilon l ^ (3/2:ℝ)) (q l ^ degree n m j * epsilon l ^ 2) := by
  filter_upwards [budget hC hE n m j] with l h
  intro p lam d hd P P₀ z R S b hL hQ hl hu hv hlin he hq hs hb hx
  rw [hQ] at hq hx
  exact compare ha h₁ hd hl hu hv hlin he hq hs hx hL (by linarith only [h,hb])

end Gsqg.Plane.RealStrip.LateSourceMixed
