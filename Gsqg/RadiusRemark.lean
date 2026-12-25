module

public import Gsqg.StripWaveTail
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-! # Remark 3.19(ii)–(iii)

The tail is a sum of the full norms of the actual Fourier coefficients
of each order, before cancellation between different degrees.
The scalar model is treated separately. Its coefficients make no
assertion about the numerical samples or the optimal radius for the PDE.
-/

noncomputable section
open Filter Set
open scoped Topology Gsqg.GraphFront

namespace Gsqg.RadiusRemark

open Weighted (Front)
open WaveHigh (Series)
open WaveBootstrap (shift)
open WaveResolvent (Bounds Space)
open WaveRadius (Bound radius)
open StripWave (mu formal_modes)
open CriticalWindow (critical)
open CriticalBand (Thin)

set_option maxRecDepth 5000
set_option maxHeartbeats 700000

variable {L μ r c K : ℝ}

theorem strip_radius (hL : 1 ≤ L) (hμ : μ = mu L) :
    2 * μ^2 * L^2 = 2 * (L^38)⁻¹ * μ := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  rw [hμ,mu]
  field_simp

theorem strip_small (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 2 * (L^38)⁻¹ ≤ c := by
  have ht : Tendsto (fun L : ℝ => (L^38)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num : (38:ℕ) ≠ 0)).inv_tendsto_atTop
  filter_upwards [eventually_ge_atTop 1,ht.eventually (gt_mem_nhds (half_pos hc))]
    with L hL h
  exact ⟨hL,by linarith⟩

theorem strip_cost (hL : 1 ≤ L) (hμ : 0 < μ) (hr : r ∈ Icc 0 (2 * μ^2 * L^2)) :
    r + (μ^2)⁻¹*r^2 ≤ 6 * L^4 * μ^2 := by
  have hh : L^2 ≤ L^4 := pow_le_pow_right₀ hL (by norm_num)
  calc
    _ ≤ 2 * μ^2 * L^4 + (μ^2)⁻¹ * (2 * μ^2 * L^2)^2 := by
      exact add_le_add (hr.2.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 2) (by positivity))
    _ = _ := by field_simp; ring

section Wave

variable {α f C H : ℝ} {M : ℕ → ℝ} {F : Front}
    {he : F.ε ≤ 1/10} {ha : 0 < α} {h₁ : α < 1} {hf : 0 ≤ f} {e : Space F 0}
    (V : Series F he ha h₁ f μ hf e)

/-- Vertical order m+1. The integer frequency includes the zero mode. -/
def term (m : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  r^(n+2) * ∑' k : ℤ, (1 + f*|(k:ℝ)|) * ‖V.Z m (n+2) k‖

theorem modes (hb : Bounds F ha h₁ f μ C M) (m : ℕ) :
    StripWave.Modes (fun n => V.Z m (n+2)) :=
  formal_modes (V.formal m) (WaveSpectrum.invertible_tail F ha h₁ hb (m+1))
    (WaveKernel.adds F he ha h₁ f hf (m+1) (by omega))

theorem term_eq (hb : Bounds F ha h₁ f μ C M) (m : ℕ) (r : ℝ) (n : ℕ) :
    term V m r n = r^(n+2) * shift (V.A m) n + r^(n+2) * shift (V.B m) n := by
  have hp := modes V hb m
  obtain ⟨ha',hb'⟩ := hp.finite_projections f n
  rw [term,(hp.projection (f := f) n).2,ha',hb',mul_add]
  rfl

theorem tail (hb : Bounds F ha h₁ f μ C M) {m : ℕ}
    (h : Bound (shift (V.A m)) (shift (V.B m)) μ r K) :
    Summable (term V m r) ∧ (∑' n, term V m r n) ≤ K * r * (r + (μ^2)⁻¹ * r^2) := by
  rw [funext (term_eq V hb m r)]
  refine ⟨h.resonant.1.add h.outer.1,?_⟩
  rw [h.resonant.1.tsum_add h.outer.1]
  exact (add_le_add h.resonant.2 h.outer.2).trans_eq (by ring)

theorem strip (hb : Bounds F ha h₁ f μ C M) (hL : 1 ≤ L)
    (hμ : μ = mu L) (hK : 0 ≤ K) {m : ℕ}
    (hr : r ∈ Icc 0 (2 * μ^2 * L^2))
    (h : Bound (shift (V.A m)) (shift (V.B m)) μ r K) :
    Summable (term V m r) ∧
      (∑' n, term V m r n) ≤ K * r * (r + (μ^2)⁻¹ * r^2) ∧
      K * r * (r + (μ^2)⁻¹ * r^2) ≤ (6*K) * L^4 * μ^2 * r := by
  have hp : 0 < μ := hμ.symm ▸ inv_pos.mpr (pow_pos (zero_lt_one.trans_le hL) 40)
  obtain ⟨hs,ht⟩ := tail V hb h
  refine ⟨hs,ht,?_⟩
  exact (mul_le_mul_of_nonneg_left (strip_cost hL hp hr) (mul_nonneg hK hr.1)).trans_eq
    (by ring)

/-- All sufficiently large strip scales have the stated bounds at
every order, including the endpoint r = 2 μ² L². -/
theorem uniform (F : Front) (ha : 0 < α) (h₁ : α < 1)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hM : ∀ m, 0 ≤ M m) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
    ∀ᶠ L : ℝ in atTop, ∀ {f : ℝ} {hf : 0 ≤ f} {he : F.ε ≤ 1/10} {e : Space F 0}
      (V : Series F he ha h₁ f (mu L) hf e),
      Bounds F ha h₁ f (mu L) C M → 0 < f → f ≤ H → WavePhase.Symmetric F e →
      ∀ r ∈ Icc 0 (2 * mu L^2 * L^2), r ≤ 2*(L^38)⁻¹ * mu L ∧
        2*(L^38)⁻¹ * mu L ≤ c * mu L ∧ ∀ m,
          Summable (term V m r) ∧
          (∑' n, term V m r n) ≤ K m * r * (r + (mu L^2)⁻¹ * r^2) ∧
          K m * r * (r + (mu L^2)⁻¹ * r^2) ≤ (6*K m) * L^4 * mu L^2 * r := by
  obtain ⟨hc,hb⟩ := WaveHigh.common F ha h₁ hH hC hM
  choose K hK h using hb
  refine ⟨_,hc,K,hK,?_⟩
  filter_upwards [strip_small hc.1] with L hL
  intro f hf he e V hB hf' hl hs r hr
  have hμ : mu L ∈ Ioc (0:ℝ) 1 :=
    ⟨inv_pos.mpr (pow_pos (zero_lt_one.trans_le hL.1) 40),
      inv_le_one_of_one_le₀ (one_le_pow₀ hL.1)⟩
  have ha' := hr.2.trans_eq (strip_radius hL.1 rfl)
  have hb' := mul_le_mul_of_nonneg_right hL.2 hμ.1.le
  refine ⟨ha',hb',fun m => strip V hB hL.1 rfl (hK m) hr ?_⟩
  exact h m (he := he) (hl := hf) hB hf' hl V.leading hs (V.lift m) (V.formal m) hμ
    ⟨hr.1,ha'.trans hb'⟩

/-- Existence of the selected series at these same scales. -/
theorem physical (ha : 0 < α) (h₁ : α < 1) :
    ∃ δ > 0, ∀ F : Front, F.ε ≤ δ → ∀ h : Thin α F,
      let H := critical ha h₁ h 0
      ∃ he : F.ε ≤ 1/10, ∀ {a b B : ℝ},
      ∀ R : SpectralBounds.RateData α a H b B
        (Band.rate H (Dispersion.physicalSquare ha h₁ le_rfl F)),
      ∃ c ∈ Ioc (0:ℝ) 1, ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
      ∀ᶠ L : ℝ in atTop,
        let f := R.frequency (mu L)
        ∃ hf : 0 < f, ∃ k g z, ∃ v : WaveCone.Frozen F ha h₁ f (mu L) k g z,
        ∃ V : Series F he ha h₁ f (mu L) hf.le (WaveAssembly.seed v 0),
        ∀ r ∈ Icc 0 (2 * mu L^2 * L^2), r ≤ 2*(L^38)⁻¹ * mu L ∧
          2*(L^38)⁻¹ * mu L ≤ c * mu L ∧ ∀ m,
            Summable (term V m r) ∧
            (∑' n, term V m r n) ≤ K m * r * (r + (mu L^2)⁻¹ * r^2) ∧
            K m * r * (r + (mu L^2)⁻¹ * r^2) ≤ (6*K m) * L^4 * mu L^2 * r := by
  obtain ⟨δ,hδ,hw⟩ := StripWaveTail.physical ha h₁
  refine ⟨δ,hδ,?_⟩
  intro F hF h H
  obtain ⟨he,hh⟩ := hw F hF h
  refine ⟨he,?_⟩
  intro a b B R
  obtain ⟨T,C,D,M,_,_,_,hselected⟩ := hh R
  obtain ⟨_,_,_,_,_,_,_,_,_,hb,_⟩ := hselected.exists
  obtain ⟨c,hc,K,hK,hun⟩ := uniform F ha h₁ R.critical_pos.le hb.pos.le (fun m => (hb.pos_m m).le)
  refine ⟨c,hc,K,hK,?_⟩
  filter_upwards [hselected,hun] with L hsel hbound
  obtain ⟨hfreq,_,_,hf,k,g,z,v,hb',hchoose⟩ := hsel
  obtain ⟨V,_,hs,_⟩ := hchoose k g z v
  exact ⟨hf,k,g,z,v,V,hbound V hb' hf hfreq.2.le hs⟩

end Wave

section ScalarModel

open Real (exp)

variable {a b s h f : ℝ} {u : ℝ → ℝ}

/-- The condition with exponent 1 allows a strictly larger interval
for small μ, for any two fixed positive constants. -/
theorem compare (d : ℝ) (hc : 0 < c) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, d * μ ^ ((3:ℝ)/2) < c * μ := by
  have h : Tendsto (fun μ : ℝ => d * Real.sqrt μ) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousWithinAt
    simpa using ht.const_mul d
  filter_upwards [h.eventually (gt_mem_nhds hc),self_mem_nhdsWithin] with μ hμ hp
  have hp' : 0 < μ := hp
  rw [show (3:ℝ)/2 = 1/2 + 1 by norm_num,Real.rpow_add_one hp'.ne',← Real.sqrt_eq_rpow,
    ← mul_assoc]
  exact mul_lt_mul_of_pos_right hμ hp'

def model (b r : ℝ) := r / (1-b*r^2)

def velocity (b h r : ℝ) := h*r*(1+b*r^2)/(1-b*r^2)^2

theorem model_deriv (hu : HasDerivAt u (h*u s) s) (hreg : 1-b*u s^2 ≠ 0) :
    HasDerivAt (fun t => model b (u t)) (velocity b h (u s)) s := by
  have hv := ((hu.pow 2).const_mul b).const_sub 1
  convert hu.div hv hreg using 1
  · rfl
  · simp only [velocity,Pi.pow_apply]
    push_cast
    ring

theorem velocity_deriv (hu : HasDerivAt u (h*u s) s) (hreg : 1-b*u s^2 ≠ 0) :
    HasDerivAt (fun t => velocity b h (u t))
      (h^2*model b (u s) + 8*b*h^2*(model b (u s))^3) s := by
  have hv := (hu.pow 2).const_mul b
  have ht := ((hu.const_mul h).mul (hv.const_add 1)).div ((hv.const_sub 1).pow 2)
    (pow_ne_zero 2 hreg)
  convert ht using 1
  · rfl
  · simp only [model,Pi.pow_apply,Pi.mul_apply]
    push_cast
    field_simp
    ring

/-- The displayed ansatz does solve the scalar equation, wherever its
denominator is nonzero. Here h = f μ and a denotes the model's a₃. -/
theorem amplitude (hμ : 0 < μ) (hh : h = f*μ)
    (hreg : 1-(a/μ^2)*exp (h*s)^2 ≠ 0) :
    HasDerivAt (fun t => model (a/μ^2) (exp (h*t))) (velocity (a/μ^2) h (exp (h*s))) s ∧
    HasDerivAt (fun t => velocity (a/μ^2) h (exp (h*t)))
      (h^2*model (a/μ^2) (exp (h*s)) +
        8*a*f^2*(model (a/μ^2) (exp (h*s)))^3) s := by
  have hp : HasDerivAt (fun t => exp (h*t)) (h*exp (h*s)) s := by
    simpa only [mul_comm] using (hasDerivAt_const_mul (x := s) h).exp
  refine ⟨model_deriv hp hreg,?_⟩
  have he : 8*(a/μ^2)*h^2 = 8*a*f^2 := by rw [hh]; field_simp
  rw [← he]
  exact velocity_deriv hp hreg

theorem normalization (b : ℝ) (hh : 0 < h) :
    Tendsto (fun t : ℝ => model b (exp (h*t)) / exp (h*t)) atBot (𝓝 1) := by
  have hr : Tendsto (fun t : ℝ => exp (h*t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hh).mpr tendsto_id)
  have he : Tendsto (fun t : ℝ => (1-b*exp (h*t)^2)⁻¹) atBot (𝓝 1) := by
    simpa using (((hr.pow 2).const_mul b).const_sub 1).inv₀ (by norm_num)
  refine he.congr' (Eventually.of_forall fun t => ?_)
  dsimp only [model]
  rw [div_right_comm,div_self (Real.exp_pos _).ne',one_div]

/-- The value assigned by total division at the pole is irrelevant:
the model diverges on its positive branch as r approaches μ/√a. -/
theorem pole (hμ : 0 < μ) (ha : 0 < a) :
    let R := μ/Real.sqrt a
    0 < R ∧ (a/μ^2) * R^2 = 1 ∧
    (∀ r ∈ Ico 0 R, 0 < 1-(a/μ^2)*r^2) ∧
    Tendsto (model (a/μ^2)) (𝓝[<] R) atTop := by
  intro R
  have hR : 0 < R := by unfold R; positivity
  have hb : 0 < a/μ^2 := by positivity
  have he : (a/μ^2)*R^2 = 1 := by
    unfold R
    rw [div_pow,Real.sq_sqrt ha.le]
    field_simp
  have hp : ∀ r ∈ Ico 0 R, 0 < 1-(a/μ^2)*r^2 := by
    intro r hr
    exact sub_pos.mpr ((mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hr.2 hr.1 (by norm_num : (2:ℕ) ≠ 0)) hb).trans_eq he)
  refine ⟨hR,he,hp,?_⟩
  have hr : Tendsto (fun r : ℝ => r) (𝓝[<] R) (𝓝 R) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hd : Tendsto (fun r : ℝ => 1-(a/μ^2)*r^2) (𝓝[<] R) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht : Tendsto (fun r : ℝ => 1-(a/μ^2)*r^2) (𝓝[<] R)
          (𝓝 (1-(a/μ^2)*R^2)) := ((hr.pow 2).const_mul (a/μ^2)).const_sub 1
      rw [he,sub_self] at ht
      exact ht
    · filter_upwards [hr.eventually (lt_mem_nhds hR),self_mem_nhdsWithin] with x hx hy
      exact hp x ⟨hx.le,hy⟩
  change Tendsto (fun x : ℝ => x / (1-(a/μ^2)*x^2)) (𝓝[<] R) atTop
  simpa only [div_eq_mul_inv,Pi.inv_apply] using
    hr.pos_mul_atTop hR hd.inv_tendsto_nhdsGT_zero

/-- Exact geometric expansion of the *model*, independent of any
measurements of the third and fifth PDE coefficients. -/
theorem expansion (hb : |b*r^2| < 1) :
    HasSum (fun n : ℕ => b^n*r^(2*n+1)) (model b r) := by
  have hs := (hasSum_geometric_of_abs_lt_one hb).mul_right r
  convert hs using 1
  · funext n
    rw [mul_pow,pow_add,pow_mul,pow_one]
    ring
  · rw [model,div_eq_inv_mul]

/-- The cubic and quintic coefficients of this model, after the
rescalings in the remark, are a and a². -/
theorem model_coefficients (a : ℝ) (hμ : 0 < μ) :
    μ^2*(a/μ^2)^1 = a ∧ μ^4*(a/μ^2)^2 = a^2 := by
  constructor <;> field_simp

/-- On the positive real axis the model series converges precisely
inside the pole. This does not supply a converse to Proposition 3.18. -/
theorem model_radius (hμ : 0 < μ) (ha : 0 < a) (hr : 0 < r) :
    Summable (fun n : ℕ => (a/μ^2)^n*r^(2*n+1)) ↔ r < μ/Real.sqrt a := by
  have hpow : (fun n : ℕ => (a/μ^2)^n*r^(2*n+1)) =
      (fun n : ℕ => (a/μ^2*r^2)^n*r) := by
    funext n
    rw [mul_pow,pow_add,pow_mul,pow_one]
    ring
  have hp := pole hμ ha
  rw [hpow,summable_mul_right_iff hr.ne',summable_geometric_iff_norm_lt_one,
    Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine ⟨fun h => ?_,fun h => sub_pos.mp (hp.2.2.1 r ⟨hr.le,h⟩)⟩
  by_contra! he
  exact h.not_ge (hp.2.1.symm.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp.1.le he 2) (by positivity)))

end ScalarModel

/-- Numerical observations alone do not impose a limit. Even among
real polynomials, one can agree at every point in any finite collection
of positive sample locations and have any prescribed right limit at 0.
This is an interpolation statement, not a construction of PDE waves. -/
theorem finite_samples (S : Finset ℝ) (hs : ∀ t ∈ S, 0 < t) (samples : ℝ → ℝ) (target : ℝ) :
    ∃ P : Polynomial ℝ, (∀ t ∈ S, P.eval t = samples t) ∧
      Tendsto (fun x : ℝ => P.eval x) (𝓝[>] 0) (𝓝 target) := by
  classical
  let g := fun t : ℝ => if t = 0 then target else samples t
  let P := Lagrange.interpolate (insert 0 S) id g
  have he (t : ℝ) (ht : t ∈ insert 0 S) : P.eval t = g t :=
    Lagrange.eval_interpolate_at_node g (v := id) (fun _ _ _ _ h => h) ht
  refine ⟨P,?_,?_⟩
  · intro t ht
    exact (he t (Finset.mem_insert_of_mem ht)).trans (ite_eq_right (hs t ht).ne')
  · have hz : P.eval 0 = target := (he 0 (Finset.mem_insert_self ..)).trans (ite_eq_left rfl)
    rw [← hz]
    exact P.continuousWithinAt

end Gsqg.RadiusRemark
