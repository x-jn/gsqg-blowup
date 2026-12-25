module

public import Gsqg.Mixed
public import Gsqg.TimeWeight
public import Gsqg.FirstScale
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Weighted exterior mass for the first strip

Proposition 5.13, Step 3, (st:psiper). The two input coefficients are
sampled at κ = λ_f k. The undifferentiated one is used only away from
zero. The derivative is retained at zero too. Estimates on arbitrary
families, including differences, are taken before the counting integral.
-/

noncomputable section

open Filter Real Set MeasureTheory
open scoped Topology
namespace Gsqg.ExteriorLattice
open Mixed FirstScale

variable {P : Type*} {α c f V : ℝ} {N : ℕ} {F G : P → ℝ → ℂ}

def envelope (n : ℤ) : ℝ := (if n = 0 then 1 else 0) + 1 / (n:ℝ)^2

theorem envelope_nonneg (n : ℤ) : 0 ≤ envelope n := by
  unfold envelope
  split <;> positivity

theorem summable_envelope : Summable envelope := by
  have hs : Summable (fun n : ℤ => if n = 0 then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by simp)
  exact hs.add (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2:ℕ)))

def prefactor (c : ℝ) := 1 + (1/c)^2 * 2 * (1/c) * 4096 * (2 * (32/c)^2)

def cost (c : ℝ) := prefactor c * ∑' n, envelope n

def weight (f k : ℝ) := (1+|k|)^2 * exp (f/16 * |k|)

def psi (f : ℝ) (F G : P → ℝ → ℂ) (k : ℝ) : ℝ :=
  (⨆ p, ‖G p (f*k)‖) + if k = 0 then 0 else ⨆ p, ‖F p (f*k)‖

def weighted (f : ℝ) (F G : P → ℝ → ℂ) (k : ℝ) :=
  weight f k * psi f F G k

/-- The unweighted coefficient bounds before (st:psiper). The index P
can be taken to be time times the union of the two closed discs. -/
structure Bounds (α f V : ℝ) (N : ℕ) (F G : P → ℝ → ℂ) : Prop where
  nonneg : 0 ≤ V
  zero : ∀ p, ‖G p 0‖ ≤ V
  modes : ∀ n : ℤ, n ≠ 0 → ∀ p,
    let u := f * ((n:ℝ)/N)
    ‖F p u‖ ≤ V * |u|^(α-1) * exp (-|u| / 8) ∧
    ‖G p u‖ ≤ V * |u|^(α-1) * exp (-|u| / 8)

theorem cost_nonneg (hc : 0 < c) : 0 ≤ cost c := by
  have hs : 0 ≤ ∑' n, envelope n := tsum_nonneg envelope_nonneg
  unfold cost prefactor
  positivity

/-- One spacing on the physical grid is a lower bound for every
nonzero frequency. -/
theorem grid_lower (hN : 0 < N) (hc : 0 < c) (hf : c ≤ f) {n : ℤ} (hn : n ≠ 0) :
    c/N ≤ |f * ((n:ℝ)/N)| := by
  have hn' : 1 ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hf' := hc.trans_le hf
  rw [abs_mul,abs_of_pos hf',abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hf.trans (le_mul_of_one_le_right hf'.le hn')) (by positivity)

/-- A single estimate for the two nonpositive exponents α−1 and −α. -/
theorem inverse_power {x z : ℝ} (hN : 0 < N) (hc : 0 < c) (hc' : c ≤ 1)
    (hx : c/N ≤ x) (hz : z ∈ Icc (-1) 0) : x ^ z ≤ N * (1 / c) := by
  have hm : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < c/N := by positivity
  have hl : c/N ≤ 1 := (div_le_one (by positivity)).mpr (hc'.trans hm)
  refine (Real.rpow_le_rpow_of_nonpos hp hx hz.2).trans
    ((Real.rpow_le_rpow_of_exponent_ge hp hl hz.1).trans_eq ?_)
  rw [Real.rpow_neg_one, inv_div, mul_one_div]

/-- The last exponential factor pays for a summable two-sided series.
This coarse polynomial loss is uniform in the mode number. -/
theorem exponential_tail (hN : 0 < N) (hc : 0 < c) (hf : c ≤ f) {n : ℤ} (hn : n ≠ 0) :
    exp (-(|f * ((n:ℝ)/N)| / 32)) ≤
      2 * (32 / c)^2 * (N:ℝ)^2 * (1 / (n:ℝ)^2) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hf' := hc.trans_le hf
  have h : 0 < c * |(n:ℝ)| / N / 32 := by positivity
  have hb := Real.pow_div_factorial_le_exp _ h.le 2
  norm_num at hb
  calc
    _ ≤ exp (-(c * |(n:ℝ)| / N / 32)) := by
      rw [abs_mul,abs_of_pos hf',abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)),← mul_div_assoc]
      gcongr
    _ ≤ ((c * |(n:ℝ)| / N / 32)^2 / 2)⁻¹ := by
      rw [exp_neg]
      exact inv_anti₀ (by positivity) hb
    _ = _ := by
      rw [div_pow,div_pow,mul_pow,sq_abs]
      field_simp

theorem weight_control (hc : 0 < c) (hc' : c ≤ 1) (hf : c ≤ f) (k : ℝ) :
    weight f k * exp (-|f*k|/8) ≤ (1/c)^2 * (4096 * exp (-(|f*k|/32))) := by
  have hf' := hc.trans_le hf
  have hl : 1+|k| ≤ (1/c) * (1+|f*k|) := by
    rw [abs_mul,abs_of_pos hf',one_div,← div_eq_inv_mul]
    exact (le_div_iff₀ hc).mpr (by nlinarith [mul_le_mul_of_nonneg_right hf (abs_nonneg k)])
  have he : f/16 * |k| ≤ |f*k| / 16 := by rw [abs_mul,abs_of_pos hf']; exact le_of_eq (by ring)
  unfold weight
  calc
    _ ≤ ((1/c) * (1+|f*k|))^2 * exp (f/16 * |k|) * exp (-|f*k|/8) := by gcongr
    _ = (1/c)^2 * (exp (f/16 * |k|) * (1+|f*k|)^2 * exp (-|f*k|/8)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (TimeWeight.polynomial_exp_le (abs_nonneg _) he le_rfl) (sq_nonneg _)

theorem psi_nonneg (f : ℝ) (F G : P → ℝ → ℂ) (k : ℝ) : 0 ≤ psi f F G k := by
  apply add_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)
  split
  · exact le_rfl
  · exact Real.iSup_nonneg fun _ => norm_nonneg _

theorem weighted_nonneg (f : ℝ) (F G : P → ℝ → ℂ) (k : ℝ) : 0 ≤ weighted f F G k :=
  mul_nonneg (by unfold weight; positivity) (psi_nonneg _ _ _ _)

@[simp] theorem weighted_zero (f : ℝ) (F G : P → ℝ → ℂ) :
    weighted f F G 0 = ⨆ p, ‖G p 0‖ := by simp [weighted,weight,psi]

variable [Nonempty P]

theorem Bounds.weighted_le (h : Bounds α f V N F G) (hN : 0 < N) (hα : 0 < α)
    (ha : α < 1) (hc : 0 < c) (hc' : c ≤ 1) (hf : c ≤ f) (n : ℤ) :
    weighted f F G (firstGrid N hN n) ≤ prefactor c * V * (N:ℝ)^3 * envelope n := by
  have hv := h.nonneg
  have hp : 1 ≤ prefactor c := by unfold prefactor; exact le_add_of_nonneg_right (by positivity)
  have hnp : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [firstGrid_apply]
  by_cases hn : n = 0
  · subst n
    simp only [Int.cast_zero, zero_div, weighted_zero]
    refine (ciSup_le h.zero).trans ?_
    rw [show envelope 0 = 1 by simp [envelope],mul_one]
    calc
      V = 1 * V * 1^3 := by ring
      _ ≤ _ := by gcongr
  let k := (n:ℝ) / N
  have hk : k ≠ 0 := div_ne_zero (by exact_mod_cast hn) (by positivity)
  have hb : psi f F G k ≤ 2 * V * |f*k|^(α-1) * exp (-|f*k|/8) := by
    unfold psi
    rw [ite_eq_right hk, mul_assoc 2 V, mul_assoc 2, two_mul]
    exact add_le_add (ciSup_le fun p => (h.modes n hn p).2)
      (ciSup_le fun p => (h.modes n hn p).1)
  have hi : |f*k|^(α-1) ≤ N * (1/c) :=
    inverse_power hN hc hc' (grid_lower hN hc hf hn) ⟨by linarith, by linarith⟩
  have ht := exponential_tail hN hc hf hn
  have hw := weight_control hc hc' hf k
  have hw' : 0 ≤ weight f k := by unfold weight; positivity
  calc
    _ ≤ weight f k * (2 * V * |f*k|^(α-1) * exp (-|f*k|/8)) :=
      mul_le_mul_of_nonneg_left hb hw'
    _ = 2 * V * |f*k|^(α-1) * (weight f k * exp (-|f*k|/8)) := by ring
    _ ≤ 2 * V * (N * (1/c)) * ((1/c)^2 * (4096 *
        (2 * (32 / c)^2 * (N:ℝ)^2 * (1 / (n:ℝ)^2)))) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity)) _ (by positivity)
        (by positivity)
      exact hw.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num))
        (sq_nonneg _))
    _ = ((1/c)^2 * 2 * (1/c) * 4096 * (2 * (32/c)^2)) * V * (N:ℝ)^3 * envelope n := by
      rw [envelope,ite_eq_right hn]
      ring
    _ ≤ _ := by
      have he := envelope_nonneg n
      unfold prefactor
      gcongr
      exact le_add_of_nonneg_left zero_le_one

/-- Count every atom exactly once. No regularity of the supremum as a
function on the complement of the grid is needed. -/
theorem Bounds.integral (h : Bounds α f V N F G) (hN : 0 < N) (hα : 0 < α)
    (ha : α < 1) (hc : 0 < c) (hc' : c ≤ 1) (hf : c ≤ f) :
    Integrable (weighted f F G) (first N hN) ∧
      (∫ k, weighted f F G k ∂first N hN) ≤ cost c * V * (N:ℝ)^3 := by
  have hb := h.weighted_le hN hα ha hc hc' hf
  have hi := summable_envelope.mul_left (prefactor c * V * (N:ℝ)^3)
  have hs : Summable fun n => weighted f F G (firstGrid N hN n) :=
    hi.of_nonneg_of_le (fun _ => weighted_nonneg ..) hb
  have hI := (integrable_atoms_iff (firstGrid N hN) (f := weighted f F G)).mpr hs.norm
  refine ⟨hI, ?_⟩
  rw [first, integral_atoms hI]
  refine (hs.tsum_le_tsum hb hi).trans_eq ?_
  rw [tsum_mul_left, cost]
  ring

/-- No count is paid for a spurious Lebesgue component. Even the
coarse N⁴ prefactor is negligible uniformly in the first-strip data. -/
theorem absorb {K c₁ : ℝ} (hα : 0 < α) (ha : α < 1) (hK : 0 ≤ K) (hc₁ : 0 < c₁) :
    ∀ᶠ L : ℝ in atTop,
      K * (waveCount α L : ℝ)^4 * exp (-(c₁*L)) ≤ exp (-(c₁*L)/2) := by
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (countExponent α * (4:ℕ)) (c₁/2) (by positivity)).const_mul K
  rw [mul_zero] at hlim
  filter_upwards [eventually_ge_atTop (2:ℝ), hlim.eventually (gt_mem_nhds zero_lt_one)]
    with L hL ht
  have hp : 0 < L := by linarith
  have hn := (waveCount_bounds hα ha hL).2.2
  rw [Real.rpow_mul_natCast hp.le] at ht
  calc
    _ ≤ K * (L^countExponent α)^4 * exp (-(c₁*L)) := by gcongr
    _ = K * ((L^countExponent α)^4 * exp (-(c₁/2)*L)) * exp (-(c₁*L)/2) := by
      rw [mul_assoc K, mul_assoc, mul_assoc, ← exp_add]
      congr 3
      ring
    _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le ht.le

/-- The estimate (st:psiper) at N = ⌈L^(200/α)⌉ and δ₁ = f/N from the
raw Fourier estimates in the preceding display. The frequency lower
bound c can always be reduced to min c 1. -/
theorem psiper {C c₁ : ℝ} (hα : 0 < α) (ha : α < 1) (hc : 0 < c)
    (hc' : c ≤ 1) (hC : 0 ≤ C) (hc₁ : 0 < c₁) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : ℝ}, c ≤ f → ∀ (F G : P → ℝ → ℂ),
      let N := waveCount α L
      Bounds α f (C * (f/N)^(-α) * exp (-(c₁*L))) N F G →
        ∃ hN : 0 < N, Integrable (weighted f F G) (first N hN) ∧
          (∫ k, weighted f F G k ∂first N hN) ≤ exp (-(c₁*L)/2) := by
  have hp := cost_nonneg hc
  filter_upwards [eventually_ge_atTop (2:ℝ),
    absorb (K := cost c * C * (1/c)) hα ha (by positivity) hc₁] with L hL hab
  intro f hf F G N h
  have hN : 0 < N := by
    have hnp : 0 < (N:ℝ) := (by linarith : 0 < L).trans_le (waveCount_bounds hα ha hL).2.1
    exact_mod_cast hnp
  have hinv : (f/N)^(-α) ≤ (N:ℝ) * (1/c) :=
    inverse_power hN hc hc' (div_le_div_of_nonneg_right hf (by positivity)) ⟨by linarith,by linarith⟩
  obtain ⟨hi,hi'⟩ := h.integral hN hα ha hc hc' hf
  refine ⟨hN,hi,hi'.trans ?_⟩
  calc
    _ ≤ cost c * (C * ((N:ℝ) * (1/c)) * exp (-(c₁*L))) * (N:ℝ)^3 := by gcongr
    _ = cost c * C * (1/c) * (N:ℝ)^4 * exp (-(c₁*L)) := by ring
    _ ≤ _ := hab

omit [Nonempty P] in
theorem Bounds.bounded (h : Bounds α f V N F G) (hN : 0 < N) (n : ℤ) :
    let k := firstGrid N hN n
    BddAbove (range fun p => ‖G p (f*k)‖) ∧ (k ≠ 0 → BddAbove (range fun p => ‖F p (f*k)‖)) := by
  by_cases hn : n = 0
  · subst n
    simpa using (show BddAbove (range fun p => ‖G p 0‖) from ⟨V,by
      rintro _ ⟨p,rfl⟩
      exact h.zero p⟩)
  · let u := f * ((n:ℝ)/N)
    let m := V * |u|^(α-1) * exp (-|u| / 8)
    refine ⟨⟨m,?_⟩,fun _ => ⟨m,?_⟩⟩
    · rintro _ ⟨p,rfl⟩
      exact (h.modes n hn p).2
    · rintro _ ⟨p,rfl⟩
      exact (h.modes n hn p).1

theorem sup_sub (A B : P → ℂ) (hb : BddAbove (range fun p => ‖B p‖))
    (hd : BddAbove (range fun p => ‖A p - B p‖)) :
    (⨆ p, ‖A p‖) ≤ (⨆ p, ‖B p‖) + (⨆ p, ‖A p - B p‖) := by
  apply ciSup_le
  intro p
  exact (show ‖A p‖ ≤ ‖B p‖ + ‖A p - B p‖ by
    simpa using norm_add_le (B p) (A p - B p)).trans
      (add_le_add (le_ciSup hb p) (le_ciSup hd p))

theorem weighted_triangle {F' G' : P → ℝ → ℂ} {V' : ℝ}
    (h : Bounds α f V N F' G') (d : Bounds α f V' N (F-F') (G-G'))
    (hN : 0 < N) (n : ℤ) :
    let k := firstGrid N hN n
    weighted f F G k ≤ weighted f F' G' k + weighted f (F-F') (G-G') k := by
  intro k
  have hg := sup_sub (fun p => G p (f*k)) (fun p => G' p (f*k))
    (h.bounded hN n).1 (d.bounded hN n).1
  unfold weighted psi
  rw [← mul_add,add_add_add_comm]
  refine mul_le_mul_of_nonneg_left (add_le_add hg ?_) (by unfold weight; positivity)
  split
  · simp
  · rename_i hk
    exact sup_sub (fun p => F p (f*k)) (fun p => F' p (f*k))
      ((h.bounded hN n).2 hk) ((d.bounded hN n).2 hk)

section Dependence

variable {Z : Type*} [PseudoMetricSpace Z] {U W : Z → P → ℝ → ℂ} {C : ℝ}

/-- Fixed-scale weighted norm of a difference with an arbitrary
parameter metric, for example the uniform-in-time L¹ distance. -/
theorem difference_mass (hN : 0 < N) (hα : 0 < α) (ha : α < 1)
    (hc : 0 < c) (hc' : c ≤ 1) (hf : c ≤ f)
    (hd : ∀ x y, Bounds α f (C * dist x y) N (U x - U y) (W x - W y)) (x y : Z) :
    Integrable (weighted f (U x - U y) (W x - W y)) (first N hN) ∧
      (∫ k, weighted f (U x - U y) (W x - W y) k ∂first N hN) ≤
        cost c * C * (N:ℝ)^3 * dist x y := by
  obtain ⟨hi,h⟩ := (hd x y).integral hN hα ha hc hc' hf
  exact ⟨hi,h.trans_eq (by ring)⟩

/-- Lipschitz dependence of the scalar weighted mass, including the
vertical derivative at the atom k = 0. -/
theorem lipschitz (hN : 0 < N) (hα : 0 < α) (ha : α < 1)
    (hc : 0 < c) (hc' : c ≤ 1) (hf : c ≤ f) (hC : 0 ≤ C)
    (h : ∀ x, Bounds α f V N (U x) (W x))
    (hd : ∀ x y, Bounds α f (C * dist x y) N (U x - U y) (W x - W y)) :
    LipschitzWith ⟨cost c * C * (N:ℝ)^3,by have := cost_nonneg hc; positivity⟩
      (fun x => ∫ k, weighted f (U x) (W x) k ∂first N hN) := by
  let A (x) := ∫ k, weighted f (U x) (W x) k ∂first N hN
  have hi (x) := ((h x).integral hN hα ha hc hc' hf).1
  have hs (x y) : A x ≤ A y + cost c * C * (N:ℝ)^3 * dist x y := by
    obtain ⟨hv,hb⟩ := difference_mass hN hα ha hc hc' hf hd x y
    refine le_trans ?_ (add_le_add_right hb (A y))
    unfold A
    rw [← integral_add (hi y) hv]
    exact integral_mono_ae (hi x) ((hi y).add hv)
      (ae_atoms_iff.mpr (weighted_triangle (h y) (hd x y) hN))
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq]
  change |A x - A y| ≤ cost c * C * (N:ℝ)^3 * dist x y
  have hb := hs y x
  rw [dist_comm] at hb
  exact abs_le.mpr ⟨by linarith, by linarith [hs x y]⟩

end Dependence

end Gsqg.ExteriorLattice
