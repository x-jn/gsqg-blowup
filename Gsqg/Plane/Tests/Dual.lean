module

public import Gsqg.Plane.Statement
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Dual test functions supported in an annulus

An annihilator of the range of the integral map would give a continuous
linear combination vanishing against all bumps in the annulus. Testing
near a point of fixed sign proves pointwise vanishing there. Independence
therefore gives the whole finite-dimensional target as the range.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff Topology

namespace Gsqg.Plane.Tests

private def Annular (q : Data) : Prop :=
  ∀ x ∈ tsupport (q : E → ℝ), 7 < ‖x‖ ∧ ‖x‖ < 8

private theorem Annular.compact {q : Data} (hq : Annular q) :
    HasCompactSupport (q : E → ℝ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 8) ?_
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact (hq x (subset_tsupport _ hx)).2.le

private theorem Annular.integrable_mul {q : Data} (hq : Annular q)
    {f : E → ℝ} (hf : Continuous f) :
    Integrable (fun x : E => f x * q x) :=
  (hf.mul q.continuous).integrable_of_hasCompactSupport
    (hq.compact.mul_left (f := f))

/-- A nonzero continuous function has a nonzero pairing with a bump in
any open annulus where it takes a nonzero value. -/
private theorem vanish_on_annulus {f : E → ℝ} (hf : Continuous f)
    (hh : ∀ q : Data, Annular q → (∫ x, f x * q x) = 0)
    (x : E) (hx : 7 < ‖x‖) (hx' : ‖x‖ < 8) : f x = 0 := by
  by_contra hn
  let U := {y : E | (7 < ‖y‖ ∧ ‖y‖ < 8) ∧ 0 < f x * f y}
  have hopen : IsOpen U := by
    change IsOpen (({y : E | 7 < ‖y‖} ∩ {y : E | ‖y‖ < 8}) ∩ {y : E | 0 < f x * f y})
    exact ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).inter
      (isOpen_lt continuous_const (continuous_const.mul hf))
  have hxU : x ∈ U := ⟨⟨hx, hx'⟩, mul_self_pos.mpr hn⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hopen x hxU
  let b : ContDiffBump x :=
    ⟨r / 2 / 2, r / 2, half_pos (half_pos hr), half_lt_self (half_pos hr)⟩
  let q : Data := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hq1 : q x = 1 := b.eventuallyEq_one.eq_of_nhds
  have hqU (y : E) (hy : y ∈ tsupport (q : E → ℝ)) : y ∈ U := by
    apply hrU
    change y ∈ tsupport (b : E → ℝ) at hy
    rw [b.tsupport_eq] at hy
    exact closedBall_subset_ball (half_lt_self hr) hy
  have hq : Annular q := fun y hy => (hqU y hy).1
  let G := fun y : E => f x * (f y * q y)
  have hc : Continuous G := continuous_const.mul (hf.mul q.continuous)
  have hk : HasCompactSupport G :=
    (hq.compact.mul_left (f := f)).mul_left (f := fun _ => f x)
  have hp : 0 ≤ G := by
    intro y
    change 0 ≤ f x * (f y * q y)
    rw [← mul_assoc]
    rcases eq_or_ne (q y) 0 with h | h
    · rw [h, mul_zero]
    · exact mul_nonneg (hqU y (subset_tsupport _ h)).2.le (b.nonneg' y)
  have hnx : G x ≠ 0 := by
    change f x * (f x * q x) ≠ 0
    rw [hq1, mul_one]
    exact mul_ne_zero hn hn
  have hp' : 0 < ∫ y, G y :=
    hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hk hp hnx
  unfold G at hp'
  rw [integral_const_mul, hh q hq, mul_zero] at hp'
  exact (lt_irrefl 0) hp'

variable {ι : Type}

/-- Range of the pairing map on annular Schwartz functions. -/
private def pairingRange (P : ι → E → ℝ) (hP : ∀ i, Continuous (P i)) :
    Submodule ℝ (ι → ℝ) where
  carrier := {v | ∃ q : Data, Annular q ∧ ∀ i, (∫ x, P i x * q x) = v i}
  zero_mem' := by
    refine ⟨0, ?_, fun i => ?_⟩
    · intro x hx
      change x ∈ tsupport (fun _ : E => (0:ℝ)) at hx
      simp at hx
    change (∫ x, P i x * (0 : ℝ)) = 0
    simp
  add_mem' := by
    rintro v w ⟨q, hq, he⟩ ⟨q', hq', he'⟩
    refine ⟨q + q', ?_, fun i => ?_⟩
    · intro x hx
      rcases tsupport_add (q : E → ℝ) (q' : E → ℝ) hx with h | h
      · exact hq x h
      · exact hq' x h
    · change (∫ x, P i x * (q x + q' x)) = v i + w i
      simp only [mul_add]
      rw [integral_add (hq.integrable_mul (hP i)) (hq'.integrable_mul (hP i)), he i, he' i]
  smul_mem' := by
    rintro a v ⟨q, hq, he⟩
    refine ⟨a • q, ?_, fun i => ?_⟩
    · intro x hx
      exact hq x (tsupport_smul_subset_right (fun _ => a) (q : E → ℝ) hx)
    · change (∫ x, P i x * (a * q x)) = a * v i
      have hmul (x : E) := mul_left_comm (P i x) a (q x)
      simp_rw [hmul]
      rw [integral_const_mul, he i]

variable [Fintype ι] [DecidableEq ι]

private def unitVector (i : ι) (j : ι) : ℝ := if j = i then 1 else 0

private theorem eval_sum (φ : (ι → ℝ) →ₗ[ℝ] ℝ) (v : ι → ℝ) :
    φ v = ∑ i, φ (unitVector i) * v i := by
  have hv : v = ∑ i, v i • unitVector i := by
    funext j
    simp [Finset.sum_apply, unitVector, mul_ite]
  calc
    φ v = φ (∑ i, v i • unitVector i) := congrArg φ hv
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
private theorem integral_combination (P : ι → E → ℝ) (hP : ∀ i, Continuous (P i))
    (c : ι → ℝ) {q : Data} (hq : Annular q) :
    (∫ x, (∑ i, c i * P i x) * q x) = ∑ i, c i * ∫ x, P i x * q x := by
  have hi (i : ι) : Integrable (fun x => c i * (P i x * q x)) :=
    (hq.integrable_mul (hP i)).const_mul _
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_const_mul]

/-- For independent tests, each coordinate vector is realized by pairing
against a real Schwartz function vanishing off the open annulus. -/
theorem exists_dual_tsupport (P : ι → E → ℝ) (hP : ∀ i, Continuous (P i))
    (hi : ∀ c : ι → ℝ, (∀ x : E, 7 < ‖x‖ → ‖x‖ < 8 →
      ∑ i, c i * P i x = 0) → ∀ i, c i = 0) :
    ∃ q : ι → Data, (∀ i x, x ∈ tsupport (q i : E → ℝ) → 7 < ‖x‖ ∧ ‖x‖ < 8) ∧
      ∀ i j, (∫ x, P i x * q j x) = if i = j then 1 else 0 := by
  have hs (v : ι → ℝ) : v ∈ pairingRange P hP := by
    by_contra hn
    obtain ⟨φ, hφ, hk⟩ := Submodule.exists_le_ker_of_notMem hn
    let c := fun i => φ (unitVector i)
    let f := fun x : E => ∑ i, c i * P i x
    have hc : Continuous f :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (hP i)
    have hh (q : Data) (hq : Annular q) : (∫ x, f x * q x) = 0 := by
      let w := fun i => ∫ x, P i x * q x
      have hw : w ∈ pairingRange P hP := ⟨q, hq, fun _ => rfl⟩
      have hz : φ w = 0 := hk hw
      exact (integral_combination P hP c hq).trans ((eval_sum φ w).symm.trans hz)
    have hcz := hi c (vanish_on_annulus hc hh)
    apply hφ
    rw [eval_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [show φ (unitVector i) = 0 from hcz i, zero_mul]
  have hunit (j : ι) : ∃ q : Data, Annular q ∧
      ∀ i, (∫ x, P i x * q x) = unitVector j i := hs (unitVector j)
  choose q hq he using hunit
  exact ⟨q, hq, fun i j => he j i⟩

theorem exists_dual (P : ι → E → ℝ) (hP : ∀ i, Continuous (P i))
    (hi : ∀ c : ι → ℝ, (∀ x : E, 7 < ‖x‖ → ‖x‖ < 8 →
      ∑ i, c i * P i x = 0) → ∀ i, c i = 0) :
    ∃ q : ι → Data, (∀ i x, q i x ≠ 0 → 7 < ‖x‖ ∧ ‖x‖ < 8) ∧
      ∀ i j, (∫ x, P i x * q j x) = if i = j then 1 else 0 := by
  obtain ⟨q,hq,he⟩ := exists_dual_tsupport P hP hi
  exact ⟨q,fun i x hx => hq i x (subset_tsupport _ hx),he⟩

end Gsqg.Plane.Tests
