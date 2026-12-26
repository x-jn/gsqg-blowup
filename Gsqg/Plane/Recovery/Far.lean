module

public import Gsqg.Plane.Recovery.FarIntegral
public import Gsqg.Plane.Recovery.FarMass

@[expose] public section

/-!
# Gevrey estimates for the current and later plane strips

A single weighted mass controls all positive derivatives of the far
field. Oddness recovers its value from the first derivatives on the box.
Both terms use the same Gevrey constant, chosen before the rate and the
cutoff exponent.
-/

noncomputable section
open Set Filter Metric Real MeasureTheory
open scoped Topology ContDiff

namespace Gsqg.Plane.Recovery.Far

open MixedDeriv StripGevrey Compactness
open StripEstimate (weight_order jet_smul)
open Spread (height count)

variable {α C : ℝ} {ρ : ℝ → ℝ}

/-- Every order is measured in terms of the first-derivative weight. -/
theorem positive_bound (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {d : ℝ}, 0 < d →
      ∀ {f : Field}, Measurable f → HasCompactSupport f → (∀ y, f y ∈ Icc (0:ℝ) 1) →
      ∀ (ν : ℝ) (x : Point) (w : List (Fin 2)), 1 ≤ w.length →
        Kernel.radius (jet w (field α ρ d ν f) x) ≤
          2 * (|ν| * d * mass α d f x) * A^(w.length+1) *
            (w.length.factorial:ℝ)^2 / d^w.length := by
  obtain ⟨A,hA,ha⟩ := kernel_bounds hα h1 hc
  refine ⟨A,hA,?_⟩
  intro d hd f hf hk hu ν x w hw
  let L := A^(w.length+1) * (w.length.factorial:ℝ)^2
  let M := L * (d / d^w.length)
  have hL : 0 ≤ L := by unfold L; positivity
  have hs := kernel_smooth hc hd α
  have hi := (mass_integrable α hd hf hk hu x).const_mul M
  have hb (y : Point) :
      ‖f y • jet w (kernel α ρ d) (x-y)‖ ≤ M * (‖f y‖ * StripEstimate.weight α d (x-y)) := by
    have hj := (jet_bound (hs.contDiffAt (x := x-y)) w).trans (ha hd _ _)
    have hg := hj.trans (mul_le_mul_of_nonneg_left (weight_order α hd (x-y) hw) hL)
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans_eq ?_
    unfold M L
    ring
  have h := norm_integral_le_of_norm_le hi (.of_forall hb)
  rw [integral_const_mul] at h
  rw [field,jet_smul,Pi.smul_apply,jet_convolve hf hk hu hs,Kernel.convolve_eq]
  refine (Kernel.radius_le _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (abs_nonneg ν))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold mass M L
  ring

theorem third_criterion (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C)
    (he : ∀ x, ρ (-x) = ρ x) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {D d R : ℝ}, 0 < D → 0 < d → 0 < R →
      ∀ {f : Field} {ν : ℝ}, Measurable f → HasCompactSupport f →
      (∀ y, f y ∈ Icc (0:ℝ) 1) → (∀ y, f (-y) = f y) →
      (∀ x ∈ box R, (1 + 8*R*A/d) * (2 * (|ν| * d * mass α d f x)) ≤ (1/3) * D^(-α/2)) →
        Third α D A d R (field α ρ d ν f) := by
  obtain ⟨A,hA,ha⟩ := positive_bound hα h1 hc
  refine ⟨A,hA,?_⟩
  intro D d R hD hd hr f ν hf hk hu ho hsmall
  refine (StripFraction.of_positive hr hd (zero_lt_one.trans_le hA) hD (by norm_num)
    (fun _ _ => (smooth hc hd α ν hf hk hu).contDiffAt) (odd he ho α d ν)
    ?_ hsmall (fun x _ => ha hd hf hk hu ν x)).third
  intro x
  have := mass_nonneg α hd f x
  positivity

/-- The first estimate applies to the unmasked current strip. The second
applies directly to the later profile after multiplication by the fixed
indicator of the exterior of the exclusion rectangle. -/
theorem thirds (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C)
    (he : ∀ x, ρ (-x) = ρ x) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {CM c : ℝ}, 0 ≤ CM → 0 < c →
      ∀ᶠ b : ℝ in atTop, ∀ n : ℕ,
        let q := Scales.Q b (n+1)
        let D := Scales.D α b n
        let d := D/(100*q^CM)
        let R := D*q^1000
        (∀ {f : Field} {ν : ℝ} {U : Set Point}, Continuous f → HasCompactSupport f →
          (∀ y, f y ∈ Icc (0:ℝ) 1) → (∀ y, f (-y) = f y) → |ν| ≤ 2 * Scales.H b (n+1) →
          0 ∈ U → (∀ y, f y ≠ 0 → y ∈ U) →
          (∀ z, 1 ≤ z → z ≤ SpreadPhysical.maxRadius b n →
            height U z ≤ q^(10/α + 8*count α) *
              (z^(α/4) + z*(SpreadPhysical.maxRadius b n)^(-α))) →
          Third α D A d R (field α ρ d ν f)) ∧
        (∀ {f : Field} {ν : ℝ}, Measurable f → HasCompactSupport f →
          (∀ y, f y ∈ Icc (0:ℝ) 1) → (∀ y, f (-y) = f y) →
          |ν| ≤ exp (-c * Scales.L b (n+1)) → Third α D A d R (field α ρ d ν f)) := by
  obtain ⟨A,hA,ha⟩ := third_criterion hα h1 hc he
  have hA0 := zero_lt_one.trans_le hA
  refine ⟨A,hA,?_⟩
  intro CM c hCM hc'
  filter_upwards [self_small hα h1 hA0 hCM,late_small hα h1 hA0 hCM hc'] with b hs hl n
  intro q D d R
  have hD : 0 < D := exp_pos _
  have hq : 0 < q := Scales.Q_pos _ _
  have hd : 0 < d := by unfold d; positivity
  have hr : 0 < R := by unfold R; positivity
  constructor
  · intro f ν U hf hk hu ho hν h0 hsup hY
    exact ha hD hd hr hf.measurable hk hu ho
      (fun x hx => hs n hf hk hu hν h0 hsup hY x (mem_closedBall_zero_iff.mp hx))
  · intro f ν hf hk hu ho hν
    exact ha hD hd hr hf hk hu ho (fun x _ => hl n hk hu hν x)

end Gsqg.Plane.Recovery.Far
