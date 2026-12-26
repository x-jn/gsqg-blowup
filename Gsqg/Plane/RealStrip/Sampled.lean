module

public import Gsqg.Plane.RealStrip.GeneralMatrix
public import Gsqg.Plane.RealStrip.Readout

@[expose] public section

/-!
# S4 and the stretching interface for a prescribed sample

Use the physical time variable in the pointwise estimates and the
inverse clock in the Lipschitz estimate. The stretching induction uses the
restriction of the late estimates to a shorter closed interval.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralMatrix

open Set StripTimes

variable {P : Weighted.Front} {α d l T S f cA CA : ℝ} {C : ℕ → ℝ}
  {ν : ℝ → ℝ} {W : Path}

/-- Return to the original S4 formulation by using the full absolute error. -/
theorem Result.original (h : Result P α d l T S f cA CA C ν W) :
    Gsqg.GeneralMatrix.Result P α d l T S f cA CA C ν W := by
  refine ⟨h.continuous,h.trace,h.early,?_,h.positive,h.smooth⟩
  intro t ht hs
  exact (h.late t ht hs).weaken (by unfold Stretch.wave; positivity)
    le_rfl le_rfl (half_le_self (by positivity))

theorem Result.weaken (h : Result P α d l T S f cA CA C ν W)
    {cA' CA' : ℝ} {C' : ℕ → ℝ} (hc : cA' ≤ cA) (hC : CA ≤ CA') (hn : ∀ n, C n ≤ C' n) :
    Result P α d l T S f cA' CA' C' ν W := by
  obtain ⟨J,hJ⟩ := h.smooth
  obtain ⟨U',hu⟩ := h.transport
  have hD := mul_le_mul_of_nonneg_right hC (show 0 ≤ (nextScale l)⁻¹^78 by positivity)
  refine ⟨h.continuous,h.trace,?_,?_,h.positive,⟨J,hJ.weaken hD⟩,
    ⟨U',hu.weaken hD⟩,h.slices,h.profile⟩
  · intro t ht hs n
    have hq := q_pos l
    exact (h.early t ht hs n).trans (mul_le_mul_of_nonneg_right (hn n) (by positivity))
  · intro t ht hs
    exact (h.late t ht hs).weaken (by unfold Stretch.wave; positivity) hc hC le_rfl

end Gsqg.Plane.RealStrip.GeneralMatrix

namespace Gsqg.Plane.RealStrip.GeneralMatrixMoved

open Set Filter StripTimes
open MovingFrame (traceless)
open TimeChange (clock physical)
open Gsqg.StripMatrixLate (entriesOn)
open Gsqg.Plane.RealStrip.GeneralMatrix (Result shear)

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {P : Weighted.Front} {α d l T S f cA CA : ℝ} {C : ℕ → ℝ}
  {ν : ℝ → ℝ} {W : Path} {a : Offset T l}

/-- The full pointwise and time bounds in the moving-point assertion. -/
structure Sampled (P : Weighted.Front) (α d l T S f cA CA : ℝ) (C : ℕ → ℝ)
    (ν : ℝ → ℝ) (W : Path) (a : Offset T l) : Prop where
  trace : ∀ t ∈ Icc 0 T, traceless (sampleMatrix α d W a t)
  early : ∀ t ∈ Icc 0 T, clock T ν t ≤ -S → ∀ n : ℕ,
    ‖sampleMatrix α d W a t - EarlyStretch.base (shear P α)‖ ≤ C n * (q l)⁻¹ ^ n
  late : entriesOn cA CA T S (nextScale l) f ν (sampleMatrix α d W a)
  regular : FirstStretch.Regular (fun s => sampleMatrix α d W a (physical 0 T ν s))
    (Icc (-S) 0) (CA * (nextScale l)⁻¹^78)

theorem Sampled.weaken (h : Sampled P α d l T S f cA CA C ν W a)
    {cA' CA' : ℝ} {C' : ℕ → ℝ} (hc : cA' ≤ cA) (hC : CA ≤ CA') (hn : ∀ n, C n ≤ C' n) :
    Sampled P α d l T S f cA' CA' C' ν W a := by
  refine ⟨h.trace,?_,?_,h.regular.weaken (mul_le_mul_of_nonneg_right hC (by positivity))⟩
  · intro t ht hs n
    have hq := q_pos l
    exact (h.early t ht hs n).trans (mul_le_mul_of_nonneg_right (hn n) (by positivity))
  · intro t ht hs
    exact (h.late t ht hs).weaken (by unfold Stretch.wave; positivity) hc hC le_rfl

theorem Sampled.assigned {τ : ℝ} (h : Sampled P α d l T S f cA CA C ν W a)
    (hc : 0 ≤ CA) (hq : C 500 ≤ q l) (hw : 2*τ*nextScale l^40 ≤ S) :
    AssignedStretch.Entries T (q l) (nextScale l) S (shear P α) cA CA f τ ν
      (sampleMatrix α d W a) :=
  AssignedStretch.Entries.of_S4 hq hc (fun t ht hs => h.early t ht hs 500) h.late
    (h.regular.restrict (Icc_subset_Icc (neg_le_neg hw) le_rfl))

/-- Both scale tests required by the stretching induction. -/
theorem uniform_assigned {τ c₀ : ℝ} (hc₀ : 0 < c₀) (ht : 0 < τ) (hi : ℝ)
    (C : ℕ → ℝ) (hc : 0 ≤ CA) :
    ∀ᶠ l in atTop, ∀ {P : Weighted.Front} {α d T f cA : ℝ} {ν : ℝ → ℝ} {W : Path}
      {a : Offset T l}, 0 < f → f ≤ hi →
      let S := FirstScale.duration c₀ f (nextScale l)
      Sampled P α d l T S f cA CA C ν W a →
      AssignedStretch.Entries T (q l) (nextScale l) S (shear P α) cA CA f τ ν
        (sampleMatrix α d W a) := by
  filter_upwards [tendsto_q.eventually_ge_atTop (C 500),
    Gsqg.StripMatrixLate.duration_eventually hc₀ ht hi] with l hq hw
  intro P α d T f cA ν W a hf hf' S h
  exact h.assigned hc hq (hw f hf hf').2

end Gsqg.Plane.RealStrip.GeneralMatrixMoved
