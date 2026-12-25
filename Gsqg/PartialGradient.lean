module

public import Gsqg.StripSeries
public import Gsqg.Shear
public import Gsqg.Uniqueness
public import Gsqg.Transport

@[expose] public section

/-!
# Uniform velocity gradient of transported partial sums

The final contradiction in `ou:main` uses a single inverse flow, hence a
single Lipschitz constant for every partial sum. For `α < 1` the integrable
velocity kernel allows us to commute one derivative onto the scalar. This
also proves the bound away from the origin and for arbitrary finite sets of
strips. The bounds below do not depend on the truncation index.
-/

noncomputable section

open Set
open scoped ContDiff NNReal

namespace Gsqg.Uniqueness

/-- The two-field estimate on the period cell implies the global single-field
estimate for the actual velocity constructed from Fourier coefficients. -/
theorem OperatorBound.synthesis {α C : ℝ} (hb : OperatorBound α C) (hα : α ≤ 2)
    (f : Field) (hf : SmoothPeriodic f) (M : ℝ) (_ : 0 ≤ M)
    (hm : ∀ z, |f z| ≤ M) (z : Point) :
    ‖Synthesis.velocity α f z‖ ≤ C * M := by
  have hzero : SmoothPeriodic (fun _ => 0) := ⟨contDiff_const, fun _ _ => rfl⟩
  have hz : VelocityLaw α (fun _ => 0) (fun _ => 0) := by
    intro k
    simp [fourier]
  obtain ⟨y, hy, k, rfl⟩ := Quotient.exists_cell z
  rw [Synthesis.velocity_periodic]
  simpa only [sub_zero] using hb hf hzero (Synthesis.velocity_smooth hα hf).continuous
    continuous_const (Synthesis.velocity_periodic _ _) (fun _ _ => rfl)
    (Synthesis.velocity_law hα hf) hz M (fun x _ => by simpa using hm x) y hy

end Gsqg.Uniqueness

namespace Gsqg.StripSpace.Parameters

variable (b : Parameters)

/-- The first j strips correspond to `s = Finset.range j`. -/
def partialSum (s : Finset ℕ) (x : b.space) (z : Point) : ℝ :=
  ∑ j ∈ s, b.term x j z

theorem smooth_partialSum (s : Finset ℕ) (x : b.space) :
    SmoothPeriodic (b.partialSum s x) := by
  refine ⟨ContDiff.sum (f := b.term x) (s := s) (fun j _ => b.smooth_term x j), ?_⟩
  intro z k
  apply Finset.sum_congr rfl
  intro j _
  simp only [term, ((b.stripBounds x.property).regular j).2 z k]

theorem smooth_partialSum_comp (s : Finset ℕ) (x : b.space) (φ : Point → Point)
    (hs : ContDiff ℝ ∞ φ) (hp : ∀ z k, φ (z + lattice k) = φ z + lattice k) :
    SmoothPeriodic (b.partialSum s x ∘ φ) := by
  obtain ⟨hf, hper⟩ := b.smooth_partialSum s x
  exact ⟨hf.comp hs, fun z k => by simp only [Function.comp_apply, hp, hper (φ z) k]⟩

variable (hc : 0 < b.c) (hL : 1 < b.L 0) (hstep : ∀ n, b.L (n+1) = b.L n ^ (5/4 : ℝ))
include hc hL hstep

/-- The derivative of the initial partial sum is bounded for all points and
data. Converting to a nonnegative bound also handles an empty product class. -/
theorem partial_gradient :
    ∃ D : ℝ≥0, ∀ (s : Finset ℕ) (x : b.space) (z : Point),
      ‖fderiv ℝ (b.partialSum s x) z‖ ≤ D := by
  obtain ⟨D, hD⟩ := b.partial_sums hc hL hstep 1
  refine ⟨D.toNNReal, fun s x z => ?_⟩
  have h := hD s x z
  rw [norm_iteratedFDeriv_one] at h
  exact h.trans (Real.le_coe_toNNReal D)

/-- The mean value estimate is on the full lifted plane. -/
theorem partial_lipschitz :
    ∃ D : ℝ≥0, ∀ (s : Finset ℕ) (x : b.space), LipschitzWith D (b.partialSum s x) := by
  obtain ⟨D, hD⟩ := b.partial_gradient hc hL hstep
  exact ⟨D, fun s x => lipschitzWith_of_nnNorm_fderiv_le
    ((b.smooth_partialSum s x).1.differentiable (by simp)) (hD s x)⟩

/-- The spatial derivative of any smooth transport is controlled solely
by the common inverse Lipschitz constant and the initial bound. -/
theorem transported_gradient (K : ℝ≥0) :
    ∃ D : ℝ≥0, ∀ (s : Finset ℕ) (x : b.space) (φ : Point → Point),
      LipschitzWith K φ → ∀ z, ‖fderiv ℝ (b.partialSum s x ∘ φ) z‖ ≤ D := by
  obtain ⟨D, hD⟩ := b.partial_lipschitz hc hL hstep
  exact ⟨D * K, fun s x _ hφ _ => norm_fderiv_le_of_lipschitz ℝ ((hD s x).comp hφ)⟩

/-- Combining the previous estimate with the commuting multiplier avoids
differentiating the singular kernel. -/
theorem transported_velocity_global (hα : b.α ≤ 2)
    {C : ℝ} (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound b.α C) (K : ℝ≥0) :
    ∃ B : ℝ, ∀ (s : Finset ℕ) (x : b.space) (φ : Point → Point), LipschitzWith K φ →
      SmoothPeriodic (b.partialSum s x ∘ φ) → ∀ z,
        ‖fderiv ℝ (Synthesis.velocity b.α (b.partialSum s x ∘ φ)) z‖ ≤ B := by
  obtain ⟨D, hD⟩ := b.transported_gradient hc hL hstep K
  exact ⟨C * D, fun s x φ hφ hf => Shear.velocity_derivative_bound hf hα hC D.coe_nonneg
    (hb.synthesis hα) (hD s x φ hφ)⟩

/-- The origin estimate in the last paragraph of `ou:main`. -/
theorem transported_velocity_bound (hα : b.α ≤ 2)
    {C : ℝ} (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound b.α C) (K : ℝ≥0) :
    ∃ B : ℝ, ∀ (s : Finset ℕ) (x : b.space) (φ : Point → Point), LipschitzWith K φ →
      SmoothPeriodic (b.partialSum s x ∘ φ) →
        ‖fderiv ℝ (Synthesis.velocity b.α (b.partialSum s x ∘ φ)) 0‖ ≤ B := by
  obtain ⟨B, hB⟩ := b.transported_velocity_global hc hL hstep hα hC hb K
  exact ⟨B, fun s x φ hφ hf => hB s x φ hφ hf 0⟩

end Gsqg.StripSpace.Parameters
