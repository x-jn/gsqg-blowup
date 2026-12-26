module

public import Gsqg.Plane.Tests.Package
public import Gsqg.Plane.Tests.Moments
public import Gsqg.Plane.Tests.Quantitative

/-!
# Compact exterior compensation for a finite analytic prescription

The list can be empty and can contain local linear dependencies.
The same real continuous linear operator acts on the whole trial family
at each fixed positive scale. It preserves central symmetry and applies
without any parity restriction.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace Gsqg.Plane.Tests

variable {ι : Type} [Fintype ι] {R ε B : ℝ}

/-- Both the C¹ norm and the H² norm of the correcting piece can
be made arbitrarily small. -/
theorem trials_small (φ : ι → E → ℝ) (hφ : ∀ i, AnalyticAt ℝ (φ i) 0)
    (hR : 0 < R) (hε : 0 < ε) (hB : 0 < B) :
    ∃ S : ℝ, 0 < S ∧ ∃ Z : Set Data, IsCompact Z ∧ (∀ e ∈ Z, Small 2 ε e) ∧
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ A : Data →L[ℝ] Data, ∀ u : Data,
      (∀ x : E, 10 * R < ‖x‖ → u x = 0) →
      Small 2 B u →
      (∀ i : ℕ, i ≤ 1 → SchwartzMap.seminorm ℝ 0 i u < B) →
      A u - u ∈ Z ∧ (Central u → Central (A u)) ∧
      (Compact (A u) ∧ Scaled φ δ (A u) ∧ tsupport (A u : E → ℝ) ⊆ Metric.ball 0 S) ∧
      Small 2 (B+ε) (A u) ∧
      (∀ z : E, ‖z‖ ≤ 5*R → A u z = u z) ∧
      ∀ i : ℕ, i ≤ 1 → ∀ z : E,
        ‖iteratedFDeriv ℝ i ((A u - u : Data) : E → ℝ) z‖ ≤ ε := by
  obtain ⟨Q,_,hQ⟩ := exists_columns φ hφ
  exact Q.package hQ hR hε hB

/-- Compactness in the full Schwartz topology for the exterior corrections. -/
theorem trials_compact (φ : ι → E → ℝ) (hφ : ∀ i, AnalyticAt ℝ (φ i) 0)
    (hR : 0 < R) (hε : 0 < ε) (hB : 0 < B) :
    ∃ S C : ℝ, 0 < S ∧ 0 < C ∧ ∃ Z : Set Data, IsCompact Z ∧
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ A : Data →L[ℝ] Data, ∀ u : Data,
      (∀ x : E, 10 * R < ‖x‖ → u x = 0) →
      Small 2 B u →
      (∀ i : ℕ, i ≤ 1 → SchwartzMap.seminorm ℝ 0 i u < B) →
      A u - u ∈ Z ∧ (Central u → Central (A u)) ∧
      (Compact (A u) ∧ Scaled φ δ (A u) ∧ tsupport (A u : E → ℝ) ⊆ Metric.ball 0 S) ∧
      Small 2 C (A u) ∧
      (∀ z : E, ‖z‖ ≤ 5*R → A u z = u z) ∧
      ∀ i : ℕ, i ≤ 1 → ∀ z : E,
        ‖iteratedFDeriv ℝ i ((A u - u : Data) : E → ℝ) z‖ ≤ ε := by
  obtain ⟨S,hS,Z,hZ,_,ha⟩ := trials_small φ hφ hR hε hB
  exact ⟨S,B+ε,hS,add_pos hB hε,Z,hZ,ha⟩

/-- Uniform Schwartz bounds independent of the concentration length. -/
theorem trials_bounded (φ : ι → E → ℝ) (hφ : ∀ i, AnalyticAt ℝ (φ i) 0)
    (hR : 0 < R) (hε : 0 < ε) (hB : 0 < B) :
    ∃ S C : ℝ, 0 < S ∧ 0 < C ∧ ∃ Z : Set Data, Bornology.IsVonNBounded ℝ Z ∧
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ A : Data →L[ℝ] Data, ∀ u : Data,
      (∀ x : E, 10 * R < ‖x‖ → u x = 0) →
      Small 2 B u →
      (∀ i : ℕ, i ≤ 1 → SchwartzMap.seminorm ℝ 0 i u < B) →
      A u - u ∈ Z ∧ (Central u → Central (A u)) ∧
      (Compact (A u) ∧ Scaled φ δ (A u) ∧ tsupport (A u : E → ℝ) ⊆ Metric.ball 0 S) ∧
      Small 2 C (A u) ∧
      (∀ z : E, ‖z‖ ≤ 5*R → A u z = u z) ∧
      ∀ i : ℕ, i ≤ 1 → ∀ z : E,
        ‖iteratedFDeriv ℝ i ((A u - u : Data) : E → ℝ) z‖ ≤ ε := by
  obtain ⟨S,C,hS,hC,Z,hZ,ha⟩ := trials_compact φ hφ hR hε hB
  exact ⟨S,C,hS,hC,Z,hZ.isVonNBounded ℝ,ha⟩

/-- The operator bounds needed for insertion into an arbitrary background. -/
theorem trials (φ : ι → E → ℝ) (hφ : ∀ i, AnalyticAt ℝ (φ i) 0)
    (hR : 0 < R) (hε : 0 < ε) (hB : 0 < B) :
    ∃ S C : ℝ, 0 < S ∧ 0 < C ∧
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ A : Data →L[ℝ] Data, ∀ u : Data,
      (∀ x : E, 10 * R < ‖x‖ → u x = 0) →
      Small 2 B u →
      (∀ i : ℕ, i ≤ 1 → SchwartzMap.seminorm ℝ 0 i u < B) →
      (Central u → Central (A u)) ∧
      (Compact (A u) ∧ Scaled φ δ (A u) ∧ tsupport (A u : E → ℝ) ⊆ Metric.ball 0 S) ∧
      Small 2 C (A u) ∧
      (∀ z : E, ‖z‖ ≤ 5*R → A u z = u z) ∧
      ∀ i : ℕ, i ≤ 1 → ∀ z : E,
        ‖iteratedFDeriv ℝ i ((A u - u : Data) : E → ℝ) z‖ ≤ ε := by
  obtain ⟨S,C,hS,hC,_,_,ha⟩ := trials_compact φ hφ hR hε hB
  refine ⟨S,C,hS,hC,?_⟩
  filter_upwards [ha] with δ hδ
  obtain ⟨A,hA⟩ := hδ
  exact ⟨A,fun u hs hu hj => (hA u hs hu hj).2⟩

end Gsqg.Plane.Tests
