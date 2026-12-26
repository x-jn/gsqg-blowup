module

public import Gsqg.EarlyTrace
public import Gsqg.Plane.RealStrip.Graph

@[expose] public section

noncomputable section
namespace Gsqg.Plane.RealStrip.EarlyTrace

open Set Filter Topology MeasureTheory
open EarlyKernel EarlyTensor EarlySuffix Partials
open LevelComparison (domain rescale)
open LevelVelocity (slice)
open LevelGraph (W)
open Gsqg.EarlyTrace (from_error)
open Real StripTimes

variable {B : Weighted.Front} {lam : ℝ → ℝ} {Z : LevelGraph.Point → ℝ}
  {I : Set ℝ} {T : ℝ}

/-- Bounds at the physical join require only admissibility and positive-band mass. -/
theorem end_profile (ha : LevelGraph.Admissible B.ε I (Weighted.p B) Z)
    (hi : UniqueDiffOn ℝ I) (ht : T ∈ I) :
    EndProfile (slice (W (Weighted.p B) lam Z) T) :=
  fun x => front_bounds ha hi ht x.1 x.2

/-- At the actual strip scales the comparison error fits the terminal
budget with an exponent independent of the joining time and the data. -/
theorem eventual_terminal (B : Weighted.Front) (he : B.ε ≤ 1/10) (n : ℕ)
    (A D H C₆ c : ℝ) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ J : ℝ, ∀ᶠ l : ℝ in atTop, ∀ T : ℝ,
      ∀ (Z F : LevelGraph.Point → ℝ) (lam : ℝ → ℝ), lam T = q l ^ A →
      let S := rescale F T (lam T)
      let P := rescale Z T 1 - rescale F T 1
      ContDiffOn ℝ (n+2:ℕ) S (domain B.ε) →
      ContDiffOn ℝ (n+1:ℕ) P (domain B.ε) →
      (∀ i j : ℕ, i+j ≤ n+2 → ∀ z ∈ interior (domain B.ε),
        |mixed i j S z| ≤ H * epsilon l ^ 3) →
      (∀ i j : ℕ, i+j ≤ n+1 → ∀ z ∈ interior (domain B.ε),
        |mixed i j P z| ≤ q l ^ D * LevelComparison.errorWeight c C₆ l) →
      ∀ I : Set ℝ, LevelGraph.Admissible B.ε I (Weighted.p B) Z →
      UniqueDiffOn ℝ I → T ∈ I →
      let W₀ := slice (W (Weighted.p B) lam Z) T
      let Wb := slice (W (Weighted.p B) lam F) T
      ∀ (b : Domain T → ℝ) (K : ℝ) (hT : 0 ≤ T), BddJet (n+2) K b →
      (∀ x, b (⟨T,right_mem_Icc.mpr hT⟩,x) = Wb x) →
      EndProfile W₀ ∧ EndError (n+1) (q l ^ J * exp (-(c*nextScale l))) W₀ b ∧
        ∃ L, BddJet (n+1) L (fun p : Domain T => W₀ p.2) := by
  obtain ⟨D',h⟩ := LevelComparison.st_ut0_large B he n A D H C₆ c hA hc
  have hl : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  refine ⟨D'+C₆,?_⟩
  filter_upwards [h,hl.eventually_ge_atTop 1] with l h hL
  intro T Z F lam hlam S P hS hP hbg hE I ha hi ht W₀ Wb b K hT hb heq
  obtain ⟨hW,hB,hh⟩ := h T Z F lam hlam hS hP hbg hE
  have hJ := LevelComparison.errorWeight_budget hL c C₆ D'
  have hp := q_pos l
  obtain ⟨h₁,h₂⟩ := from_error hT (J := q l ^ (D'+C₆) * exp (-(c*nextScale l)))
    (by positivity) (EarlySmooth.restrict_order (Nat.le_succ _) hb) heq (hW.sub hB)
    (fun i j hij x => (hh i j hij x).1.trans hJ)
  exact ⟨end_profile ha hi ht,h₁,_,h₂⟩

end Gsqg.Plane.RealStrip.EarlyTrace
