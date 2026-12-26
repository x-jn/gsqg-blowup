module

public import Gsqg.Plane.RealStrip.Selection

@[expose] public section

/-! # Restriction to the original symmetric correction space -/

noncomputable section
open Filter Set MeasureTheory
open scoped Gsqg.GraphFront ENNReal Topology

namespace Gsqg.Plane.RealStrip.Correction

open Weighted (Front both)
open Mixed (mixed)
open LateSpace (Params J ae_neg)
open GraphNegative (jet)
open LateSelection (Problem Scale Source slices)
open LateSelection.Scale (powerCost)
open LateContraction (Small ae_shift)
open LateContraction (readPath Resolves ball Base Difference energy)

set_option maxHeartbeats 850000
set_option maxRecDepth 9000

variable {F : Front} {p : Params} {B : ℝ} {f : Space F p → Source F}

theorem energy_embed (u : LateSpace.Space F p) :
    energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw (embed u)) =ᵐ[mixed]
      energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (LateSpace.raw u) := by
  filter_upwards [rep_embed u] with k hk
  have he : raw (embed u) k = LateSpace.raw u k := by
    funext t
    rw [raw,LateSpace.raw,hk]
  simp only [energy,he]

/-- Integer shifts preserve the Lebesgue part and permute all atoms.
Both shifted energies in the first interaction therefore agree almost
everywhere on the symmetric subspace. -/
theorem Estimates.restrict {lam : ℝ → ℝ} (e : Estimates p lam B f) :
    LateSourceAggregate.Estimates p lam B (fun u => f (embed u)) := by
  constructor
  · simpa only [map_zero] using e.zero
  intro u v hu hv
  obtain ⟨N,z,w,w₀,w₁,a,hs,hd⟩ := e.sub (embed u) (embed v) hu hv
  rw [← map_sub,embed.norm_map] at hd
  obtain ⟨g,hg,hg'⟩ := hd.pair
  refine ⟨N,z,w,w₀,w₁,a,hs,⟨⟨g,hg,?_⟩,hd.jets,hd.early⟩⟩
  let e₁ := energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw (embed (u-v)))
  let e₂ := energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (LateSpace.raw (u-v))
  have shift (j : ℤ) : ∀ᵐ k ∂mixed, e₁ (k-j) = e₂ (k-j) :=
    ae_shift (P := fun k => e₁ k = e₂ k) j (energy_embed _)
  filter_upwards [hg',shift 1,shift (-1)] with k hk hm hp
  simp only [Int.cast_one,Int.cast_neg,sub_neg_eq_add] at hm hp
  change 0 ≤ g k ∧ w k ≤ B*(e₂ (k-1)+e₂ (k+1))+g k
  rw [← hm,← hp]
  exact hk

variable {S : Problem F p} {Z C A b c₀ : ℝ}

theorem range_of_fixed (d : Scale S Z C A b c₀)
    (e : Estimates p S.lam B f) (hB : 0 ≤ B)
    (h : ∀ u, ‖u‖ ≤ ball p.Q → Input p (f u))
    (small : Small p.L p.Q B (Scale.cost S A C Z b) (powerCost S))
    (he : ∀ u : LateSpace.Space F p, ‖u‖ ≤ ball p.Q →
      ∀ᵐ k ∂mixed, 0 < k → ∀ᵐ t ∂volume.restrict (Icc p.a 0),
        WaveSymmetry.sigma F 1 (jet (both F) 1 (f (embed u) k t)) = -f (embed u) k t)
    {z : Space F p} (hz : ‖z‖ ≤ ball p.Q ∧ rep z =ᵐ[mixed] S.result (f z)) :
    ∃ y : LateSpace.Space F p, embed y = z := by
  have hin : ∀ u : LateSpace.Space F p, ‖u‖ ≤ ball p.Q →
      LateSelection.Input p (f (embed u)) :=
    fun u hu => ⟨(h (embed u) hu).joint,(h (embed u) hu).real,he u hu⟩
  obtain ⟨y,hy,_⟩ := d.fixed e.restrict hB hin small
  refine ⟨y,(fixed d e hB h small).unique ?_ hz⟩
  exact ⟨hy.1,(rep_embed y).trans hy.2⟩

end Gsqg.Plane.RealStrip.Correction
