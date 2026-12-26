module

public import Gsqg.LateSelectorLimit
public import Gsqg.Plane.RealStrip.SelectionBasic

@[expose] public section

/-!
# Moving selectors on conjugate-paired sources

Positive modes use the original complex endpoint problem. The continuous
representatives agree under conjugation at the join as well as in the
interior, allowing transfer to the negative modes on one common set of
full mixed measure. The zero atom has its own constant output.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront Topology
namespace Gsqg.Plane.RealStrip.LateSelectorLimit

open Weighted (Front both)
open LateSelection (Source Problem)
open Correction (Regular)
open LateSpace (Params ae_neg)
open Mixed (mixed)
open GraphNegative (jet)
open Gsqg.LateSelectorLimit (active positive_limit negative_limit zero_limit)
export Gsqg.LateSelectorLimit (Moving move MapsLimit)

namespace Moving
export Gsqg.LateSelectorLimit.Moving (ofStrips)
end Moving

set_option maxHeartbeats 900000
set_option maxRecDepth 4200

variable {F : Front} {p : Params} {a : ℕ → p.I} {S : Problem F p}
    {Nn : ℕ → Source F} {N : Source F}

/-- Reality of continuous representatives reaches both endpoints. -/
theorem reflection (S : Problem F p) (h : Regular p N)
    (hc : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (N k) (Icc p.a 0)) :
    ∀ᵐ k ∂mixed, k ≠ 0 → ∀ r ∈ p.I,
      N (-k) (max p.a r) = jet (both F) 1 (N k (max p.a r)) := by
  filter_upwards [h.real,hc,ae_neg hc] with k he hp hm hk r hr
  have hd : Icc p.a 0 ⊆ closure (interior (Icc p.a 0)) := by
    rw [interior_Icc,closure_Ioo S.sl.start_neg.ne]
  exact Measure.eqOn_of_ae_eq (he hk) (hm (neg_ne_zero.mpr hk))
    ((jet (both F) 1).continuous.comp_continuousOn (hp hk)) hd (active p hr)

/-- The null set is fixed before taking subsequences. In particular,
the zero frequency and all signed lattice modes survive this step. -/
theorem transfer (W : Moving S a)
    (hn : ∀ n, Regular (move p (a n)) (Nn n)) (h : Regular p N)
    (hcn : ∀ n, ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (Nn n k) (Icc (a n).val 0))
    (hc : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (N k) (Icc p.a 0)) :
    ∀ᵐ k ∂mixed, ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      TendstoUniformlyOn (fun i r => Nn (σ i) k (max (a (σ i)).val r))
        (fun r => N k (max p.a r)) atTop p.I →
      Tendsto (fun i => (W.problem (σ i)).result (Nn (σ i)) k) atTop
        (𝓝 (S.result N k)) := by
  change ∀ᵐ k ∂mixed, MapsLimit W Nn N k
  have hsym : ∀ᵐ k ∂mixed, ∀ n, k ≠ 0 → ∀ r ∈ p.I,
      Nn n (-k) (max (a n).val r) = jet (both F) 1 (Nn n k (max (a n).val r)) :=
    by
      apply ae_all_iff.mpr
      intro n
      have he := reflection (F := F) (p := move p (a n)) (N := Nn n)
        (W.problem n) (hn n) (hcn n)
      exact he
  have hp := positive_limit W (Nn := Nn) (N := N) hcn hc
  filter_upwards [hp,ae_neg hp,hsym,reflection S h hc] with k hpos hneg hsn hs
  rcases lt_trichotomy 0 k with hk | rfl | hk
  · exact hpos hk
  · exact zero_limit W
  · exact negative_limit W (Nn := Nn) (N := N) (k := k) (hneg (neg_pos.mpr hk))
      (fun n => hsn n hk.ne) (hs hk.ne)

end Gsqg.Plane.RealStrip.LateSelectorLimit
