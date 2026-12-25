module

public import Gsqg.ComparisonSpectral
public import Gsqg.SlowStep

@[expose] public section

/-!
# A single local threshold for the slow part in §5.11

Combine selection and continuous dependence before choosing either the
common time interval or the compact domain of the outer iteration.
-/

noncomputable section
namespace Gsqg.ComparisonSpectralLimit
open Filter Set

variable {α C CV Cw lo hi : ℝ}

theorem local_bounds (P : Weighted.Front) (he : P.ε ≤ 1/10) (m : ℕ)
    (hα : 0 < α) (h₁ : α < 1) (hC : 1 ≤ C) (hV : 1 ≤ CV) (hw : 2 ≤ Cw)
    (hlo : 0 < lo) (hlh : lo ≤ hi) :
    ∀ᶠ l : ℝ in atTop, ComparisonSlow.Local P m α C CV Cw lo hi l ∧
      ComparisonSpectral.Local P m α C CV Cw lo hi l := by
  filter_upwards [ComparisonSlow.local_bounds P he m hα h₁ hC hV hw hlo hlh,
    SlowStep.st_slow_limit P he (m+2) (by omega) hα h₁
      (show 1 ≤ Cw+6 by linarith) hC hV hlo hlh] with l hs ht
  refine ⟨hs,?_⟩
  intro X _ _ f hf T P₀ c τ R K A F b V hR hA hV' hb hd Y p u hw'
  subst R
  exact ht f hf T P₀ c τ A F b V hA hV' hb hd p
    (fun x => (hw' x).fixed) (fun x => (hw' x).ratio)
    (fun x => (hw' x).scale) u (fun x => (hw' x).result.solution)

end Gsqg.ComparisonSpectralLimit
