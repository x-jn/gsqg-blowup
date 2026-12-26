module

public import Gsqg.Plane.Core.General.First
public import Gsqg.Plane.Core.General.Zoom
public import Gsqg.Plane.Seed.RelativeDefs

/-!
# Starting the induction from the physical seed

The first wave is tested in physical coordinates with the transported
tail as its perturbation. Its observation survives the change of scale,
and its plateau has radius γ/σ in the normalized variables.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core.General.PreparedSeed

open StripSpace (Parameters)

set_option maxHeartbeats 650000
set_option maxRecDepth 7000

variable {p : Plan} {a : Parameters} {K η cA CA lo hi ε σ : ℝ}
  (r : PreparedSeed a.α K η p.τ p.γ cA CA lo hi p.b ε)
  (hK : 1 ≤ K) (hη : η ∈ Ioc (0 : ℝ) 1)
  (hσ : 0 < σ) (hu : σ ≤ 1)
  (F : Family a.α K η p.T (trial r.q σ : Space p a → Field))

def scene : Scene p a :=
  ⟨K, r.R, σ, η, r.q, hK, r.seed, hσ, hu, hη, F.zoomTrial hσ hu⟩

theorem firstData (hr : p.Ready a) (he : σ * tailCost a.α ≤ ε)
    (hc : p.cA ≤ cA) (hC : CA ≤ p.CA) (hl : p.lo ≤ lo) (hh : hi ≤ p.hi) :
    (r.scene hK hη hσ hu F).FirstData r.A r.f := by
  have test (x : Space p a) :
      FirstStretch.Data cA CA r.f p.τ p.b r.A (observe a.α r.q (F.Ψ x) (F.V x) - r.A) ∧
      ∀ t ∈ p.I, ∀ z : Point, ‖z‖ ≤ 2*p.γ → r.q (F.Ψ x t z) = 1 := by
    obtain ⟨w,hw,heq⟩ := hr.perturbation r.seed hσ hu F x
    exact r.valid _ _ _ _ w (F.flow x) (F.background x)
      (fun t ht z => (hw t ht z).trans he) heq
  refine ⟨⟨hl.trans r.frequency.1,r.frequency.2.trans hh⟩,?_,?_⟩
  · intro x
    change FirstStretch.Data p.cA p.CA r.f p.τ p.b r.A
      (observe a.α (prefixField r.q σ x 0) ((F.zoomTrial hσ hu).Ψ x)
        ((F.zoomTrial hσ hu).V x) - r.A)
    rw [F.observe_zero hσ hu x]
    exact Matrix.first_weaken (test x).1 hc hC
  · exact fun x => F.first_plateau hσ hu x (test x).2

end Gsqg.Plane.Core.General.PreparedSeed
