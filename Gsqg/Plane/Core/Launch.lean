module

public import Gsqg.Plane.Core.Stage
public import Gsqg.Plane.Core.Trial
public import Gsqg.Plane.Core.Terminal.Observation

/-!
# Launching the normalized induction

Only the first wave is tested in the original variables. The single
physical tail estimate supplies its perturbation budget. Rescaling
preserves the observation and enlarges the radius of its plateau.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core

open StripSpace (Parameters)

set_option maxHeartbeats 650000
set_option maxRecDepth 7000

variable {p : Plan} {a : Parameters}

theorem Scene.joint (d : Scene p a) (h : Box a) : d.JointM :=
  fun n => h.observe_continuous d.seed d.scale d.family n

namespace PreparedSeed

variable {K η cA CA lo hi ε σ : ℝ}
  (r : PreparedSeed a.α K η p.τ p.γ cA CA lo hi p.b ε)
  (hK : 1 ≤ K) (hη : η ∈ Ioc (0 : ℝ) 1)
  (hσ : 0 < σ) (hu : σ ≤ 1)
  (F : Family a.α K η p.T (trial a r.q σ))

def scene : Scene p a :=
  ⟨K, r.R, σ, η, r.q, hK, r.seed, hσ, hu, hη, F.zoomTrial hσ hu⟩

theorem firstData (hr : p.Ready a) (he : σ * tailCost a.α ≤ ε)
    (hc : p.cA ≤ cA) (hC : CA ≤ p.CA) (hl : p.lo ≤ lo) (hh : hi ≤ p.hi) :
    (r.scene hK hη hσ hu F).FirstData r.A r.f := by
  have test (x : a.enlarge.space) :
      FirstStretch.Data cA CA r.f p.τ p.b r.A (observe a.α r.q (F.Ψ x) (F.V x) - r.A) ∧
      ∀ t ∈ p.I, ∀ z : Point, ‖z‖ ≤ 2*p.γ → r.q (F.Ψ x t z) = 1 := by
    obtain ⟨w,hw,heq⟩ := hr.box.perturbation r.seed hσ hu F x
    exact r.valid _ _ _ _ w (F.flow x) (F.background x)
      (fun t ht z => (hw t ht z).trans he) heq
  refine ⟨⟨hl.trans r.frequency.1,r.frequency.2.trans hh⟩,?_,?_⟩
  · intro x
    change FirstStretch.Data p.cA p.CA r.f p.τ p.b r.A
      (observe a.α (prefixField a r.q σ x 0) ((F.zoomTrial hσ hu).Ψ x)
        ((F.zoomTrial hσ hu).V x) - r.A)
    rw [F.observe_zero hσ hu x]
    exact Matrix.first_weaken (test x).1 hc hC
  · intro x t ht z hz
    change r.q (σ • zoom σ (F.Ψ x) t z) = 1
    rw [zoom, smul_inv_smul₀ hσ.ne']
    apply (test x).2 t ht
    rw [norm_smul_of_nonneg hσ.le,mul_comm]
    change Kernel.radius z ≤ 2 * (p.γ / σ) at hz
    rw [← mul_div_assoc] at hz
    exact (le_div_iff₀ hσ).mp ((Kernel.norm_le_radius z).trans hz)

end PreparedSeed

end Gsqg.Plane.Core
