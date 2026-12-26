module

public import Gsqg.Plane.Core.Launch
public import Gsqg.Plane.Core.Step

/-!
# From successive ordinary strips to the even core

The scale of the physical tail is fixed before the putative family
of smooth evolutions. All subsequent observations are made along
that same family. At the resulting single trial point, terminal
boundedness contradicts the lower bounds at every level.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core

open StripSpace (Parameters)

variable {p : Plan} {a : Parameters} {K η cA CA lo hi ε : ℝ}

/-- Ordinary steps are required only on closed sets with the current
amplitude already assigned. -/
def Later (p : Plan) (a : Parameters) (K : ℝ) : Prop :=
  ∀ d : Scene p a, d.K = K → d.JointM →
    ∀ n (B : Set a.enlarge.space), IsClosed B → B.Nonempty → ∀ s : d.Stage n B,
      s.Matched → Nonempty s.Output

theorem core_of_plan (hr : p.Ready a) (hK : 1 ≤ K)
    (r : PreparedSeed a.α K η p.τ p.γ cA CA lo hi p.b ε)
    (hη : η ∈ Ioc (0 : ℝ) 1) (he : 0 < ε)
    (hc : p.cA ≤ cA) (hC : CA ≤ p.CA) (hl : p.lo ≤ lo) (hh : hi ≤ p.hi)
    (h : Later p a K) : Nonempty (EvenCore a.α K) := by
  obtain ⟨σ,hσ,hu,hκ⟩ := exists_scale a.α he
  refine hr.box.evenCore r.seed hσ hu hr.time hη ?_
  rintro ⟨F⟩
  let d := r.scene (p := p) (a := a) hK hη hσ hu F
  have hf := r.firstData hK hη hσ hu F hr hκ hc hC hl hh
  have hj := d.joint hr.box
  exact Scene.contradiction hr hj hf (h d rfl hj)

end Gsqg.Plane.Core
