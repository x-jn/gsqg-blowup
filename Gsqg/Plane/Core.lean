module

public import Gsqg.Plane.Core.Ordinary
public import Gsqg.Plane.Seed
public import Gsqg.Plane.Recovery

/-! # The even core for the planar insertion theorem -/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Core

theorem even : EvenStatement := by
  intro α ha hu K hK
  exact core_of_strips ha hu hK (Plane.Seed.statement ha hu) (ordinary ha hu)
    (fun {_ _} hγ hγ' hK => Recovery.eventually_ready ha hu hγ hγ' hK)

end Gsqg.Plane.Core
