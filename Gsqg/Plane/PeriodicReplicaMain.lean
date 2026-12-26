module

public import Gsqg.Main
public import Gsqg.Plane.PeriodicReplica

@[expose] public section

namespace Gsqg.Replica

/-- For each prescribed positive lifetime and each s < α, a real even
mean-zero torus datum can be arbitrarily small in H^s and L∞ and have
all modes in an arbitrarily large frequency ball identically zero. -/
theorem small : Statement := of_prescribed Gsqg.prescribed

end Gsqg.Replica
