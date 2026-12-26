module

public import Gsqg.Plane.Local.Theorem

/-!
# Planar local well-posedness

`Gsqg.Plane.Local.local_theory` proves the local theory lemma of Section 8
for all real Schwartz data and `0 < α < 1`. It includes the maximal path,
the precise set of regular times, continuous dependence of solutions,
velocities, both flows and passive scalars, and divergence of the gradient
integral at a finite maximal time.

`continue_pair` gives the underlying continuation criterion,
`gradient_lower_rate` gives a pointwise lower bound at every earlier time,
and `exists_through_of_rate` gives a lifespan bound using only the amplitude
and the initial gradient.
-/
