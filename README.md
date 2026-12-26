# Finite time singularities for the generalized surface quasi-geostrophic equations between Euler and SQG

**Jianuo Xu** · [Paper](paper/gsqg.pdf) · [LaTeX](paper/main.tex) · [Independent statements](Challenge.lean) · [Proofs](Solution.lean) · [Verification](VERIFICATION.md)

For $0<\alpha<1$, on the plane and the square torus of period $2\pi$, we consider

$$
\partial_t\theta+u\cdot\nabla\theta=0,\qquad
u=J\nabla(-\Delta)^{-1+\alpha/2}\theta,\qquad J(a,b)=(-b,a).
$$

For every $\tau>0$ and every real $s<1+\alpha$, smooth real data of positive
maximal smooth lifetime less than $\tau$ are dense in real $H^s$ on each
domain. This includes the centrally even spaces with symmetry preserved.
The equation has no forcing or dissipation.

## What can be prescribed

* The [first version](https://hexagonmath.org/2612.07945v1) gives smooth periodic data with zero mean, central symmetry and a unique strict maximum at the origin flat to every positive order. The same datum has a finite positive lifespan, uniqueness on every smooth interval and divergent time integral of the gradient supremum. Every prescribed positive lifespan is attained with these properties.
* On the plane the corresponding example can be nonnegative, nonzero and compactly supported, with any prescribed positive lifetime. Its support and size can be made arbitrarily small.
* Fix any real Schwartz background $f$, a point, a neighborhood of that point, $s<1+\alpha$, $0<\beta<\alpha$ and $\epsilon,\tau>0$. There is a nonzero real perturbation $b$ with $\|b\|_{H^s}+\|b\|_{C^\beta}<\epsilon$ and $0<T_*(f+b)<\min(\tau,T_*(f))$. All singular points can be confined to the neighborhood. If desired, central symmetry about the point is preserved.
* One may take $b$ compactly supported in any given disk about that point, with all polynomial moments through a prescribed total order zero. This option allows either finitely many further tests real analytic near the point or vanishing of the Fourier transform along finitely many full lines through zero. A separate Schwartz option preserves a closed frequency ball pointwise and gives vanishing of all moments. A nonzero compact perturbation cannot have the ball gap.
* In planar $H^s$, one can approximate by compact data. Alternatively a prescribed low-frequency part with a real Schwartz representative can be kept fixed. Agreement of the target is almost everywhere on the ball and that of each approximant is pointwise.
* For any finite planar lifespan the singular set of gradient accumulation points is nonempty and compact. At one point, for every neighborhood $U$ and every $q\ge\alpha$, the time integral of $\|\nabla\theta(t)\|_{L^\infty(U)}^q$ diverges. In the localized examples all singular points lie in a disk about the limiting position of a particle. Outside the prescribed neighborhood all spatial derivatives of the scalar and velocity have smooth limits with error $O(T_*-t)$ at each order.
* On the torus one can perturb a smooth real background locally, preserving the Fourier coefficients at every lattice point on finitely many lines through zero. This includes nonprimitive directions. For rough targets, finitely many coefficients can always be retained. For an infinite subset of those lines, rapid decay on the retained set is necessary and sufficient. The Lean equivalence takes the set closed under negation, which suffices by conjugate symmetry.
* At zero background the constrained examples can have a specified lifetime on either domain. The separate periodic covering example, with smallness for $s<\alpha$, has a grid of flat maxima and a spectral gap.

Each option uses a single witness for all its requirements. Only the insertion conclusions localize the failure. The construction leaves open whether the limiting particle itself is singular, whether there is a unique singular point and what its profile might be. It gives no open-set stability in a high regularity topology, no density theorem in the critical strong norm and no endpoint result at $\alpha=0,1$.

## From the paper to Lean

The [comparison configuration](comparator.json) selects 34 theorems. The [metadata](formalization.yaml) gives each exact file and name. Except for the explicitly qualified entries starting with `Gsqg.`, names in this table are relative to `Gsqg.Plane`.

| Paper | Declarations |
| --- | --- |
| Theorem 1.1 and scaling | [`Gsqg.main`, `Gsqg.prescribed`](Gsqg/Main.lean) |
| Section 8, velocity and local theory | [`law_iff_fourierLaw`](Gsqg/Plane/Multiplier.lean), [`regularity`](Gsqg/Plane/Strong.lean) |
| Theorems 8.1–8.3, A–C | [`theoremA`, `theoremB`, `theoremC`](Gsqg/Plane/Strong.lean) |
| Direct even specializations | [`compact_peak`, `moments`, `local_moments`, `frequency_gap`, `joint_gap`, `dense`](Gsqg/Plane/Main.lean) |
| Theorem 8.4, D | [`theoremD`, `unrestricted_moments`, `unrestricted_gap`](Gsqg/Plane/General.lean) |
| Localized forms, prescribed-neighborhood conclusion of Corollary 15.2 | [`placed_peak`, `placed_even`](Gsqg/Plane/Insertion/Options.lean), [`placed`](Gsqg/Plane/General.lean) |
| Compact support and the closed gap | [`Frequency.compact_gap_zero`](Gsqg/Plane/GapMoments.lean) |
| Corollary 8.5 | [`density_even`](Gsqg/Plane/Strong.lean), [`density_all`](Gsqg/Plane/General.lean) |
| Corollary 8.6 | [`Torus.even_placed`](Gsqg/Plane/Torus/Placement.lean), [`Torus.even_placed_density`](Gsqg/Plane/Torus/PlacedDensity.lean), [`Torus.placed`, `Torus.density_all`](Gsqg/Plane/General.lean) |
| Proposition 15.1 | [`singular_point`](Gsqg/Plane/General.lean) |
| Corollary 15.3 | [`prescribed_even`](Gsqg/Plane/Strong.lean), [`prescribed_all`, `prescribed_placed_even`, `prescribed_placed`, `Torus.prescribed_placed_even`, `Torus.prescribed_placed`](Gsqg/Plane/General.lean) |
| Proposition 15.4 | [`Gsqg.Replica.small`](Gsqg/Plane/PeriodicReplicaMain.lean) |

Periodic lifts use normalized Fourier coefficients and the zero mode of the velocity is zero. On the plane the velocity is an absolutely convergent convolution. Its angular symbol is $iJ\xi|\xi|^{\alpha-2}$. Lean evaluates the transform in cycles at $\xi/(2\pi)$, using the weight $(1+|2\pi\zeta|^2)^{s/2}$ in cycle coordinates. The real Sobolev space is the closure of the resulting weighted real-data spectra in complex $L^2$. Smooth planar solutions are continuous in Schwartz space. On both domains the lifespan is the supremum of closed smooth solution durations. A maximal solution agrees with every such solution on its interval.

In the contradiction argument a hypothetical common smooth interval for the whole admissible family yields a fixed point with incompatible bounds on transported partial sums. The failing datum need not be that fixed point. The moving construction uses the proved strip and core results `RealStrip.GeneralStrip.proposition` and `Core.General.statement`. In Corollary 15.2 the paper also gives estimates off every enlargement of the terminal disk of a specified radius. The localization targets assert convergence on a neighborhood of the complement of the chosen open set. The paper's final section records differences in intermediate estimates and the further analytic remarks outside the comparison targets.

## Reproduction

Use the pinned Lean release and manifest. With dependencies and Mathlib cache present the last two commands suffice for the proofs and applications.

```sh
lake exe cache get
lake build Gsqg Solution Challenge
lake env lean -j1 Validation.lean
```

The default `lake build` targets `Gsqg` and `Solution`. On Linux with Bubblewrap run `lake comparator --config comparator.json` from a clean checkout. Deliberate statement placeholders occur only in the independent Challenge, which imports Mathlib. The proof library, Solution and [applications](Validation.lean) do not import Challenge. Permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The [manual preflight](.github/workflows/preflight.yml) runs the full Palomar check for the selected public commit. It does not register a result.

To build the manuscript, run `pdflatex -no-shell-escape -halt-on-error main.tex` three times inside `paper/`.

## Sources and contributions

The first version is preserved at [53155244](https://github.com/x-jn/gsqg-blowup/tree/5315524442723829cee65b04dccfa85617ac1f0a). [Luis Silvestre's SQG paper](https://hexagonmath.org/2612.02082v1) and [Lean development](https://github.com/luissilvestre/sqg-lean/tree/755e0e178984c1e3c1dbb6cde032683c4e329c8e) inspired the strip strategy. [Ziming Wang](https://doi.org/10.5281/zenodo.25514305) and [Xinyao Xu](https://doi.org/10.5281/zenodo.25499189) treat the plane at the SQG endpoint. We adapt ideas of localization, projected selection and exterior correction and prove the strip inputs for the exponent used here. The proof uses [Tau Ceti's Schauder theorem](https://github.com/TauCetiProject/TauCeti/blob/1380b61ed80fa4ca39f2e3ba4bf679965b632b31/TauCeti/Analysis/Convex/SchauderFixedPoint.lean) as a pinned dependency.

Jianuo Xu directed the research and is the responsible maintainer. Claude Opus 5.6 produced the initial arguments and text. OpenAI Codex developed and revised the proofs and manuscript and implemented and checked the Lean formalization. The text is primarily AI-generated. At submission no part of the contribution has been checked and understood by a human.

The original paper and proofs are licensed under [CC BY 4.0](LICENSE). Dependencies retain their own licenses.
