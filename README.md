# Finite time singularities for the generalized surface quasi-geostrophic equations between Euler and SQG

**Jianuo Xu** · [Paper (PDF)](paper/gsqg.pdf) · [LaTeX source](paper/main.tex) · [Lean proofs](Gsqg/Main.lean)

The two Lean 4 statements concern the inviscid generalized surface
quasi-geostrophic equation on $\mathbb T^2=(\mathbb R/2\pi\mathbb Z)^2$.
There is no forcing or dissipation.

$$
\partial_t\theta + u\cdot\nabla\theta=0,\qquad
u=J\nabla(-\Delta)^{-1+\alpha/2}\theta,\qquad J(a,b)=(-b,a).
$$

## Statements

**`Gsqg.main`.** For every real $0<\alpha<1$ there is a smooth real
initial datum $f$ of mean zero for which the unique smooth solution has
maximal lifespan $0<T_*<\infty$ and

$$
\int_{[0,T_*)}\|\nabla\theta(t)\|_{L^\infty(\mathbb T^2)}\,dt=+\infty.
$$

This same $f$ satisfies $f(-x)=f(x)$. Its unique strict global maximum
is at the origin of the torus, and $D^n f(0)=0$ for every $n\geq 1$.

**`Gsqg.prescribed`.** For each such $\alpha$ and every prescribed
$T>0$ there is a datum with all these properties and $T_*=T$.
Indeed, multiplying both $\theta$ and $u$ by $a>0$ and evaluating
them at time $at$ divides the lifespan by $a$. The inverse scaling
preserves maximality, and positive multiplication preserves the
strict maximum and flatness.

The endpoints $\alpha=0,1$ are excluded. These existence statements
leave the choice of datum, the location of a singularity and its
profile unspecified.

## Reading the formalization

Start with [the statement module](Challenge.lean). The following
conventions explain how its definitions encode the problem.

- Fields are periodic lifts to $\mathbb R^2$. The strict inequality
  $f(x)<f(0)$ applies precisely off the lattice $(2\pi\mathbb Z)^2$.
- Fourier coefficients use the phase $e^{-ik\cdot x}$ and normalized
  area $(2\pi)^{-2}\,dx$ on $[-\pi,\pi]^2$. At nonzero integer
  frequencies the velocity multiplier is $iJk\,|k|^{-2+\alpha}$.
  Both components vanish at frequency zero.
- A solution on $[0,S]$ has jointly smooth scalar and velocity, with
  one-sided time derivatives at the endpoints. The lifespan is the
  supremum of all such positive $S$. The maximal solution solves the
  equation on every shorter closed interval. Every closed solution
  ends strictly before that supremum and agrees with the maximal
  solution on its interval.
- The gradient size uses the Euclidean norm. The time integral of
  its spatial supremum takes values in the extended nonnegative reals.

The proof uses a family of successively thinner strips. Under the
assumption that all admissible data remain smooth through a common
time, a fixed point yields incompatible bounds on the stretching.
The contradiction gives existence of a datum with finite lifespan.
It does not identify that datum with the fixed point.

## Checking a checkout

[Comparator configuration](comparator.json) selects both results
together. [Solution](Solution.lean) supplies the proofs. The allowed
axioms are `propext`, `Classical.choice` and `Quot.sound`.

The two placeholders in the independent Challenge specify the problems
for Comparator. The solution and proof library do not import Challenge
and contain no placeholders. The Challenge imports only Mathlib. The
proof uses [Tau Ceti’s Schauder fixed point theorem](https://github.com/TauCetiProject/TauCeti/blob/1380b61ed80fa4ca39f2e3ba4bf679965b632b31/TauCeti/Analysis/Convex/SchauderFixedPoint.lean)
as an ordinary pinned dependency on the solution side.

Use Elan with the pinned toolchain and manifest. Build all proof modules with

```sh
lake exe cache get
lake build Gsqg Solution
```

From a fresh checkout on Linux with Bubblewrap, run `lake comparator --config comparator.json` for the comparison. To build the paper, run `pdflatex -no-shell-escape main.tex` in `paper/` until references settle.

The [Palomar preflight](.github/workflows/preflight.yml) is a manual
workflow for the maintainer. It runs the pinned full mechanical check
at the selected commit. Inspect the report artifact for that commit.
A skipped job supplies no evidence of verification. Preflight itself
does not submit or register the result.

## Sources and authorship

The Lean statements correspond to Theorem 1.1 and its scaling corollary in the accompanying paper. The key constructions include the localization to the central period cell and the absolute convergence estimates for multilinear integrals.

Luis Silvestre's [work on SQG](https://hexagonmath.org/2612.02082v1)
provided the strip strategy at $\alpha=1$. His [Lean development](https://github.com/luissilvestre/sqg-lean/tree/755e0e178984c1e3c1dbb6cde032683c4e329c8e)
served as a reference. The generalized equation uses a different
Fourier multiplier and requires estimates for $0<\alpha<1$.

Jianuo Xu, the author and responsible maintainer, provided research
guidance and other contributions. OpenAI Codex (GPT-6)
led the Lean formalization. AI systems wrote the text. At submission, no human has
checked and understood any part of the proof. [Project metadata](formalization.yaml) records
the sources, automation and scope.

The paper and original Lean proofs are licensed under [Creative Commons Attribution
4.0 International](LICENSE) (CC BY 4.0).

External dependencies retain their own licenses and are fetched by Lake.
