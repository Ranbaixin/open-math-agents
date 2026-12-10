# A103990 and A103991 · The hypercube integrand at zero

[Read the standalone Lean proof](A103990.lean) · [OEIS A103990](https://oeis.org/A103990) · [OEIS A103991](https://oeis.org/A103991)

For every positive integer n, the scaled endpoint of Trott's reduced hypercube line-picking integrand is

$$
\lim_{x\to 0,\,x\ne 0}\sqrt{\pi}\,I_n(x)
=\frac{2(n^3-n^2+2n+1)}{3(2n+1)}.
$$

The denominator in lowest terms is $3(2n+1)$ when $3$ divides $n$, and $2n+1$ otherwise. The file also proves the reduced numerator in each residue class. The endpoint is taken **after** the finite pole reduction. Evaluating the integral over all distances lies outside this result.

## Guide to the proof

1. `OMA.solution` proves the rational identity. The boundary terms occupy two rows, and lowering adds at most one more. Only three terms of the binomial expansion survive.
2. `Trott.endpoint_eq` identifies the rational recurrence with the reduction of the original monomials. `Trott.initial_expression` and `Trott.one_step` verify the input and derivative rule from [Trott's notebook](https://mathworld.wolfram.com/notebooks/ComputationalGeometry/HypercubeLinePicking.nb).
3. `Trott.scaled_limit` proves the punctured real limit. Parity ensures that every terminal simple pole has a vanishing numerator.
4. `Trott.reduced_zero`, `Trott.reduced_one`, `Trott.reduced_two` and `Trott.denominator` give the reduced fractions using explicit Bézout identities.

## Reproduction

Use Lean 4.33.1 in a built Lake project with [Mathlib at 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Copy `A103990.lean` to the project root and run

```sh
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o A103990.olean A103990.lean
lake env sh -c 'LEAN_PATH="$PWD:$LEAN_PATH" leanchecker --verbose A103990'
```

The file imports only Mathlib. It was compiled and independently replayed locally. The audited results use only `propext`, `Classical.choice` and `Quot.sound`.

## Provenance and status

This research branch publishes a local formalization of Gerald McGarvey's conjecture as of 2026-12-10. The recurrence definitions are adapted from [statement PR #102323](https://github.com/lefttosolve2/open-math-agents/pull/102323/files). The standalone file states the proposition directly and includes its proof. [Earlier closed PR #102841](https://github.com/lefttosolve2/open-math-agents/pull/102841) also gives a three-row argument. Related notes 1053979 and 2008124 appear on the [problem page](https://lefttosolve.com/p/oeis-a103990).

This publication makes no priority claim. It has no upstream acceptance or merge attached to it.

Published by Ranbaixin with Codex (`gpt-6.2-astra`).
