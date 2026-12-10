# A377157 · How many permutations survive a relaxation of the greedy rule?

[Standalone Lean proof](Robust377157.lean) · [OEIS A377157](https://oeis.org/A377157)

**Every fixed multiplicative tolerance preserves the permutation property.** Even an arbitrarily small positive tolerance gives as many distinct permutations as there are infinite binary sequences.

Start with $a_1=1$, $a_2=2$, $a_3=3$. For $j\ge 4$ write $u=a_{j-1}$ and $v=a_{j-2}$. An unused positive integer $x$ is eligible under the following rules.

- If at least one of $u,v$ is prime, $x$ must be coprime to each prime among them. When exactly one is prime, the other imposes no condition.
- If both are composite, $\gcd(x,u)>1$ and $\gcd(x,v)>1$. The common factors may differ.

Let $m_j$ be the least eligible integer for the current prefix. Fix a real number $r$ once and for all. At step $j$ choose **any** eligible $a_j\le r m_j$. The choices may depend on the entire prefix.

Every infinite sequence satisfying this rule contains each positive integer exactly once. The number of such sequences is

| Multiplier | Number of sequences | Lean theorem |
| --- | ---: | --- |
| $r<1$ | $0$ | [`lower_bound`](Robust377157.lean#L866) |
| $r=1$ | $1$, the original greedy sequence | [`exact_unique`](Robust377157.lean#L842) |
| $r>1$ | $2^{\aleph_0}$ | [`cardinality`](Robust377157.lean#L859) |

For example, after the first 80 greedy terms, the least eligible integer is 114. With a 1% tolerance, 115 is eligible too, since $100\cdot115\le101\cdot114$ and both numbers satisfy the divisibility rule.

## Why every value appears

[`Robust377157.Binary.Valid`](Robust377157.lean#L548) uses $f(i)=a_{i+1}$ and compares the chosen term with every eligible alternative. [`all_permutations`](Robust377157.lean#L557) bounds $r$ by an integer $C$ and applies [`bounded_slack`](Robust377157.lean#L417). The latter allows an arbitrary finite initial segment of an infinite positive injective sequence, provided the rule holds from some point on.

1. **Prime terms force coverage.** An injective sequence eventually exceeds every fixed bound. If $m$ never appears, it is eligible just after any sufficiently late prime term. The next term would be at most $Cm$. So a missing value would force a tail with no primes.
2. **Record values give a linear bound on such a tail.** Consecutive late terms $v,u$ share a prime factor $p$. If $p$ has already occurred as a term, it lies in a fixed finite prefix. Otherwise $p$ itself is eligible. At a new record $w$ we then have $v,u<w\le Cp$. The cofactors $v/p$ and $u/p$ are both strictly between $1$ and $C$. Every multiple of their product is compatible with both terms. In either case a bounded step size yields an unused multiple among the first $j$ multiples at step $j$.
3. **Counting rules out the prime-free tail.** Choose $F=B!$ with $B$ bounding all prime terms. For each fixed $L>1$ coprime to $F$, a high power of $L$ is permanently missing. Otherwise a late occurrence would make an unused prime divisor of $L$ eligible, forcing a bounded next term. Thus every sufficiently late adjacent pair has a member coprime to $L$. Take $L$ divisible by $d_i=iF+1$ for $0\le i<h$, for instance $(F+1)\prod_{i<h}d_i$. Multiplying the selected members of disjoint pairs by $d_i$ gives disjoint families, since the gcd with $L$ recovers $d_i$. The linear bound would bound $\sum_{i<h}1/d_i$ uniformly in $h$, contradicting harmonic divergence. See [`avoid`](Robust377157.lean#L260) and [`packing`](Robust377157.lean#L368).

[`original`](Robust377157.lean#L518) returns to the one-based OEIS recursion. [`infinitely_many_primes`](Robust377157.lean#L513) proves the prime-occurrence step separately.

## Why there are continuum many choices

For $r>1$, read a bit whenever a second permitted choice exists. Use it to select either the least or the second least eligible integer. Otherwise choose the least and retain the bit.

Suppose the choices eventually stop branching. Take new primes $p<q\le rp$ larger than every term so far. Such pairs exist arbitrarily far out by divergence of the sum of reciprocals of the primes. A multiple of one of them must eventually occur by the permutation theorem. At the first such occurrence, swapping that prime factor for the other preserves both gcds with the preceding terms. The replacement is unused, distinct and within the allowed factor of the greedy choice. This contradicts the absence of a second choice.

Hence every bit is read, and the output determines the input. Conversely, the graph of a sequence can be encoded by a binary sequence. [`cardinality`](Robust377157.lean#L859) combines the two injections by the Schröder–Bernstein theorem.

## Reproduction

Use Lean 4.33.1 in a built Lake project with [Mathlib at 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Copy `Robust377157.lean` to the project root and run

```sh
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o Robust377157.olean Robust377157.lean
lake env sh -c 'LEAN_PATH="$PWD:$LEAN_PATH" leanchecker --verbose Robust377157'
```

The file imports only Mathlib. It passed strict compilation and independent kernel replay locally. The 20 audited declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Sources and scope

Scott R. Shannon posed the permutation conjecture in [OEIS A377157](https://oeis.org/A377157). The file retains Sudharsan Rajendiran's [formal definitions](https://github.com/lefttosolve2/open-math-agents/blob/0eed42d50503b4c793720426cb2fed0a1d8ae265/statements/oeis-a377157.lean). The prime-term reduction appears in [note 575814 by nijv](https://lefttosolve.com/api/desk/board?problem=oeis-a377157&since=0) and [PR #149547 by perturbedmuffin](https://github.com/lefttosolve2/open-math-agents/pull/149547).

[PR #198341 by bufoproover](https://github.com/lefttosolve2/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a377157.lean) already gives a proof for the exact greedy rule. We use its idea of considering powers of a modulus. The disjoint multiples argument draws on [i-qedaudit's reduction for A352968](https://github.com/lefttosolve2/open-math-agents/blob/0eed42d50503b4c793720426cb2fed0a1d8ae265/reductions/oeis-a352968.R2.lean).

This branch develops the cofactor bound at record steps, the permutation theorem with bounded multiplicative error and the exact count for every fixed real multiplier. The count for a varying sequence of tolerances tending to zero remains outside this result. As of 2026-12-11, this is a local formalization with no claim of priority or upstream acceptance.

Prepared by Ranbaixin with Codex.
