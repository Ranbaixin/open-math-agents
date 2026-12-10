# When do equal coordinates maximize a complete homogeneous polynomial?

[Lean classification](Classification.lean#L511) · [Sharp limit](Growth.lean#L196) · [Proof](proof.md) · [Exact computation](exact.py) · [Real-order extension](gamma.md)

For integers $n\ge 1$ and $m\ge 0$, let

$$
h_m(x)=\sum_{\substack{d\in\mathbb N^n\\ \sum_i d_i=m}}\prod_{i=1}^n x_i^{d_i},
\qquad x\in\mathbb R^n,\quad \sum_i x_i^2=1 .
$$

The exponents include zero. Every monomial occurs once. [MathOverflow 139299](https://mathoverflow.net/questions/139299/sum-of-product-maximum) asks for which pairs the maximum is attained at equal coordinates. Ties count.

**The first losing degree grows as $2.485267512660\ldots\sqrt n$.** More precisely, every degree works in dimension one. For every $n\ge2$ there is a positive integer $M_n$ such that equal coordinates maximize $h_m$ exactly when $m<M_n$. The limit is

$$
\lim_{n\to\infty}\frac{M_n}{\sqrt n}
=\frac{1}{\sqrt{r(1-r)}},\qquad
e^{2(r-1)}=r,\quad 0<r<\tfrac12 .
$$

The indicated root exists and is unique. The Lean proof starts from the sum over weak compositions and allows arbitrary real signs.

## Deciding a pair

For $k=n-1\ge1$ form the integer polynomial

$$
D(t)=\binom{k+m}{m}^{2}(1+kt^2)^m
 -(k+1)^m \left(\sum_{j=0}^{m}\binom{k+j-1}{j}t^j\right)^2 .
$$

Equal coordinates win precisely when $D$ is nonnegative at 0, at 1 and at each real root of $D'$ in $(0,1)$. If $D'$ vanishes identically, the endpoints suffice. [The exact program](exact.py) checks the equivalent sign condition by counting odd-multiplicity roots with integer arithmetic. Doubling and bisection give the first loss.

| Dimension $n$ | 2 | 3 | 4 | 5 | 10 | 20 | 36 | 64 | 100 |
|---|---|---|---|---|---|---|---|---|---|
| First loss $M_n$ | 5 | 5 | 6 | 7 | 9 | 12 | 16 | 21 | 26 |

Run these commands in this directory with Python 3.10 or later. They print `false`, `26`, and the full cross-check with a rational enclosure for the constant.

```sh
python3 -IB exact.py 2 5
python3 -IB exact.py 100
python3 -IB exact.py
```

## How the proof works

A quadratic majorant produces one competitor with the same first two moments that dominates every power sum simultaneously. Newton's identity transfers that comparison to $h_m$. An exact recurrence then shows that a strict loss persists at every higher degree. It also places every strict counterexample far enough from equal coordinates for a uniform exponential estimate. A single explicit competitor gives the matching bound.

| File | Selected declarations in `EqualMaximum` |
|---|---|
| [Classification.lean](Classification.lean) | `H`, `Equal`, `moment_bound`, `spike_test`, `degree_threshold`, `classification` |
| [Estimates.lean](Estimates.lean) | `slice_upper`, `slice_lower`, `loss_location`, `slack_tendsto` |
| [Bounds.lean](Bounds.lean) | `loss_bound` and `win_bound`, uniform estimates on opposite sides of the switch |
| [Growth.lean](Growth.lean) | `firstLoss_iff`, `sharp_threshold`, `sharp_constant` |

## Reproduction

Use Lean 4.33.1, Bash, Git, Python 3.10 or later and a built Lake project with [Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The script accepts a Mathlib checkout itself or a Lake project with that checkout in `.lake/packages/mathlib`. From the root of that project run

```sh
lake env bash /absolute/path/to/research/mo-139299/verify.sh
```

[The verifier](verify.sh) checks the versions, compiles all four modules in a temporary directory with warnings as errors, replays each with `leanchecker`, checks the main propositions and audits the transitive axioms of 58 public theorems. The allowed set is `propext`, `Classical.choice` and `Quot.sound`. It then runs the Python cross-check. The decimal enclosure and the Sturm program are separate computations. No Python result is assumed by the Lean proof.

## Prior work and scope

* [Brazitikos and Pandis, Theorem 4.5, Remark 4.7 and Proposition 4.10](https://arxiv.org/abs/2512.12254) give the one-exceptional-coordinate description and a stationary-point equation for integer orders.
* [Sharp moments of nonnegative gamma sums on the Euclidean sphere, §8, Theorem 3](https://github.com/ipitchford/gamma-sum-sharp-moments/blob/v0.1.0-candidate/gamma_moments.md) gives a real-order transition and bounds. This [unrefereed candidate, version 0.1.0](https://doi.org/10.5281/zenodo.23930102) lists the growth of the switch with dimension among its [open directions](https://evidencepress.org/releases/gamma-sum-sharp-moments/).
* The focus here is the sharp growth constant, an algebraic comparison and an independent Lean derivation. [The additional note](gamma.md) derives a real-order expansion through the constant term for fixed gamma shape. That extension is a paper proof and has not been formalized or peer reviewed.

Literature and repository search updated 2026-12-11. No priority claim is made. The [catalogued Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/4583d05efc1ab081f35c118929aec0fd8db01e9f/statements/mo-139299.lean) only concerns $n=m=2$ and has [earlier proof submissions](https://github.com/lefttosolve2/open-math-agents/pull/115962). This is a standalone research branch. No upstream review or acceptance is implied.

Prepared by Ranbaixin with Codex (GPT-6).
