# A397501 research note

The odd-row conjecture of Felix Huber compares the number of partitions of the Pascal row's index set into power-of-two weight blocks with `2^m + 1 + A397551(2m+1)`. Here `A397551` counts repeated subset-sum values in the lower half of the row. The conjecture remains open in this work. [OEIS A397501](https://oeis.org/A397501/internal) · [Registered Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/11c0371472634b423843126e682338bed473c4bc/statements/oeis-a397501.lean)

## Folded witnesses

For a fixed odd row write `w_i = choose(2m+1,i)` for the lower half, and let `W` denote the linear weight function.

- Three distinct equal-weight subsets exist if and only if two distinct nonzero balanced ternary vectors are sign-compatible at every position. The differences from a common subset give the two vectors. Conversely, choose a common indicator equal to one wherever either vector is positive and subtract each vector separately.
- Two disjoint quarter subsets exist if and only if a balanced ternary vector `f` gives a folded half-weight union with capacities `1+f_i` admitting an exact bisection. If the two folded quarter counts are `a_i,b_i`, use `f_i=a_i+b_i−1`. Conversely, an allocation `0≤a_i≤1+f_i` of quarter weight leaves the allocation `b_i=1+f_i−a_i` with quarter weight.
- A quarter pair forces some nonzero ternary relation. When `f=0` in the previous construction, every position has exactly one copy in the union and `2a_i−1` is a full-support balanced ternary vector. This allows quarter-pair search to use a complete enumeration of the ternary relations whenever such an enumeration is available.

`proof/Folded.lean` verifies the three statements for arbitrary finitely many integer weights. `proof/Certificate.lean` connects a compatible pair or a disjoint quarter pair to the exact negation of the registered conjecture, conditional on supplying the witness. The counting step comes from the accepted row criterion. The folded signed formulation is related to Ionaşcu's binomial bisection method. [Row criterion](https://github.com/lefttosolve2/open-math-agents/pull/111060) · [Quarter-pair reduction](https://github.com/lefttosolve2/open-math-agents/pull/159238) · [Ternary-bisection paper](https://arxiv.org/abs/1712.01243)

## Fixed periods

Fix an integer period $q\ge1$ and a real ratio $p$ with $0<p<1$ and $p\ne1/2$. The odd rows in which a union of residue classes has weight $p$ times the row total lie in a finite set of size at most $(2^q-2)(q-1)$. The set of residue classes may vary from row to row. Lean verifies the bound for all such $p$, including $p=1/4$. The two constant masks never contribute.

Let $U$ shift a vector of cyclic masses forward by one class. Write $M=I+U$ and $T=(I+U)(I+U^{-1})=MM^*$. The cyclic mass vector of row $2m+1$, shifted by $-m$, is $T^m v$ with $v=M\delta_0$. This follows by expanding $U^{-m}(I+U)^{2m+1}$.

For a mask $b$, let $L_b$ have coefficient $1-p$ at selected classes and $-p$ elsewhere. Its observation is the selected mass minus $p$ times the total. The map $T$ is real symmetric and positive semidefinite. Its kernel is killed by $M^*$, so it is orthogonal to $v=M\delta_0$. The observation $L_b(T^m v)$ is therefore a linear combination of powers of at most $q$ distinct positive eigenvalues. At $m=0$ its value belongs to $\{-2p,1-2p,2-2p\}$, a set that excludes zero under the hypotheses.

`proof/ExpZeros.lean` proves that a finite exponential sum with $k$ distinct real exponents and nonzero value at zero has at most $k-1$ distinct real zeros. The proof removes a term by exponential scaling, applies Rolle's theorem, and counts interleaved zeros. `proof/Spectral.lean` applies this to the powers of the positive eigenvalues. `proof/Periodic.lean` takes the union over nonconstant masks. This uses the standard exponential Chebyshev argument. [Rolle argument for exponential sums](https://mathoverflow.net/questions/83999/zeros-of-exponential-function) · [Related symmetric Boolean function recurrences](https://arxiv.org/abs/1101.4682)

For rational $p$, [the cutoff proof](Threshold.md) uses the cyclotomic norm and the spectral gaps to give an explicit threshold of order $q^3\log q$ for fixed $p$. It also gives a sharper count using reflection symmetry and an exact census for quarter weights through period 16.

The remaining cases involve general lower-half subset-sum collisions and quarter subsets with unrestricted index patterns.

## Replay

Use the pinned Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its Mathlib cache at `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1. From this Open Math Agents checkout run the command below with that checkout's path.

```bash
bash research/oeis-a397501/replay.sh /path/to/formal-conjectures
```

The replay checks the two upstream Git blobs, compiles the five local Lean modules and replays them with `leanchecker`. The exact statements of the root interfaces retain the registered namespace.

Research prepared for Ranbaixin with Codex assistance. Sudharsan Rajendiran is credited in the upstream formal statement. This note records partial research.
