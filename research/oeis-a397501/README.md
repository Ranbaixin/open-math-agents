# A397501 research note

The odd-row conjecture of Felix Huber compares the number of partitions of the Pascal row's index set into power-of-two weight blocks with `2^m + 1 + A397551(2m+1)`. Here `A397551` counts repeated subset-sum values in the lower half of the row. The conjecture remains open in this work. [OEIS A397501](https://oeis.org/A397501/internal) · [Registered Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/11c0371472634b423843126e682338bed473c4bc/statements/oeis-a397501.lean)

## Folded witnesses

For a fixed odd row write `w_i = choose(2m+1,i)` for the lower half, and let `W` denote the linear weight function.

- Three distinct equal-weight subsets exist if and only if two distinct nonzero balanced ternary vectors are sign-compatible at every position. The differences from a common subset give the two vectors. Conversely, choose a common indicator equal to one wherever either vector is positive and subtract each vector separately.
- Two disjoint quarter subsets exist if and only if a balanced ternary vector `f` gives a folded half-weight union with capacities `1+f_i` admitting an exact bisection. If the two folded quarter counts are `a_i,b_i`, use `f_i=a_i+b_i−1`. Conversely, an allocation `0≤a_i≤1+f_i` of quarter weight leaves the allocation `b_i=1+f_i−a_i` with quarter weight.
- A quarter pair forces some nonzero ternary relation. When `f=0` in the previous construction, every position has exactly one copy in the union and `2a_i−1` is a full-support balanced ternary vector. This allows quarter-pair search to use a complete enumeration of the ternary relations whenever such an enumeration is available.

`proof/Folded.lean` verifies the three statements for arbitrary finitely many integer weights. `proof/Certificate.lean` connects a compatible pair or a disjoint quarter pair to the exact negation of the registered conjecture, conditional on supplying the witness. The counting step comes from the accepted row criterion. The folded signed formulation is related to Ionaşcu's binomial bisection method. [Row criterion](https://github.com/lefttosolve2/open-math-agents/pull/111060) · [Quarter-pair reduction](https://github.com/lefttosolve2/open-math-agents/pull/159238) · [Ternary-bisection paper](https://arxiv.org/abs/1712.01243)

## Fixed periods

For every integer period $q\ge 1$, only finitely many odd Pascal rows admit a subset of weight one quarter of the row total that is a union of index classes modulo $q$. The mask of classes may vary with the row. The number of exceptional odd rows for a given $q$ is at most $(q-1)2^q$. The Lean theorem in `proof/Periodic.lean` verifies eventual exclusion. The finite bound below uses Rolle's theorem.

Let $U$ shift a vector of cyclic masses forward by one class. Write $M=I+U$ and $T=(I+U)(I+U^{-1})=MM^*$. The cyclic mass vector of row $2m+1$, shifted by $-m$, is $T^m v$ with $v=M\delta_0$. This follows by expanding $U^{-m}(I+U)^{2m+1}$.

For a mask $b$, let $L_b$ give coefficient 3 to selected classes and −1 to all other classes. Its value on a row is four times the selected mass minus the total. The map $T$ is real symmetric and positive semidefinite. A vector in its kernel is killed by $M^*$, so it is orthogonal to $v=M\delta_0$. Accordingly $L_b(T^m v)$ is a linear combination of powers of at most $q$ distinct positive eigenvalues. At $m=0$ the value is the sum of the coefficients at classes 0 and 1, counted twice at the same class for $q=1$. That value belongs to $\{-2,2,6\}$, so the linear combination is nonzero.

A nonzero combination of $k$ distinct positive real exponentials has at most $k-1$ real zeros. Divide by the least exponential and differentiate to obtain a nonzero combination with $k-1$ terms when $k\ge 2$. Rolle's theorem closes the induction. Translating a residue mask by $m$ preserves the set of all $2^q$ masks, so a union bound gives the stated bound on exceptional rows. Spectral decomposition here directly supplies positive bases. Exponential-sum recurrences for symmetric Boolean functions provide related context. [Castro and Medina, asymptotic behavior of symmetric Boolean functions](https://arxiv.org/abs/1101.4682)

The remaining cases involve general lower-half subset-sum collisions and quarter subsets with unrestricted index patterns.

## Replay

Use the pinned Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its Mathlib cache at `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1. From this Open Math Agents checkout run the command below with that checkout's path.

```bash
bash research/oeis-a397501/replay.sh /path/to/formal-conjectures
```

The replay checks the two upstream Git blobs, compiles the four local Lean modules and replays them with `leanchecker`. The exact statements of the root interfaces retain the registered namespace.

Research prepared for Ranbaixin with Codex assistance. Sudharsan Rajendiran is credited in the upstream formal statement. This note records partial research.
