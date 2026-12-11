# A strictly increasing counterexample to MathOverflow 515847

John C asked whether two conditions force a positive integer sequence to admit a
signed sum of absolute value at most one in every sufficiently long prefix. The
conditions are divergence of the sum of distances to every lattice
$\lambda\mathbb Z$, $\lambda>1$, and a limsup below one for the ratio of
each term to the sum of all earlier terms. [Original question](https://mathoverflow.net/questions/515847)

## Counterexample

Start with $2$. For $j=0,1,2,\ldots$, append the block
$(x_j,x_j+1,2x_j+1)$, where $x_0=3$ and $x_{j+1}=3x_j+4$. The sequence
starts $2,3,4,7,13,14,27,43,44,87,\ldots$ and is strictly increasing.
The minimum absolute signed sum is exactly $2$ at each prefix of length
$1+3j$.

Let $S_j$ denote the sum before block $j$. The recurrence
$S_{j+1}=S_j+4x_j+2$, with $S_0=2$, gives
$$
x_j=5\cdot3^j-2,\qquad S_j=10\cdot3^j-8-6j,\qquad 2x_j-S_j=4+6j.
$$
The possible signed contributions of a block are
$0,\pm2x_j,\pm2(x_j+1),\pm2(2x_j+1)$. If any complete block has a nonzero
contribution, take the last such block. Earlier terms have total magnitude at
most $S_j$, so the full absolute sum is at least $2x_j-S_j\ge4$. If all
blocks contribute zero, the result is $\pm2$. Choosing signs $+,+,-$ in
each block attains $2$ in absolute value.

Write $d_\lambda(t)=\min_{k\in\mathbb Z}|t-\lambda k|$. Taking nearest
lattice points for $x_j$ and $x_j+1$, then subtracting their locations,
gives
$$
d_\lambda(x_j)+d_\lambda(x_j+1)\ge d_\lambda(1)>0 .
$$
The same positive lower bound applies to each complete block, proving
divergence for every real $\lambda>1$.

For the growth condition, $3S_2=210\ge172=4x_2$. The recurrence gives
$3S_{j+1}-4x_{j+1}=3S_j-10$, so $3S_j\ge4x_j$ persists for $j\ge2$.
The three denominators in block $j$ are $S_j,S_j+x_j,S_j+2x_j+1$.
Together with $x_j\ge3$, the bound $3S_j\ge4x_j$ gives a ratio at most
$3/4$ at all three positions. In particular, the limsup is below one.

## Lean

[SignedSums.lean](SignedSums.lean) uses Mathlib. `MO515847.disproof` is the
negation of the conjecture. `MO515847.completed_prefix_minimum` proves exact
attainment of the minimum. The initial ratio in Lean is evaluated at the
zero-indexed first term and is irrelevant to the limsup. The
`MO515847.gridDist_isLeast` theorem verifies attainment over the entire
integer lattice.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.
From a Lake project using that Mathlib revision, run the following commands,
with `SIGNED_SUMS_LEAN` set to the absolute path of the source file.

```sh
lake env sh -eu -c '
  build_dir=$(mktemp -d)
  cp "$1" "$build_dir/SignedSums.lean"
  cd "$build_dir"
  export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"
  lean -DwarningAsError=true -o SignedSums.olean SignedSums.lean
  leanchecker --verbose SignedSums
' sh "$SIGNED_SUMS_LEAN"
```

The kernel replay checks the compiled module. The refutation uses only
`propext`, `Classical.choice`, and `Quot.sound`.

Research prepared for Ranbaixin with Codex (OpenAI GPT-6). The conjecture is
due to John C.
