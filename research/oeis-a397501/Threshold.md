# An explicit cutoff for periodic blocks in odd Pascal rows

Let the target fraction be $a/d$ with integers $0<a<d$ and $2a\ne d$. Write the row index as $n=2m+1$ and let $q\ge1$ be the period. Define
$$
W=\max(a,d-a),\qquad C=4Wq,\qquad
L=\lceil\log_2 C\rceil,\qquad B(q,a,d)=q^2(q+1)L.
$$
If $m\ge B(q,a,d)$, no union of residue classes modulo $q$ has weight $(a/d)2^{2m+1}$. The selected classes may depend on the row. For quarters, use $a=1$, $d=4$ and $C=12q$. In particular, for a fixed such rational fraction, periods $q=o((n/\log n)^{1/3})$ are eventually excluded.

## Discrete Fourier expansion

Let $U$ shift mass forward by one on the cyclic group of order $q$. The centered residue masses are
$$
v_m=T^m(\delta_0+\delta_1),\qquad T=2I+U+U^{-1}.
$$
An index $k$ in the row contributes to the centered class $k-m$. Thus a mask of ordinary classes at row $2m+1$ corresponds by translation to a centered mask $b_j\in\{0,1\}$.

Set $h_j=db_j-a$ and $F_m=\sum_j h_jv_m(j)$. The desired equality is $F_m=0$. At $m=0$, the value of $F_m$ belongs to $\{-2a,d-2a,2d-2a\}$, so it is nonzero. For $q=1$ this conclusion holds at every row because only the empty and full masks exist. Assume $q\ge2$ below.

Use $\zeta=\exp(2\pi i/q)$ and the Fourier convention $\widehat v_k=\sum_j v(j)\zeta^{kj}$. Inversion gives
$$
qF_m=\sum_{k=0}^{q-1} C_k\lambda_k^m,\qquad
C_k=(1+\zeta^k)\sum_j h_j\zeta^{-kj},\qquad
\lambda_k=2+2\cos(2\pi k/q).
$$
When $q$ is even, the term $k=q/2$ has zero coefficient. Pairing $k$ with $q-k$ gives
$$
qF_m=\sum_{k=0}^{\lfloor(q-1)/2\rfloor} A_k\lambda_k^m
$$
where $A_0=C_0$ and $A_k=C_k+C_{q-k}$ for $k>0$. The retained bases are positive and distinct. At least one coefficient is nonzero since $F_0\ne0$.

## Coefficient size and separation

Each $A_k$ is an algebraic integer in $K=\mathbb Q(\zeta)$. Every embedding of $K$ into $\mathbb C$ takes $\zeta$ to a root of unity, so every conjugate of $A_k$ has absolute value at most $4Wq=C$. If $A_k\ne0$, its field norm is a nonzero integer. The field degree is at most $q$, giving
$$
|A_k|\ge C^{-(q-1)}.
$$
For consecutive retained indices the gap between bases is
$$
\lambda_k-\lambda_{k+1}
 =4\sin((2k+1)\pi/q)\sin(\pi/q)
 \ge4\sin^2(\pi/q)\ge16/q^2.
$$
The middle inequality holds because $(2k+1)\pi/q$ lies between $\pi/q$ and $\pi-\pi/q$. The last follows from concavity of sine on $[0,\pi/2]$.

Let $A_*$ be the coefficient of the largest base $\lambda_*$ among the nonzero terms. Every smaller base divided by $\lambda_*$ is at most $1-1/q^2$, since $\lambda_*\le4$. Bernoulli's inequality gives $(1-1/q^2)^{q^2}\le1/2$. Therefore, at $m\ge B(q,a,d)$,
$$
\sum_{k\ne *} |A_k| (\lambda_k/\lambda_*)^m
  \le qC\,2^{-(q+1)L}
  \le qC^{-q}
  < C^{-(q-1)}
  \le |A_*|,
$$
where the sum ranges over smaller nonzero terms. The leading term cannot cancel.

## Counting exceptions

The Lean result gives at most $(2^q-2)(q-1)$ exceptional rows for any real fraction strictly between zero and one other than one half. To apply the Fourier argument to a real fraction $p$, use $h_j=b_j-p$. The centered symmetry $v_m(j)=v_m(1-j)$ gives a sharper paper bound
$$
(\lceil q/2\rceil-1)\left(2^{q\bmod2}3^{\lfloor q/2\rfloor}-2\right).
$$
For a fixed mask, the number of positive distinct Fourier bases is at most $\lceil q/2\rceil$. The exponential zero-count argument bounds its number of exceptional rows by one less. Each reflected pair permits three selection counts. The fixed-class condition is $2j=1$ modulo $q$. It gives one fixed class with two choices for odd $q$ and no fixed class for even $q$. The two constant selection types have no exceptional row. Taking the union over the remaining selection types gives the bound.

The explicit cutoff also reduces the quarter-weight problem to a finite integer computation for each specified period. Run `python3 research/oeis-a397501/period_census.py 16` to reproduce the search for the first 16 periods. The census and the cutoff and reflection arguments in this note are separate from the Lean-checked cardinality theorem.


## Quarter-weight census through period 16

| Periods $q$ | Exceptional odd rows $n$ |
| --- | --- |
| 1–2 | none |
| 3–8 | 3 |
| 9–14 | 3, 9 |
| 15–16 | 3, 9, 15 |

In each exceptional row, all quarter-weight subsets contain both endpoints. An independent enumeration of interior sums gives zero representations at $2^{n-2}$ and at $2^{n-2}-1$ for $n=3,9,15$. A quarter pair therefore cannot include a block with period at most 16, even if the second block has an unrestricted pattern.

The Fourier expansion is the usual roots-of-unity filter for binomial sums. [Roots-of-unity filter](https://beyondstep.keithmcnulty.org/ch05/roots-filter.html)
