# A finite decision procedure and the sharp asymptotic

This note follows the four Lean modules in [the accompanying guide](README.md). It treats [MathOverflow 139299](https://mathoverflow.net/questions/139299/sum-of-product-maximum) over the real Euclidean unit sphere. The multi-indices are weak compositions. Write $E(n,m)$ for the assertion that some constant vector is a maximizer of $h_m$. We allow ties, negative input coordinates and degree zero.

## 1. One competitor for all degrees

Replacing every entry by its absolute value can only increase the sum. Homogeneity allows us to impose $\sum x_i^2=n$ instead of 1. In this normalization the positive diagonal has entries 1 and value $B_m=\binom{k+m}{m}$, where $k=n-1$. The absolute-value comparison also handles the possibility that a negative constant vector was a maximizer. Dimension one is immediate. Assume $k\ge1$ from now on.

Take $x_i\ge0$, write $s=\sum x_i$, and put

$$
d=\sqrt{(n^2-s^2)/k},\qquad a=(s-d)/n,\qquad b=a+d .
$$

Since $n\le s^2\le n^2$, we have $0\le d\le s$. The vector $(b,a,\ldots,a)$ has the same first two power sums as $x$. In particular

$$
b+ka=s,\qquad b^2+ka^2=n,\qquad \sum_i(x_i-a)^2=(b-a)^2 .
$$

Thus $0\le a\le b$ and each $x_i\le b$.

For every integer $j\ge0$ there are $v,w\ge0$ such that

$$
z^j\le a^j+v(z-a)+w(z-a)^2\qquad(0\le z\le b)
$$

with equality at both $a$ and $b$. Start with $v=w=0$ in degree zero. Multiply by $z$ and bound only $wz(z-a)^2$ by $wb(z-a)^2$. The new coefficients are $a^j+av$ and $v+bw$. This keeps both equalities and also works if $a=b$.

The sum of a quadratic over the entries depends only on the first two power sums and the dimension. Summing the bound gives $\sum_i x_i^j\le b^j+ka^j$ simultaneously for every $j$. The generating function and its formal derivative give

$$
\sum_{m\ge0}h_m(x)z^m=\prod_i(1-x_i z)^{-1},\qquad
(m+1)h_{m+1}(x)=\sum_{i+j=m} h_i(x)\sum_l x_l^{j+1}.
$$

All terms are nonnegative. Induction from $h_0=1$ gives $h_m(x)\le h_m(b,a,\ldots,a)$ for every $m$. Conversely every such vector satisfying the norm constraint is an admissible competitor. This proves the equivalence in [`spike_test`](Classification.lean). The known extremizer shape also appears in [Brazitikos and Pandis, Theorem 4.5](https://arxiv.org/abs/2512.12254).

## 2. Why a strict loss persists

Write $S_m=h_m(b,a,\ldots,a)$. Expanding at the exceptional coordinate gives

$$
S_m=\sum_{j=0}^m\binom{k+j-1}{j}a^j b^{m-j},\qquad
S_{m+1}=b S_m+\binom{k+m}{m+1}a^{m+1}.
$$

Define $e_m=S_m-B_m$ and $\Delta_m=m(b-1)-k(1-a^m)$. Keeping the last summand in the recurrence yields the exact identity

$$
(m+1)e_{m+1}=(m+1)b e_m+B_m\Delta_{m+1}.
$$

For $a\ge0$ one has $m(1-a)a^m\le1-a^m$. The increment of the difference between the right and left sides is $(m+1)(1-a)^2a^m$. Hence $\Delta_m>0$ forces $b-1>k(1-a)a^m$ and $\Delta_{m+1}>\Delta_m$.

We claim that $e_m>0$ implies $\Delta_m>0$. The base case is vacuous since $e_0=0$. At the next step, either the preceding $e$ was positive, in which case positivity of $\Delta$ propagates, or it was nonpositive, in which case the exact identity forces the new $\Delta$ to be positive. The identity now proves that $e_m>0$ implies $e_{m+1}>0$, with the same vector.

The axis choice $a=0$, $b=\sqrt n$ gives $S_m=b^m$, eventually larger than $B_m=\binom{k+m}{k}\le(k+m)^k$. Consequently there is a finite first loss $M_n$ and $E(n,m)$ holds exactly for $m<M_n$.

## 3. A finite test

We have $b>0$. Write $t=a/b\in[0,1]$. Conversely every such $t$ gives $b=\sqrt{(k+1)/(1+kt^2)}$ and $a=bt$. Set

$$
P_m(t)=\sum_{j=0}^m\binom{k+j-1}{j}t^j,\qquad
D(t)=B_m^2(1+kt^2)^m-(k+1)^m P_m(t)^2 .
$$

As $S_m=b^m P_m(t)\ge0$, squaring the comparison with $B_m$ and clearing the positive denominator gives $D(t)\ge0$. On the compact interval the minimum is attained at an endpoint or an interior stationary point. If $D'$ is identically zero, $D$ is constant. This proves [`classification`](Classification.lean#L511).

For example $D(1/2)=36(5/4)^5-32(63/32)^2<0$ for $n=2,m=5$. The unit vector $(2,1)/\sqrt5$ beats the diagonal.

**The computational implementation.** [`exact.py`](exact.py) handles the zero polynomial first. Removing factors of $t$ and $1-t$ preserves the sign in the open interval. The remaining polynomial is nonnegative throughout if and only if it starts positive and has no interior root of odd multiplicity. Continuity gives both endpoints.

A Sturm chain counts distinct interior roots. Its last nonzero polynomial is a scalar multiple of the gcd with the derivative. Replacing the polynomial by this gcd decreases every positive multiplicity by one. The alternating sum of the distinct-root counts therefore counts exactly the odd-multiplicity roots. All remainder rescalings preserve signs. The Python implementation is independent of the Lean finite test.

## 4. Uniform control near equal coordinates

A strict loss implies $\Delta_m>0$ and $0\le a\le1<b$. The elementary inequality of Section 2 says $(1+m(1-a))a^m\le1$. Combining it with $\Delta_m>0$ gives

$$
k(1-a)<(1+m(1-a))(b-1).
$$

Multiply by $1+a$, use $k(1-a^2)=b^2-1$, and cancel $b-1>0$. The result is $b-a<m(1-a^2)$. Since $b-1\le b-a$, we obtain

$$
\boxed{k<m(b+1).}
$$

This is [`loss_location`](Estimates.lean#L146). It controls every strict counterexample and rules out the near-diagonal regime in which a pointwise asymptotic could miss a competing vector.

## 5. Matching estimates

Put $E_m(y)=\sum_{j=0}^m y^j/j!$. For $0\le y\le mu$ and $u\ge0$,

$$
(1-u)e^y\le E_m(y)\le e^y.
$$

For the lower bound, each omitted term is at most $u$ times its predecessor. Summing bounds the tail by $ue^y$. At $y=m$, take the truncation at $2m$ and $u=1/2$. The largest term occurs at $m$, so $e^m\le(4m+2)m^m/m!$. For $m>0$ this gives

$$
(ke/m)^m\le(4m+2)B_m,\qquad B_m\le((k+m)e/m)^m,\qquad
E_m(kt)\le P_m(t)\le e^{(k+m)t}.
$$

Here the binomial bounds come from comparing each rising-factorial factor with its smallest and largest possible value. Write $s_m=(4m+2)^{1/m}\to1$.

Let $g(u)=e^{2(u-1)}-u^2$, and take a maximizer $r$ on $[0,1]$. We have $r<1$ since $g(0)>0=g(1)$. Put $\lambda=k/m^2$ and $V=k/(mb)$. The norm equation becomes

$$
(1+1/k)V^2=\lambda+(kt/m)^2.
$$

**Necessary condition for a loss.** Assume $2m\le k$. Multiply the localization bound by $t$ to obtain $kt\le m(1+t)$ since $a\le1$. Thus $u=(k-m)t/m\in[0,1]$ and $t\le2m/k$. From $B_m<b^mP_m(t)$ and the exponential bounds we get $V\le s_m e^{2t}e^{u-1}$. Since $u\le kt/m$ and $e^{2(u-1)}\le1$, it follows that

$$
\lambda\le g(r)+(s_m e^{4m/k})^2(1+1/k)-1.
$$

**Necessary condition for a win.** Test the specific vector with $t=mr/k$ normalized by the same formula for $b$. At a win the inequality holds for every nonnegative vector on the sphere. When $(1-r)(4m+2)\ge1$, the inequalities $(1-r)e^{mr}\le P_m(t)$ and $b^mP_m(t)\le B_m$ give

$$
\lambda\ge\left(\frac{e^{r-1}}{s_m(1+m/k)}\right)^2-r^2 .
$$

These are [`loss_bound`](Bounds.lean#L48) and [`win_bound`](Bounds.lean#L125). Fix $c>0$ and take $m=\lfloor c\sqrt k\rfloor$. The two right sides tend to $g(r)$ while $\lambda\to1/c^2$. Every $c<1/\sqrt{g(r)}$ eventually gives wins and every $c>1/\sqrt{g(r)}$ eventually gives losses. The first-loss property and $\sqrt{k/(k+1)}\to1$ now yield the limit in the original dimension.

Finally $g'(0)>0$, so $r$ is interior. Its equation is $e^{2(r-1)}=r$. The strictly convex function $e^{2(u-1)}-u$ is positive at 0, negative at $1/2$ and zero at 1. Hence there is exactly one smaller root, and $g(r)=r(1-r)$. [`sharp_constant`](Growth.lean#L196) proves the unique-root and limit statements together.

For the reported decimal interval the script bisects using rational bounds on $re^{2(1-r)}$. For $0\le x\le2$ the exponential tail after index 47 is at most the term of index 48 divided by $1-x/49$. Outward integer-square-root bounds then give $2.485267512660<C<2.485267512661$.
