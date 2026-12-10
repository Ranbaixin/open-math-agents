# The real-order switch for fixed gamma shape

**Scope.** This is a paper proof. It has not been formalized or peer reviewed. The [Lean theorem](Growth.lean#L196) proves the leading constant for the original integer-order problem at shape one. Here we derive a logarithmic correction and a constant term for each fixed shape and for real orders.

The question is motivated by [open direction 4 in the Evidence Press release](https://evidencepress.org/releases/gamma-sum-sharp-moments/) accompanying [Theorem 3 of the candidate paper](https://github.com/ipitchford/gamma-sum-sharp-moments/blob/v0.1.0-candidate/gamma_moments.md). We prove the transition properties needed here directly. We do not give an interval algorithm for every fixed-dimensional real switch.

## Statement

Let $X_1,\ldots,X_n$ be independent with common density $x^{\alpha-1}e^{-x}/\Gamma(\alpha)$ on $x>0$, where $\alpha>0$ is fixed. For $n\ge2$ let $q_*(n,\alpha)$ be the largest real order $q>0$ for which the equal vector maximizes $\mathbb E(\sum_i x_iX_i)^q$ among nonnegative real unit vectors.

Let $r$ be the unique root of $e^{2(r-1)}=r$ in $(0,1/2)$. Put

$$
C=\frac1{\sqrt{r(1-r)}},\qquad k=n-1,\qquad M=C\alpha\sqrt{k},
$$

$$
B_\alpha=\frac{\sqrt{2\pi}}{\Gamma(\alpha)}(1-r)^{\alpha-1}
          \exp\!\left(\frac{\alpha C^2}{2}(r^2-1)\right).
$$

Then as $n\to\infty$,

$$
\boxed{\displaystyle q_*(n,\alpha)
=M-\frac{(\alpha-\tfrac12)\log M+\log B_\alpha}{1-r}+o(1).}
$$

The logarithmic term vanishes at shape $1/2$. At shape one, the first losing integer in the polynomial problem is $\lfloor q_*(n,1)\rfloor+1$. An additive $o(1)$ can still matter when rounding. The [finite test](proof.md) decides individual integer pairs.

## 1. A common comparison vector

Rescale to $\sum_i y_i^2=n$. Write $T=\sum_i X_i$, $U_i=X_i/T$ and $Z_y=\sum_i y_iU_i$. The substitution $X_i=T U_i$ has Jacobian $T^{n-1}$ in the sum and the first $n-1$ proportions. The joint density factors into a gamma density of shape $n\alpha$ and a simplex density proportional to $\prod_i U_i^{\alpha-1}$. Hence $T$ and $U$ are independent. The quantity to compare with the diagonal is

$$
F_q(y)=\mathbb E Z_y^q,\qquad F_q(\mathbf1)=1.
$$

For nonconstant $y$, Cauchy–Schwarz gives $F_1(y)<1$. Since $F_q(y)^{1/q}$ is nondecreasing in $q>0$, a strict loss persists at every higher order. The axis has positive probability of $Z_y$ exceeding some number greater than 1, so the diagonal eventually loses. For fixed $y$, continuity in $q$ follows by bounded convergence. Intersecting the closed winning sets gives an interval containing its upper endpoint.

Write $(s)_j=s(s+1)\cdots(s+j-1)$ with $(s)_0=1$. Independence and the gamma moments give, for each integer $m\ge0$,

$$
 F_m(y)=\frac{m!}{(n\alpha)_m}[z^m]\prod_i(1-y_i z)^{-\alpha}.
$$

At fixed first and second power sums, [Section 1 of the integer proof](proof.md) constructs $(b,a,\ldots,a)$ with $0\le a\le b$ increasing every positive power sum weakly. The formal logarithm of the product is $\alpha\sum_{j\ge1}(\sum_i y_i^j)z^j/j$. Exponentiation preserves the coefficient inequalities because these coefficients are nonnegative. Consequently $F_m(y)\le F_m(b,a,\ldots,a)$ for all integers $m$. Crucially the same competitor works for adjacent integers. No such pointwise comparison is assumed at nonintegral orders.

Below $m=M+O(\log M)$, uniformly for each fixed bound on the implicit multiplier. All constants may depend on $\alpha$.

## 2. Uniform exclusion near the diagonal

Set $d=b-a$. We have $b^2+ka^2=n$, $a\le1$, and the comparison variable is $Z=a+dU_1$. There is a sufficiently small fixed $\delta>0$ such that $0<d\le\delta\sqrt n$ implies $F_m<1$ throughout the window for large $n$.

Indeed $n(1-a^2)=2ad+d^2$ implies $a\ge1/2$ for small $\delta$. Also

$$
\frac{1-a}{d}=\frac{b+a}{n(1+a)}\le\frac{\sqrt n+1}{n}\le\frac12
$$

for large $n$. The first two terms of the expansion leave a gap of at least

$$
\begin{aligned}
1-a^m-\frac{m a^{m-1}d}{n}
&\ge m a^{m-1}\left(1-a-\frac dn\right)\\
&=\frac{m a^{m-1}d(d-(1-a))}{n(1+a)}
 \ge\frac{m a^{m-1}d^2}{4n}.
\end{aligned}
$$

Since $\mathbb E U_1^j=(\alpha)_j/(n\alpha)_j$, putting $w=md/(a n\alpha)$ bounds the remaining terms by

$$
 a^m\sum_{j=2}^\infty\frac{(\alpha)_j}{j!}w^j
 \le K_\alpha a^m w^2 .
$$

Here $\delta$ can be chosen to ensure $w\le1/2$, where $(1-w)^{-\alpha}$ has bounded second derivative. The ratio of this bound to the gap is $O_\alpha(m/n)=o(1)$, even as $d$ tends to zero. At $d=0$ equality holds.

## 3. Uniform expansion away from the diagonal

Assume $d\ge\delta\sqrt n$. Define

$$
 t=a/b,\qquad v=\frac{k\alpha t}{m},\qquad z=\frac m{\alpha\sqrt k},
 \qquad b^2=\frac{n}{1+z^2v^2}.
$$

Now $a\le\sqrt{1-\delta^2/2}<1$ for large $n$. Write $D_{j,k}=(k\alpha)_j/(k\alpha)^j$ and $A_l=(\alpha)_l/l!$. The coefficient formula gives

$$
 F_m=\frac{m!\,b^m}{(n\alpha)^mD_{m,n}}
       \sum_{j=0}^m D_{j,k}\frac{(mv)^j}{j!} A_{m-j}. \tag{1}
$$

Uniformly for $0\le j\le m$, Taylor expansion of $\log(1+x)$ yields

$$
 \log D_{j,k}=\frac{j(j-1)}{2k\alpha}+O_\alpha(m^3/k^2).
$$

Thus $1\le D_{j,k}\le K_\alpha$. Stirling's formula gives $A_l\le K_\alpha(1+l)^{\alpha-1}$ and $A_l\sim l^{\alpha-1}/\Gamma(\alpha)$.

For $v\ge1$, $(mv)^j/j!$ is nondecreasing up to $m$. Bounding by the last term gives $F_m\le K_\alpha(m+1)^{1+\max(0,\alpha-1)}(ka/n)^m$, which tends uniformly to zero. For $0\le v\le1$, complete the exponential sum and use Stirling's formula to obtain

$$
\log F_m\le mL(z,v)+O_\alpha(\log m),\qquad
L(z,v)=\log z-1+v-\tfrac12\log(1+z^2v^2).
$$

In fact $mb/(n\alpha)=z\sqrt{k/n}/\sqrt{1+z^2v^2}$ and $m\log(k/n)=o(1)$.

The function $g(v)=e^{2(v-1)}-v^2$ has its unique maximum on $[0,1]$ at $r$. Indeed $g'/2=e^{2(v-1)}-v$ is strictly convex, positive at 0, negative at $1/2$ and zero at 1. Thus

$$
 L(C,v)=\tfrac12\log\left(\frac{e^{2(v-1)}}{C^{-2}+v^2}\right)\le0
$$

with equality only at $r$. Outside any sufficiently small fixed closed neighborhood $I\subset(0,1)$ of $r$, the upper bound for $L$ is strictly negative for $z$ close to $C$. We only need a precise expansion on $I$.

Let $J$ be Poisson with mean $mv$. The sum in (1) equals $e^{mv}\mathbb E[D_{J,k} A_{m-J}\mathbf1_{J\le m}]$, with the integrand defined as zero for $J>m$. Uniformly on $I$,

$$
\mathbb P(|J-mv|>m^{3/4})\le2e^{-c\sqrt m}
$$

for some $c>0$. Apply the exponential Markov inequality with parameters $\pm m^{-1/4}/4$ and use $\mathbb E e^{s(J-mv)}=\exp(mv(e^s-1-s))$. The tail remains negligible after any fixed polynomial factor. On the central event $J/m=v+O(m^{-1/4})$ and $m-J$ is comparable to $m$. The two preceding estimates give the uniform equivalent

$$
 \mathbb E[D_{J,k} A_{m-J}\mathbf1_{J\le m}]
 =(1+o(1))e^{\alpha z^2v^2/2}\frac{m^{\alpha-1}(1-v)^{\alpha-1}}{\Gamma(\alpha)}.
$$

Using $\log D_{m,n}=\alpha z^2/2+o(1)$ and Stirling's formula in (1) now gives

$$
\begin{aligned}
\log F_m&=m L(z,v)+(\alpha-\tfrac12)\log m+H_\alpha(z,v)+o(1),\\
H_\alpha(z,v)&=\tfrac12\log(2\pi)-\log\Gamma(\alpha)+(\alpha-1)\log(1-v)
                  +\tfrac12\alpha z^2(v^2-1). \tag{2}
\end{aligned}
$$

## 4. From integer estimates to the real switch

Write $A(s)=(1-r)(s-M)+(\alpha-\tfrac12)\log M+\log B_\alpha$. At $(C,r)$,

$$
 L=L_v=0,\qquad L_{vv}<0,\qquad C L_z=1-r .
$$

Shrink $I$ so $L_{vv}$ stays bounded above by a negative constant. Uniformly for competitors away from the diagonal, $\log F_m\le A(m)+o(1)$. To see this in $I$, subtract the value of (2) at $v=r$. The difference is at most

$$
-cm(v-r)^2+O((1+|m-M|)|v-r|)+o(1).
$$

Optimizing this bound costs $O((\log M)^2/M)=o(1)$. At $v=r$ the Taylor remainder in $z$ has the same order. Conversely every $v=r+O(1/m)$ gives $\log F_m=A(m)+o(1)$. We may choose $\delta<\sqrt{1-r}/2$ at the outset so these vectors belong to the region under consideration.

For real $q$ in the window put $j=\lfloor q\rfloor$ and $\theta=q-j$. For fixed $y$, Hölder's inequality gives convexity of $\ell(s)=\log F_s(y)$. For the upper bound use

$$
 \ell(q)\le (1-\theta)\ell(j)+\theta\ell(j+1).
$$

Section 1 supplies a common comparison vector for these two integer orders. In the near region Section 2 bounds the right side by zero. In the far region it is at most $A(q)+o(1)$. The integer window may be enlarged by two units.

For the lower bound fix the actual vector with $t=rq/(k\alpha)$ and the specified norm. At $i=j-1,j$, its parameter $v_i=rq/i=r+O(1/i)$, hence $\ell(i)=A(i)+o(1)$. Convexity on the preceding interval gives

$$
 \ell(q)\ge\ell(j)+\theta(\ell(j)-\ell(j-1))=A(q)+o(1).
$$

This use of neighboring slopes recovers the constant term. Merely locating the switch between consecutive integers would leave a unit-scale ambiguity.

Let $Q$ denote the displayed expression for $q_*$ without its remainder. Then $A(Q)=0$. For any fixed $\varepsilon>0$, in sufficiently high dimension the diagonal wins at $Q-\varepsilon$ for every vector, and a concrete vector strictly beats it at $Q+\varepsilon$. The interval property from Section 1 proves the formula.
