# A397501 端点空缺块对的联合 Lucas 投影

官方子目标 `oeis-a397501.R1.H2.R1.H2` 要对每个满足 `RemainingRow` 的奇数行 $n$，排除互不相交的内部块 $A,B\subseteq\{1,\ldots,n-1\}$ 同时具有重量 $2^{n-2}$。这里的重量是块内二项式系数之和。父归约由 NicholasWierenga 给出。以下定理排除了满足特定算术条件的行，并给出了该官方陈述的进一步等价形式。 [官方归约 #159238](https://github.com/lefttosolve2/open-math-agents/pull/159238)

## 保留两个块的共享约束

折叠每个镜像对 $\{i,n-i\}$，分别记两个块在这一对上的占用数为 $x_i,y_i$。互不相交给出 $x_i+y_i\le2$。不同素数的 Lucas 投影必须来自同一组占用数。

当 $n=p^a K+r$ 且 $0\le r<p^a$ 时，置 $P=p^a$。模 $p$ 的系数可换成

$$
w(i)=\binom{r}{i\bmod P}\binom{K}{\lfloor i/P\rfloor}.
$$

这组投影系数在行内部的总和为 $2^{K+r}-2$。下面使用的参数里，两块的投影重量均同余于 $t=2^{K+r-2}$。若 $t\ge2$ 且 $p>2t-2$，则两块的投影重量均恰为 $t$。若有一块取到下一个可能值 $t+p$，两块之和便超出行内部的总重量。 [投影与总量界](proof/PrimeInteraction.lean) · [系数求和](proof/PowerOfTwoInteraction.lean)

## 已证明的排除定理

下表中 $p,q,\ell$ 为素数，$b\ge1$，$C=\ell^c$，$K=2^{k+1}$，各指数为自然数。

| 行参数 | 额外条件 |
| --- | --- |
| $n=2q^b+3$ | $p^a=2q^b+1$，$p>2$，$q>14$ |
| $n=q^bK+1$ | $p^a=q^bK-1$，$p>2$，$q>2^K-2$ |
| $n=p^a C+2=q^bK+1$ | $a\ge1$，$\ell>2$，$p>2^{C+1}-2$，$q>2^K-2$ |

**第一行。** 模 $p$ 的投影使每块满足 $2x_1+x_2=2$。记 $Q=q^b$。模 $q$ 的投影使每块满足 $3x_1+3x_2+x_3+2x_Q+6x_{Q+1}=8$。首式迫使后一式的 $x_{Q+1}=0$，并使两个块在前两对上的总占用数至多为 3。于是后一式在两个块上的左端总和最多为 $9+2+4=15$，与所需的 16 矛盾。取 $p=1187,q=593,a=b=1$ 即排除第 1189 行。 [素数幂定理](proof/PrimeInteraction.lean)

**第二行和第三行。** 模 $q$ 的投影给每块恰好 $2^{K-1}$ 的重量。由于 $K$ 是 2 的幂，除第一镜像对以外，内部投影系数全为偶数。因此 $x_1,y_1$ 都是偶数。第三行的模 $p$ 投影使每块恰好有 $2^C$ 的重量。将这个小整数等式再对 $\ell$ 取模时，高位行的内部系数全消失，给出 $2x_1+x_2\equiv2\pmod\ell$，另一块也一样。由第一对的共享容量，至少一块的第一对占用数为 0，于是该块必须占满第二对。对另一块，第二对占用数为 0，模 $\ell$ 的同余迫使第一对占用数为 1，违背偶性。第二行可取 $C=1$，也有单独的短证明。 [偶性引理](proof/PowerOfTwoInteraction.lean) · [混合高位定理](proof/MixedDigitInteraction.lean)

第 747 行满足 $747=149\cdot5+2=373\cdot2+1$，因此可用第三个定理排除。另有一个四素数的精确余数穷举证书，可单独重放。Lean 对 747 和 1189 都验证了原来的 `RemainingRow` 条件及上轮 `PassesInteriorCompression` 条件。 [两行的官方条件与独立证书](proof/OfficialJointExamples.lean) · [余数穷举](proof/ModularExhaustion.lean)

## 与官方目标的关系

`official_leaf_iff_after_joint_projections` 对接了父归约的确切 Lean 声明。官方叶子等价于在 `RemainingRow` 中，通过端点空缺压缩且处于上述排除条件之外的所有行上排除精确整数块对。对这些剩余行还需要统一论证，或构造满足全部官方条件的反例。 [等价定理](proof/OfficialJointExamples.lean)

下面的命令接受已缓存的 Formal Conjectures 工作树，固定版本为 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`，Mathlib 固定为 `0df444a360eaa60ab8c11dca51a86af692955474`，Lean 为 4.33.1。若在命令末尾依次附加官方 `statements/oeis-a397501.lean`、`reductions/oeis-a397501.R1.lean` 和 `reductions/oeis-a397501.R1.H2.R1.lean`，便会核对三个文件的 Git blob 并重放官方桥接。 [复验脚本](replay.sh)

~~~bash
bash research/oeis-a397501/endpoint-free/joint/replay.sh /path/to/formal-conjectures
~~~
