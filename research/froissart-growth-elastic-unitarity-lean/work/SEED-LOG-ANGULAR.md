# 未平移对数的角正性

2026-12-12 UTC，首次交付 367 行证明稿。已完成[增量核验](verification/Optical.log)。对应 [原稿的角正性](../input/manuscript/work/delayed-seed.md#positive-angular-function) 与 [未平移变体](SEED.md)，使用 [双平方根对数](SEED-LOG.md) 的定义和阈值。

## 目标

取 $s\ge23$，$q=(s-4)/2$，$u\in[-1,1]$。目标 `Froissart.SeedLog.angular_posLimit hs` 为下列函数构造某个有限上界 $C$ 和 [Rate.PosLimit](../output/Froissart/RateClosure.lean) 见证。

$$
\operatorname{Re}L_+(s)+\operatorname{Re}L_-(-q(1+u))
-\operatorname{Re}L_-(-q(1-u))-\tfrac12\log2.
$$

`PosLimit` 给出一列有限非负 Legendre 混合，所有近似在闭角区间共用绝对值上界，且逐点收敛到目标。上界可依赖当前能量。结合 [RateFilter](../output/Froissart/RateFilter.lean) 的 `PosLimit.projection_nonneg`，它控制每个阶数的投影。这里使用题面指定的 `legendre` 归一化。

## 平方根差

[SeedLogAngularRoot](../output/Froissart/SeedLogAngularRoot.lean) 只依赖 [RateClosure](../output/Froissart/RateClosure.lean) 及算术策略。对任意 $a>0,q\ge0$，记

$$
R=\sqrt{a+q},\qquad C_a=R-\sqrt a,\qquad d_a(u)=R-\sqrt{a+q-qu}.
$$

定义 $P_0=0$，$P_{n+1}=(qu+P_n^2)/(2R)$。由 [RatePositive](../output/Froissart/RatePositive.lean) 的常数、线性项、正数乘法、和与积闭包，每项都是非负 Legendre 混合。$q+C_a^2=2RC_a$ 保证 $|P_n|\le C_a$。由 $d_a(R+\sqrt{a+q-qu})=qu$ 同得 $|d_a|\le C_a$。差为

$$
P_{n+1}-d_a=\frac{P_n+d_a}{2R}(P_n-d_a).
$$

由于 $0\le C_a<R$，得到 $|P_n-d_a|\le C_a(C_a/R)^n$，包括 $q=0$。这是 `sqrtGap_posLimit ha hq` 的构造。

设 $B=\sqrt a+R$。恒等式

$$
\frac{2\sqrt a}{\sqrt a+\sqrt{a+q-qu}}
=\frac{2\sqrt a}B\left(1-\frac{d_a(u)}B\right)^{-1}
$$

允许直接用 `PosLimit.geom` 和 `PosLimit.pow`。`beta_posLimit_of_pos ha hq M` 取幂 $2M$，`beta_posLimit hq M` 专取 $a=19$。

## 对数闭包和反射

[SeedLogAngularClosure](../output/Froissart/SeedLogAngularClosure.lean) 提供与本变体无关的两个闭包。

* `Rate.PosLimit.negLog` 从 `PosLimit C f`、$C<1$ 给出 $-\log(1-f)$ 的 `PosLimit`，共同上界为 $-\log(1-C)$。令 $P_n$ 为原近似，同一指标取 $\sum_{j=1}^{n} P_n(u)^j/j$。余项至多 $C^{n+1}/(1-C)$。先估计近似点处的对数，再用 $P_n(u)\to f(u)$ 和 $1-f(u)>0$。无需交换两个极限。
* `Rate.PosExpansion.subReflected` 与 `Rate.PosLimit.subReflected` 对 $f(u)-f(-u)$ 逐项乘 $1-(-1)^k$，故偶次项消失，奇次项翻倍。新上界为 $2C$，与投影阶数无关。

## 合成

[SeedLogAngular](../output/Froissart/SeedLogAngular.lean) 用

$$
D(u)=\frac{d_{21}(u)+d_{20}(u)}{\sqrt{21+q}+\sqrt{20+q}},\qquad
B_q=\sqrt{21+q}+\sqrt{20+q}.
$$

由 `rootLoss_posLimit`，该分母下的共同上界严格小于 1。`L_re_rootLoss` 将未反射的实轴值写成 $2\log(B_q/2)+2\log(1-D(u))$。令 $F=-\log(1-D)$，原目标两转移项之差恰为 $2(F(u)-F(-u))$，符号与 `subReflected` 一致。于是 `angular_difference hq` 只要求 $q\ge0$。

`angular_constant` 由 $|U_+(s)|^2\ge s-21\ge2$ 给出 $\operatorname{Re}L_+(s)\ge\log2$。`angular_posLimit_of_le` 允许任意保留量 $c\le\operatorname{Re}L_+(s)$ 和 $q\ge0$。最后的 `angular_posLimit hs` 取物理 $q$ 和 $c=(\log2)/2$。

## 正级数闭包

另交 [SeedLogAngularSeries](../output/Froissart/SeedLogAngularSeries.lean) 中的通用引理。该文件只需本单元的 `RateClosure` 和 Mathlib，调用时单独导入。设 `Rate.PosLimit (c n) (G n)` 对每个 $n$ 成立，$\sum_n c_n$ 可和。`PosLimit.tsum` 给出

$$
\operatorname{PosLimit}\left(\sum_n c_n,\ u\mapsto\sum_n G_n(u)\right).
$$

证明选取各项的有界近似 $P_{n,m}$，在第 $m$ 步只取 $n<m$ 的有限和。对固定 $n,u$，截断后仍收敛到 $G_n(u)$，且始终受 $c_n$ 控制。调用锁版 Mathlib 的 [Tannery 定理](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Normed/Group/Tannery.lean#L46-L52) 即可。`PosLimit.summable` 单列每个角度的可和性，`PosLimit.of_hasSum` 接受物理区间上的指定和式。结合 [指数级数](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L639-L640) 与 [实指数的一致性](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Exponential.lean#L213-L214)，`PosLimit.exp` 将 $f$ 的上界 $C$ 变为 $e^C$。

原稿 [轨迹的正测度](../input/manuscript/work/delayed-seed.md#positive-measure-for-the-trajectory) 中的第 $n+1$ 次卷积项可对接 `PosLimit.expSeries_succ` 和 `PosLimit.expWeighted`。后者要求 $d\le1$，$f$ 有界正展开的常数为 $C$，各 $G_n$ 的相应常数为 $(n+1)Bd^n$。此时下式满足 `PosLimit`，对应常数为 $C B e^{C/2}/2$。

$$
e^{(1-d)f(u)/2}
\sum_{n\ge0}\frac{(f(u)/2)^{n+1}}{(n+1)!}G_n(u)
$$

这里 $(n+1)$ 与阶乘末项消去，且 $e^{(1-d)C/2}e^{dC/2}=e^{C/2}$。原稿若取 $G_n=D(\mu_\lambda^{*(n+1)})$，需另证其测度条件。最终变体采用[统一推前](SEED-LEVY.md)和[锥比较](SEED-SECTOR.md)。

## 复用边界

平方根迭代借鉴 [RateApprox](../output/Froissart/RateApprox.lean) 的多项式压缩方法。乘积闭包沿用 TauCeti `e0c9948c` 的 `legP_mul_legP` 及本单元与 lean-102 共享的正系数展开，许可见 [TauCeti.LICENSE](../output/vendor/TauCeti.LICENSE)。反射调用 [Neumann](../output/Froissart/Neumann.lean) 的 `legendre_neg`。对数估计直接使用锁定 Mathlib `31ce06ea` 的 [实对数 Taylor 余项](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean#L219-L220) 和 [实对数求和](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean#L363-L364)。未发现可直接导入的本题两带标签根号角函数。此处未新增外来证明源码。以上结论只覆盖角对数及衰减因子的正性，轨迹、截距导数、组合振幅和全能区酉性另需证明。

## English summary

Positive polynomial iterates approximate the square-root deficit on the entire angular interval. Normalizing the sum of the two deficits gives a bound below one, so a diagonal Taylor approximation yields logarithmic closure. Subtracting the reflected function removes all even Legendre orders and doubles the odd ones. The same square-root construction gives the damping factor with threshold 19 by geometric closure. A separate application of Tannery's theorem handles summable families and weighted exponential series, conditional on the actual angular inputs and their bounds.
