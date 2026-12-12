# 新种子直接项的角投影扇区

2026-12-12 UTC 首稿共 8 个模块、1,233 行，统一命名空间 `Froissart.SeedSector`。八模块均已增量核验，见[最终投影类型和公理](verification/Completion.log#L784)。

## 直接接口

末端 [SeedSectorWave](../output/Froissart/SeedSectorWave.lean) 的 `wave_sector hν hs hx hc he hn` 对 $s>4$ 和每个偶数 $n$，目标为

$$
0\le\operatorname{Im}\operatorname{wave}(d,n,s),\qquad
|\operatorname{Re}\operatorname{wave}(d,n,s)|\le100\operatorname{Im}\operatorname{wave}(d,n,s).
$$

这里的 $d$ 是送入 [SeedEllipse.wave](../output/Froissart/SeedEllipseCore.lean) 的双直接项传递函数。令 $q=(s-4)/2$，$u\in[-1,1]$，取 $t=-q(1-u)$。条件如下。

* $\nu$ 为同一有限测度，满足 [SeedTrajectory.Supported](../output/Froissart/SeedPrimitive.lean)，即几乎处处 $r\in[1,2]$。适用于实际光学项使用的概率测度。
* $x=h-8$ 在闭角区间连续，且有 `Rate.PosLimit X x`。仅有逐点 $h\ge8$ 不能代替角展开条件。正展开指 Legendre 系数非负，函数在负角余弦处允许取负值。
* `he` 在整个闭角区间把 $d(\operatorname{transferOfCos}(s,u))$ 识别成 `averaged ν q x u + averaged ν q x (-u)`。`averaged_piece ν hq x hu` 对 $q\ge0,u\le1$ 给出该平均正是 [SeedOptical.piece](../output/Froissart/SeedOptical.lean) 的下侧实转移图，第三个复变量为 $H(x)=8+x-i\pi$。

该入口提供 [SeedEllipse.comparison_of_crossed](../output/Froissart/SeedEllipseOptical.lean) 所需的符号及线性扇区。跨能量一致的吸收帽 $M$、物理对数对上述 $x$ 的识别、总振幅中直接项和交叉项的分拆由相应模块另证。下述绝对值上界允许依赖固定能量，不能直接当作 $M$。

## 与原稿和变体的关系

对应 [原稿的正测度与扇区](../input/manuscript/work/delayed-seed.md#positive-measure-for-the-trajectory) 及 [变体说明](SEED.md)。原稿使用有理平方根轨迹和正割因子。此处按实际 [SeedTrajectory](../output/Froissart/SeedTrajectory.lean) 使用

$$
a=\sqrt{19},\quad W(\xi)=e^{-\sqrt{a-\xi}},\quad b=W(0)=e^{-\sqrt a},\quad
g=10^{-6},\quad \gamma=g(W-b).
$$

标量层允许 $0\le g\le10^{-6}$，参数 $r\in[1,2]$，记 $d=rg$，故 $0\le d\le1/500000$。这里的标量 $d$ 只用于展开，和上一节的传递函数分属不同定理。取 $H_*=8-i\pi$、$H=H_*+x$，$k=\sqrt{q/2}$，$w=2k\sqrt{(1-u)/2}$，$U=W(iw)$、$V=W(-iw)$。目标直接项是

$$
i\beta(t)e^{(8+x)/2}H
\frac{\exp[dH(U-b)/2]-\exp[dH(V-b)/2]}{iw},
\qquad
\beta(t)=\left(\frac{2\sqrt{19}}{\sqrt{19}+\sqrt{19-t}}\right)^{16}.
$$

`sample_eq` 从 `SeedTrajectory.primitive_eq` 以及 `SeedForward.exp_phase` 推导上式的符号。在 $u=1$ 使用 `SeedTrajectory.primitive_zero` 验证可去值。理论推导只使用 [SeedForward](../output/Froissart/SeedForward.lean) 中的通用相位和分子，未套用原轨迹的导数。

## 固定指标的构造

令 $P_j(u)=(U^j-V^j)/(iw)$，端点取导数，$P_0=0$。写 $\omega=dH_*/2$、$E=e^{-b\omega}$。对 $A=1$ 或 $H_*$ 分别考察

$$
R_{A,n}=EA\sum_{m\ge0}\frac{\omega^m}{m!}P_{n+m}.
$$

目标 `Modes.row_sector` 在每个 $n\ge0$ 上为 $\operatorname{Re}R$、$100\operatorname{Re}R+\operatorname{Im}R$ 和 $100\operatorname{Re}R-\operatorname{Im}R$ 同时给出常数 $300000(n+1)B$ 的 `PosLimit`。

1. [SeedSectorScalar](../output/Froissart/SeedSectorScalar.lean) 对 $T_\tau(z)=\operatorname{Re}z+\tau\operatorname{Im}z$，$|\tau|\le1/100$，统一处理 $A\in\{1,H_*,H_*^2\}$。有 $\|H_*\|\le12$、$\|\omega\|\le1/50000$、$\|E-1\|\le1/10000$。对 $j=0,1$ 记 $v_m=T_\tau(EA\omega^m/(m+j)!)$，则 $1/2\le v_0\le600$，$|v_m|\le600(1/50000)^m$。`coeff_share` 进一步给出
   $$
   (m+2)|v_{m+1}|\le \tfrac12v_0 2^{-m}=:a_m,
   \qquad \sum_{m\ge0}a_m=v_0.
   $$
2. [SeedSectorCone](../output/Froissart/SeedSectorCone.lean) 假设 $P_n$ 有界正展开常数为 $Bn$，对 $n\ge1$，$(m+1)P_n-P_{n+m}$ 也有正展开，常数为 $2(n+m+1)B$。若 $(m+1)|c|\le a'$，则
   $$
   a'P_n+cP_{n+m}=(a'-(m+1)|c|)P_n
       +|c|[(m+1)P_n-P_{n+m}]+(c+|c|)P_{n+m}.
   $$
   三个系数都非负，合并常数至多 $5a'(n+1)B$。代入 $a_m$ 与 $v_{m+1}$，将 $m$ 换成 $m+1$，再用 `Rate.PosLimit.of_hasSum` 求和。
3. [SeedSector](../output/Froissart/SeedSector.lean) 对 $n\ge1$ 取 $j=0$。若 $n=0$，`row_zero` 先去掉 $P_0$，把 $d/2$ 提出，换成 $A H_*$、$j=1$ 并从 $P_1$ 起算。全程没有除以 $d$。内层复级数绝对收敛后才施加 $T_\tau$。最后取 $\tau=0,\pm1/100$ 即得三项界。

## 实际的功率与求和

* [SeedSectorLevy](../output/Froissart/SeedSectorLevy.lean) 实例化 $B=1$，调用 [SeedLevy](../output/Froissart/SeedLevy.lean) 的 `mass_eq`、`posLimit_sub`、`D_eq` 和 `D_forward`。质量 $e^{-n\sqrt a}n/\sqrt a\le1$，因为 $\sqrt a\ge1$。原有支配系数 $(n+m)/n\le m+1$，差额补非负倍的 $P_n$。端点的真实值为 $(b/\sqrt a)n b^{n-1}$。
* [SeedSectorSum](../output/Froissart/SeedSectorSum.lean) 以 $R_{H_*,n}+xR_{1,n}$ 为外层第 $n$ 项的系数，乘 $(dx/2)^n/n!$。用 $n+1\le2^n$ 使整个外层的界至多为 $300000B(1+X)e^{dX}$。再乘
  $$
  e^{4+(1-db)x/2}=e^{(8+x)/2}e^{-dbx/2}.
  $$
  由于 $1-db\ge0$，这个合并后的因子可直接使用 `PosLimit.exp`。乘 $i$ 交换实虚部并反转一个符号，故两个扇区边界交换。
* [SeedSectorFormula](../output/Froissart/SeedSectorFormula.lean) 的 `term_quotient`、`direct_quotient` 先求内和，再求外和，两次用指数恒等式。`delta_series`、`row_diagonal` 与 `direct_diagonal` 另证共点公式，乘 $i\beta$ 前为 $e^{(8+x)/2}H(dH/2)(b/\sqrt a)$。没有用形式上的 $0/0$ 充当端点。
* [SeedSectorPrimitive](../output/Froissart/SeedSectorPrimitive.lean) 以 `SeedLog.beta_posLimit` 处理实际衰减因子。`sample_absorptive` 在每个支撑内的 $r$ 证明三个被积角函数的锥条件，`sample_continuous` 给出闭角区间与 $[1,2]$ 上的联合连续性。
* [SeedSectorWave](../output/Froissart/SeedSectorWave.lean) 令 $J_n(F)=\int_{-1}^1 F(u)P_n^{\rm Leg}(u)\,du$。实、虚部各等于对应 `Rate.pair` 的两倍。对三个锥条件应用 `Rate.PosLimit.projection_nonneg`。利用紧乘积上的可积性和 Fubini 交换参数积分，得到同一 $\nu$ 下的平均投影。偶波的反射项恰好再乘 2，最后乘入 $\sqrt{(s-4)/s}/4$，与题面的偏波归一化一致。

## 查重与许可

复核本机公开源码索引，未发现直接处理该带标签指数差商、首项重排及 Legendre 锥比较的声明。本稿复用本单元 [角正级数闭包](SEED-LOG-ANGULAR.md#正级数闭包)、[RateFilter](../output/Froissart/RateFilter.lean) 的正投影和 [SeedMixture](../output/Froissart/SeedMixture.lean) 的正测度路线。TauCeti `e0c9948c` 的 Legendre 线性化和 sinc 恒等式沿用已有 [Apache-2.0 许可](../output/vendor/TauCeti.LICENSE)。锁版 Mathlib `31ce06ea` 直接调用 [复指数余项](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Complex/Exponential.lean#L467-L473)、[指数求和](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L639-L640)、[复级数分量](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Complex/Basic.lean#L599-L607) 和 [Fubini](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Integral/Prod.lean#L480-L484)。未添加额外外部源码或依赖仓。

## English summary

The fixed-order sector is obtained by assigning a dyadic fraction of the positive leading coefficient to each signed tail term. For the zeroth outer order, the missing constant mode is removed first and the first derivative supplies the forward value. The outer sum is identified with the actual exponential quotient and the entire optical primitive. Projection and parameter integration commute on a compact product. The result gives the sign and a linear sector of constant 100 for the even direct waves, conditional on the stated angular input. [SeedHigh](../output/Froissart/SeedHigh.lean) verifies those angular inputs and combines the sector with the uniform size bound.
