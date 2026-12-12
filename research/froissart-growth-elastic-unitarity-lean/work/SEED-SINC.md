# 种子角核的平方与正测度混合

## 归一化

对应[延迟种子原稿的正测度表示](../input/manuscript/work/delayed-seed.md#positive-measure-for-the-trajectory)。沿用锁定定义的 $P_n$ 和 [Rate.pair](../output/Froissart/RatePair.lean) 的半积分。记

$$
S_a(z)=\operatorname{sinc}\!\left(2a\sqrt{(1-z)/2}\right),\qquad
J_n(a)=\sum_{i=0}^{\infty}\frac{(-1)^i(2a)^n a^{2i}(n+i)!}{i!\,[2(n+i)+1]!}.
$$

这里 $J_n$ 对应原稿的球 Bessel 函数 $j_n$ 的幂级数。源码按级数定义，不需要与另一库中的复阶 Bessel 定义等同。`SeedSinc.pair_eq_square` 与 `SeedSinc.pair_nonneg` 的目标为

$$
\frac12\int_{-1}^{1}S_a(z)P_n(z)\,dz=J_n(a)^2\ge0
\quad(n\in\mathbb N,\ a\in\mathbb R).
$$

[SeedSinc.lean](../output/Froissart/SeedSinc.lean) 在 $2a\sqrt{(1-z)/2}=0$ 处直接取幂级数常数项，非零时使用 [Real.hasSum_sin](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean#L105-L107)。在 $[-1,1]$ 上，截断多项式均由 $\sum_k |(2a)^{2k}/(2k+1)!|$ 控制。`Rate.pair_tendsto` 将有限项投影推至极限。前 $n$ 个矩为零，余项由 [SeedMoment.moment_add](../output/Froissart/SeedMoment.lean) 给出，两个 $(-1)^n$ 抵消后正好得到 [SeedSquare.hasSum_square](../output/Froissart/SeedSquare.lean) 中实级数的 Cauchy 乘积。以上包括 $a=0$ 和前向端点 $z=1$。

## 一致闭包

[SeedSincClosure.lean](../output/Froissart/SeedSincClosure.lean) 中 `pair_offdiag` 和 `pair_diag` 使用既有的矩公式与锁定 Legendre 多项式的最高次系数，得到 $\langle P_m,P_n\rangle=\delta_{mn}/(2n+1)$。借助 [Rate.PosExpansion](../output/Froissart/RatePositive.lean)，$((1+z)/2)^k$ 是有限正和，在 $z=1$ 的值为 1。反射 $z\mapsto-z$ 只给系数乘 $(-1)^n$，故 $((1-z)/2)^k$ 的 Legendre 系数绝对值之和恰为 1。这给出 Taylor 次数与自旋两指标的绝对可和主控，`addition` 据此交换求和。

令 $b_n(a)=(2n+1)J_n(a)^2$。`mass_one` 从 $z=1$ 处得到 $\sum_nb_n=1$。`partial_error`、`uniform`、`posLimit` 使用同一列截断的正多项式，且

$$
\sup_{-1\le z\le1}\left|S_a(z)-\sum_{n<N} b_n(a)P_n(z)\right|
\le 1-\sum_{n<N} b_n(a).
$$

对每个固定 $a$ 取得角度上的一致收敛。`Rate.PosLimit 1` 可与其他正角函数相乘。

## 正测度

[SeedMixture.lean](../output/Froissart/SeedMixture.lean) 中 `ν : Measure ℝ` 限制到闭半轴 $[0,\infty)$，唯一有限性前提 `FirstMoment ν` 为该半轴上 $r\mapsto r$ 可积。允许原子、零点质量和无穷总质量，无需给定密度或假定 $\sigma$ 有限性。对所有实 $k$，

$$
D_\nu(k,z)=2\int_{[0,\infty)} rS_{kr}(z)\,\nu(dr),\qquad
\langle D_\nu(k,\cdot),P_n\rangle
=2\int_{[0,\infty)}rJ_n(kr)^2\,\nu(dr).
$$

`square_integrable` 记录右端的实际可积性。`posLimit` 的公用界为 `mass ν`，即两倍一阶矩。对每个有限自旋和先逐项积分，全部近似的主控为 $2r$。极限由单积分支配收敛给出，没有交换两个可能不满足 $\sigma$ 有限性条件的测度。`pair_mode` 通过每一固定波的投影最终不再变化确定其系数。

`pair_mono` 在 $\mu\le\nu$ 下证明全部半积分系数单调。`posLimit_sub_of_le` 直接用两组系数的差构造 $D_\nu-D_\mu$ 的正近似，避免测度相减。`pair_mono_scaled` 适用于 $\mu\le c\nu$、$0\le c<\infty$ 的控制。单调性针对 Legendre 系数。sinc 可以变号，单个角度的函数值序一般无法保证。`physical_posLimit` 取 $s\ge4$、$k=\sqrt{s-4}/2$，还原物理变量 $t=(s-4)(z-1)/2$。

## 查重与范围

* 按固定归档只读核查 [TauCeti Sinc](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/SpecialFunctions/Trigonometric/Sinc.lean)，SHA-256 为 `26dade03f05566b1d8f828ef8c3b2984968a3e1cde19869a5a8e8d5280e2e02a`。该文件给出解析性、局部正性及若干恒等式。任意实频率下的各波正性需要额外证明。
* [lean-DLMF BesselAddition](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/SphericalHarmonics/BesselAddition.lean#L437-L447)，SHA-256 为 `39cad48ea37f520ef87ba06be4fad78120695e4ab082d10308f84bbecf1c98ca`。现成公式要求半径严格为正、距离非零，使用复阶 Bessel 与 Gegenbauer 多项式。等半径且 $z=1$ 正是质量归一化所需的零距离端点。[TauCeti 直交公式](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/SpecialFunctions/Legendre/Orthogonality.lean#L71-L84) 另需 Jacobi 权测度依赖。此处直接复用本单元的锁定归一化与有限矩，未增移植文件或依赖。两上游均为 Apache-2.0，版本与许可见[上游记录](UPSTREAM.md)。
* 三份新稿按 `SeedMoment`、`SeedSquare` 完成后依次导入 `SeedSinc`、`SeedSincClosure`、`SeedMixture`。已完成[类型和传递公理检查](verification/Optical.log)。该组处理给定正测度的角函数。[轨迹](SEED-LEVY.md)给出了实例。
