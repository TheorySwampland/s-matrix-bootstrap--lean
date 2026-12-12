# 种子 sinc 展开的实平方系数

2026-12-12 UTC。[SeedSquare](../output/Froissart/SeedSquare.lean) 已编译，命名空间为 `Froissart.SeedSquare`。类型和传递公理见[独立检查](verification/Optical.log)。

## 原稿位置

[延迟种子原稿](../input/manuscript/work/delayed-seed.md#positive-measure-for-the-trajectory) 用球 Bessel 加法公式说明 $\operatorname{sinc}(2kr\sin(\theta/2))$ 的 Legendre 投影非负。令 $a=kr$。本模块处理该投影中出现的一个实级数的平方。对 $n,i\in\mathbb N$，$a\in\mathbb R$，定义

$$
b(n)=\frac{n!}{(2n+1)!},\qquad
t_i=\operatorname{term}(n,a,i)
=\frac{(-1)^i(2a)^n a^{2i}}{i!}\,b(n+i).
$$

没有正频率、非零半径或 $n>0$ 的前提。实级数 $\sum_i t_i$ 可以直接放在平方中，后续投影不需要再证明它等于某个外部库的特殊函数。

## 有限卷积

`b_step` 给出 $b(k)=4(k+3/2)b(k+1)$。令 $[x]_j=\prod_{h=0}^{j-1}(x-h)$。由归纳和 [下降阶乘递推](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/Polynomial/Pochhammer.lean#L320-L333)，`b_desc` 与 `b_choose` 给出

$$
b(k)=4^j b(k+j)[k+j+1/2]_j
    =4^j b(k+j)\,j!\binom{k+j+1/2}{j}.
$$

在 $i+j=m$ 上令 $N=n+m$，$h=N+1/2$。对 $b(n+i)$ 用 $j$ 步，对 $b(n+j)$ 用 $i$ 步，两项的阶乘恰与分母抵消。于是 `term_mul` 的乘积为

$$
t_i t_j=(-1)^m(2a)^{2N} b(N)^2
  \binom{h}{i} \binom{h}{j} .
$$

对两份 $h$ 应用 Chu–Vandermonde。因 $2h=2N+1$，可用自然数二项式系数，再转回实数阶乘比。`convolution n m a` 得出

$$
\sum_{i+j=m} t_i t_j
=\frac{(-1)^m(2a)^{2(n+m)}}{(2(n+m)+1)!}
  \frac{((n+m)!)^2}{m!\,(2n+m+1)!}.
$$

计算只消去正整数阶乘，从未除以 $a$。定理左端直接使用 `Finset.antidiagonal m`，无需在无穷和中处理截断减法。

## 绝对收敛与投影接口

`b_nonneg`、`b_le_one`、`norm_term_le` 保证 $0\le b(k)\le1$ 以及 $|t_i|\le|2a|^n(a^2)^i/i!$。`summable_norm_term` 与 `summable_term` 给出绝对收敛和收敛。`hasSum_square n a` 直接以卷积等式的右端为第 $m$ 项，结论是其和为 $(\sum_i t_i)^2$。所用 Cauchy 乘积有绝对收敛保证。

接入 `SeedSinc.hasSum_moment` 时，$z=\cos\theta$，$w=(1-z)/2$。所需的矩为 $\tfrac12\int_{-1}^1w^k P_n(z)\,dz$。若 $k<n$ 则该矩为零，若 $k=n+m$ 则所需矩值为 $(-1)^n((n+m)!)^2/(m!(2n+m+1)!)$。它与 sinc 泰勒系数 $(-1)^k(2a)^{2k}/(2k+1)!$ 相乘正好得到上述项。这里的平方对应半积分，若写成 Legendre 展开系数还要乘 $2n+1$。矩公式、从有限投影到极限的交换以及正测度积分由相邻模块处理。

## 查重与复用

* 沿用[本单元上游核对](UPSTREAM.md)，本地查到 [lean-DLMF 6f0bc494 的 Bessel 加法公式](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/SphericalHarmonics/BesselAddition.lean#L437-L446)。其结论要求复阶实部大于零、两个半径为正、两点距离平方为正。该文件的 [sum_choose 与 hasSum_product](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/SphericalHarmonics/BesselAddition.lean#L172-L250) 使用正则化超几何函数与 Gamma 函数。直接套用还要处理相同点和零频率，并移植相应特殊函数库。
* 在本机完整归档中核对了 [TauCeti e0c9948c 的 ChuVandermonde](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/SpecialFunctions/Hypergeometric/ChuVandermonde.lean#L46-L68)。`ordinaryHypergeometric_neg_nat_one` 在特征零拓扑域上处理 ${}_2F_1(-n,b;c;1)$，要求上升阶乘 $(c)_n\ne0$。[TauCeti 的 Jacobi 首项系数证明](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/RingTheory/Polynomial/Jacobi/Basic.lean#L207-L221) 与 [GDM PaperLib 的 Jacobi 辅助式](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/OrthogonalPolynomials/Jacobi.lean#L80-L102) 分别指向 Mathlib 的下降阶乘版和二项式版。上述三个工程均未复制或新增导入。
* 本稿只依赖锁版 Lean 4.37.0-rc1 与 Mathlib `31ce06ea`，沿用 Apache-2.0。直接调用 [Ring.descPochhammer_eq_factorial_smul_choose 和 Ring.choose_natCast](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/Binomial.lean#L395-L407)、[Ring.add_choose_eq](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/RingTheory/Binomial.lean#L523-L536) 及 [Nat.cast_choose](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Data/Nat/Choose/Cast.lean#L35-L41)。实数给出二项式环实例，两个参数相等且可交换。绝对收敛使用 [Real.summable_pow_div_factorial](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecificLimits/Normed.lean#L1101) 和 [范数收敛下的 Cauchy 乘积](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Normed/Ring/InfiniteSum.lean#L108-L127)。

## 核验范围

用精确分数独立比较有限恒等式两边。对 $0\le n\le12$、$0\le m\le16$、$a\in\{0,-2,1,-1/2,7/3\}$，1105 组均相等。此检查只用于核对符号、阶乘次序和零频率。新增模块已实编，检查覆盖 `convolution`、`summable_term` 和 `hasSum_square` 的最终类型与传递公理。本结论不包含整题振幅的构造或酉性，也未运行整题 Comparator。
