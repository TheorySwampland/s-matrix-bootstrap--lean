# 复平方根两支的整函数表示

2026-12-12 UTC。命名空间 `Froissart.SeedEntire`。初稿 `SeedEntire.lean` 209 行、`SeedEntireBound.lean` 124 行，共 37 个公开定理。已将两份源码移入 `output/Froissart/`，完成增量编译和[公理审计](verification/Optical.log)。验收状态以[构建记录](verification/Build.tsv)和[审计记录](verification/README.md)为准。

## 与构造的对应

[延迟种子原稿](../input/manuscript/work/delayed-seed.md#parameter-and-formula)使用含 $\gamma(\sqrt v)$ 和 $\gamma(-\sqrt v)$ 的差商。[新方案](SEED.md)研究另一种轨迹因子 $W(\xi)=e^{-\sqrt{a-\xi}}$，$a=\sqrt{19}$。本模块给出整个复平面上的偶、奇部分，允许把实际两支根的选择留给 [SeedSheet](../output/Froissart/SeedSheet.lean)。等式本身不要求固定 $a$ 或具体轨迹。它们不构成整题振幅，也不单独给出偏波正性。

## 基本恒等式

定义 $C(z)=\sum_{n\ge0}z^n/(2n)!$，$D(z)=\sum_{n\ge0}z^n/(2n+1)!$。在任意半径 $R$ 的开圆盘中，两级数逐项由 $R^n/n!$ 控制。`differentiable_factorial_series` 对所有 $d(n)\ge n$ 的分母 $d(n)!$ 都适用。`coshRoot_sq`、`sinhcRoot_sq` 给出

$$
C(q^2)=\cosh q,\qquad qD(q^2)=\sinh q,\qquad C(0)=D(0)=1.
$$

$D(0)$ 直接取自常数项。对 $q^2=z$，令

$$
c=e^{-S}C\left(\frac{z}{(2S)^2}\right),\qquad
d=\frac{e^{-S}}{2S}D\left(\frac{z}{(2S)^2}\right).
$$

`exp_neg_sub` 和 `exp_neg_add` 分别给出 $e^{-(S-q/(2S))}=c+qd$ 和 $e^{-(S+q/(2S))}=c-qd$。证明不消去分母，因此在 Lean 的除法总值下也包含 $S=0$。应用于解析根时必须使用 $S\ne0$，由 `SeedSheet.S_ne` 提供。对整函数

$$
E(U,V,w,z)=2wV e^{wU}D\big(z(wV)^2\big),
$$

`mul_expDiv` 给出 $qE=e^{w(U+qV)}-e^{w(U-qV)}$。`expDiv_eq_div` 在 $q\ne0$ 时还原通常差商。`expDiv_zero` 给出合流值 $2wV e^{wU}$。所有定义均有 `*_star` 共轭公式。`center`、`slope` 和 `expDiv` 的 `*_analyticAt` 与 `*_differentiableAt` 支持任意复赋范空间上的参数合成，包括多个同时变化的复参数。

## 一致界

`sinhcRoot_integral` 对全部 $q$ 证明 $D(q^2)=\int_0^1\cosh(tq)\,dt$。先对非零 $q$ 对 $t\mapsto\sinh(tq)$ 应用实区间微积分基本定理，再代入 $D(0)=1$。因此 $|C(q^2)|,|D(q^2)|\le e^{|\Re q|}$。当两支 $S\mp q/(2S)$ 的实部非负时，`norm_center_slope_of_roots` 给出 $|c|\le1$ 和 $|d|\le1/(2|S|)$。实际应用可对 $q,-q$ 分别使用 `SeedSheet.R_re`。

若 $\Re(w(U\pm qV))\le B$，则 `norm_expDiv_of_re` 给出 $|E|\le2|w||V|e^B$。若 $|U\pm qV|\le A$，则 `norm_expDiv_of_norm` 可取 $B=|w|A$。所有这些界在 $q=0$ 仍成立。

## 复用和核验范围

* 直接引用锁版 Mathlib `31ce06ea` 的 [Complex.cosh_eq_tsum 与 sinh_eq_tsum](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean#L124-L135)、[局部一致收敛定理](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Complex/LocallyUniformLimit.lean#L171)、[指数级数控制](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecificLimits/Normed.lean#L1101)及复导数限制到实轴的 `HasDerivAt.comp_ofReal`。锁版环境为 Lean 4.37.0-rc1。[Mathlib 许可](../output/vendor/mathlib.LICENSE)为 Apache-2.0。
* 本机查重包括 TauCeti `e0c9948c` 和 lean-DLMF `6f0bc494`。[lean-DLMF 的平方根双曲正弦](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/Legendre/SimplePole/CoefficientData.lean#L82) 处理 $\sinh^2\sqrt z$ 在 $z\ne0$ 的可微性。[无穷乘积](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMFMathlib/Analysis/Complex/TrigonometricProducts.lean#L34) 使用 $\sinh z/z$ 在零点单独赋值。两者均未覆盖所需的 $D(z)$ 在整个复平面的合成定理，未移植或导入。版本、许可见[查重总表](UPSTREAM.md)。
* 建议主端逐项核对两个级数的整性、平方代入、零值与共轭，三个复合函数的解析性，以及 `sinhcRoot_integral`、`norm_center_slope_of_roots`、`norm_expDiv_of_re` 的最终类型和传递公理。
