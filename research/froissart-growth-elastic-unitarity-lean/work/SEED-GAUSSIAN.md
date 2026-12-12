# 指数平方根轨迹的高斯积分

2026-12-12 UTC。首次交付 `draft/SeedGaussianReal.lean` 137 行及 `draft/SeedGaussian.lean` 154 行，命名空间为 `Froissart.SeedGaussian`。按单队列调度，仅由主端迁移并实编。

## 结论与适用范围

对实数 $n>0$、复数 $\operatorname{Re}z>0$，令

$$
F(n,z,x)=\exp\!\left(-n^2x^2-\frac{z}{4x^2}\right),\qquad
I(n,z)=\int_{(0,\infty)} F(n,z,x)\,dx.
$$

`integrand` 为 $F$，`integrable hn hz` 给出绝对可积性，`integral hn hz` 给出

$$
I(n,z)=\frac{\sqrt\pi}{2n}\exp(-n\sqrt z).
$$

取复平方根主支。`integrable_of_nonneg` 允许 $\operatorname{Re}z=0$，`integral_ofReal` 另覆盖 $z=0$。没有对整条虚轴宣称等式，$n=0$ 也不在结论内。

[原稿](../input/manuscript/work/delayed-seed.md#parameter-and-formula) 的轨迹是平方根的分式。这里为新变体 $a=\sqrt{19}$、$W(\xi)=\exp(-\sqrt{a-\xi})$、$\gamma(\xi)=g(W(\xi)-W(0))$ 提供积分公式。取 $z=a-\xi$ 和 $r(x)=1/(4x^2)$。在 $\operatorname{Re}\xi<a$ 上，

$$
 W(\xi)^n=\int_0^\infty e^{\xi r(x)}
   \frac{2n}{\sqrt\pi}\,e^{-n^2x^2-a r(x)}\,dx
 \qquad(n=1,2,\ldots).
$$

向 $r$ 轴推前所得的正测度、质量和轨迹移位由 `SeedLevyMeasure` 和 `SeedLevyTransform` 处理。原稿的轨迹导数、模长估计和高能正系数不随本次替换自动保留。

## 证明路线

1. `gaussian_reciprocal` 取 $A,q>0$，$R(x)=x-q/x$，$J(x)=q/x$，$G(x)=e^{-A R(x)^2}$。$R$ 把正半轴双射至全实轴，导数为 $1+q/x^2$。[一维雅可比换元](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Function/JacobianOneDim.lean#L59-L75) 与 [高斯积分](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean#L210) 给出 $(1+q/x^2)G(x)$ 可积且积分为 $\sqrt{\pi/A}$。先由支配与相减推出两部分各自可积。再用 $J$ 是正半轴上的对合、$R(J(x))=-R(x)$，得 $\int G(x)\,dx=\int(q/x^2)G(x)\,dx$。
2. `integral_real` 对 $b>0$ 选 $A=n^2$、$q=\sqrt b/(2n)$，配方得到 $-n^2x^2-b/(4x^2)=-n\sqrt b-n^2(x-q/x)^2$。只在 $x>0$ 上清分母。$b=0$ 单独使用 [正半轴高斯积分](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean#L289)。`integral_ofReal` 通过非负实轴的主平方根和实积分的复嵌入传递等式。
3. `norm_integrand` 和 `norm_le` 给出 $|F(n,z,x)|=\exp(-n^2x^2-\operatorname{Re}z/(4x^2))\le e^{-n^2x^2}$。固定 $x>0$ 时被积函数关于 $z$ 整，固定 $z$ 时关于 $x$ 可测。`analytic_integral` 用已移植的 [局部可积主控下积分全纯性](../output/Froissart/BoundaryParametric.lean#L229) 取整个开右半平面为同一个邻域。主平方根在该半平面全纯。两边在正实轴相等，以实数从右趋近 1 给出复平面中的聚点，再用 [解析恒等定理](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Analytic/IsolatedZeros.lean#L234-L238) 得到 `integral`。

## 查重与移植

* 参见[单元上游记录](UPSTREAM.md)。在本机 lean-DLMF `6f0bc494` 的归档中逐文件检索。直接移植 [ReciprocalExponential.lean 第 31–132 行](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMFMathlib/Analysis/SpecialFunctions/Integrals/ReciprocalExponential.lean#L31-L132)，保留作者和[许可](../output/vendor/DLMF.LICENSE)。原件全文件 SHA-256 为 `70ba133afc54b6c2eb3421e580724d47708d3153fad4f0ff56b9fd0bad016704`。改导入、命名空间和私有声明的可见性，首次交付时第 32–132 行逐字相同，含末尾换行的 SHA-256 为 `81d67cf39103188e95bf26c53cdb38df9b56e59dd1e7d7a96782f54235ea6c5c`。核算净新增时可将 `SeedGaussianReal` 整个扣除。
* 同库有更一般的 [gaussian_reciprocal_integral](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/ErrorFunctions/Integrals/GaussianAndCauchy.lean#L491-L493)，两个复参数均非零且辐角绝对值小于 $\pi/4$。取 $n,\sqrt z/2$ 即得本题开半平面的等式。其证明经互补误差函数的尾积分，引入额外的特殊函数依赖。[ReciprocalLaplace](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/ErrorFunctions/Integrals/ReciprocalLaplace.lean#L216-L219) 的被积函数也含互补误差函数。两份均未移植。
* 另核过 [lean-DLMF 的 Schläfli 积分](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/Bessel/KIntegralRep.lean#L509-L511) 及 TauCeti `e0c9948c` 的 [复半整数阶公式](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/SpecialFunctions/Bessel/K/Basic.lean#L250-L251) 和 [正轴定义的半整数阶公式](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/SpecialFunctions/Bessel/PositiveAxisK.lean#L347-L348)。沿此路需把 $t=n^2x^2$、$w=n\sqrt z$ 代入 $|\operatorname{Im}w|<\operatorname{Re}w$ 的积分式，再处理 $-1/2$ 阶与 $1/2$ 阶的对应、函数定义和复幂。现有实核证明已绕过这些依赖。
* lean-DLMF 用 Lean 4.36.0 和 Mathlib `fc4f59e5`。TauCeti 用 Lean 4.37.0-rc1 和 Mathlib `9a422c5b`。本单元锁定 Lean 4.37.0-rc1 和 Mathlib `31ce06ea`。相关库均用 Apache-2.0。源码保留在本单元，不依赖解压后的外部工程。

## 核验状态

对 $n\in\{1/2,1,5/2,4\}$、$z\in\{1/4,1,4,1/4+i,1-3i,4+8i\}$ 在 $[0,10/n]$ 上做 32768 等分的复值 Simpson 求积，取原点右极限为零。24 组与主支公式的最大绝对误差约 $2.3\times10^{-16}$。这只核对归一化和复分支。两模块的 [Lean 类型和传递公理](verification/Optical.log#L212) 已核验。本项不构成完整种子或 Atlas #61 的证明，未运行整题 Comparator。
