# 指数平方根轨迹的正测度

## 变体与接口

本组候选采用 $a>0$、$W_a(\xi)=\exp(-\sqrt{a-\xi})$ 和 $\gamma_{g,a}(\xi)=g(W_a(\xi)-W_a(0))$，平方根取主支。拟用于 $a=\sqrt{19}$。[SeedLevyBase.lean](../output/Froissart/SeedLevyBase.lean) 只依赖 Mathlib。原点斜率为 $g e^{-\sqrt a}/(2\sqrt a)$。原稿[正测度段](../input/manuscript/work/delayed-seed.md#positive-measure-for-the-trajectory) 和旧 [SeedForward](../output/Froissart/SeedForward.lean) 的分式轨迹斜率为 $g/(4a)$。使用变体时，应同步替换前向系数、截距和各处依赖该斜率的估计。

[SeedLevyMeasure.lean](../output/Froissart/SeedLevyMeasure.lean) 的 `Froissart.SeedLevy.μ a n` 在 $n\in\mathbb N,\ n\ge1$ 时使用共同推前 $r(x)=1/(4x^2)$，基空间是 $x>0$，输入密度是

$$
f_{a,n}(x)=\frac{2n}{\sqrt\pi}\exp(-n^2x^2-a r(x)).
$$

$0\le r e^{-ar}\le 1/a$ 和 Gaussian 尾给出可积性与有限一阶矩。`ae_pos` 把支撑放在开正半轴。若 $1\le n\le m$，由 $e^{-m^2x^2}\le e^{-n^2x^2}$ 得 $\mu_m\le(m/n)\mu_n$。`measure_add_le` 特化为 $\mu_{n+j}\le(1+j/n)\mu_n$。这些比较不依赖 Laplace 变换的唯一性。索引零的幂应由零点单位原子表示，此文件的显式密度只用于正索引。

## 变换与精确矩

[SeedLevyTransform.lean](../output/Froissart/SeedLevyTransform.lean) 调用 [SeedGaussian](../output/Froissart/SeedGaussian.lean) 的复参数积分。取 $z=a-\xi$，当 $\operatorname{Re}\xi<a$ 时，

$$
\int e^{\xi r}\mu_n(dr)
=\frac{2n}{\sqrt\pi}\int_{0}^{\infty}e^{-n^2x^2-z/(4x^2)}\,dx
=e^{-n\sqrt{a-\xi}}=W_a(\xi)^n .
$$

`laplace_integrable` 与 `laplace` 对同一积分分别给出实际可积性和取值。`total` 给出总质量 $e^{-n\sqrt a}$。`representation` 将 $\gamma_{g,a}$ 写成 $g\mu_1$ 对 $e^{\xi r}-1$ 的积分，前提为 $g\ge0$。`scaled_power` 为 $(gW_a)^n$ 给出正测度 $g^n\mu_n$。每一幂的测度由显式变换直接给出，未另证测度卷积恒等式。

[SeedLevyDerivative.lean](../output/Froissart/SeedLevyDerivative.lean) 观察到乘 $e^{tr}$ 后的密度恰为 $f_{a-t,n}$。对 $\operatorname{Re}\xi<a/2$，导数核用 $r e^{ar/2}$ 控制。其可积性来自参数 $a/2$ 的一阶矩。`first_moment_eq` 用积分下求导和 `W_pow_deriv` 给出

$$
\int r\,\mu_n(dr)=\frac{n}{2\sqrt a}\exp(-n\sqrt a).
$$

## 角度与正性

[SeedLevy.lean](../output/Froissart/SeedLevy.lean) 接 [SeedMixture](../output/Froissart/SeedMixture.lean)。记 $w=2k\sqrt{(1-z)/2}$。当 $w\ne0$ 时，

$$
D_n(k,z)=2\int r\,\operatorname{sinc}(wr)\mu_n(dr)
=\frac{W_a(iw)^n-W_a(-iw)^n}{iw}.
$$

`jump` 对所有实 $k,z$ 给出交叉相乘式。`D_eq` 用 $k>0,z<1$ 给出商式。`D_zero_frequency`、`continuous_extended` 和 `quotient_limit` 处理零频及前向单侧极限，取值 $M_n=2\int r\,\mu_n(dr)=n e^{-n\sqrt a}/\sqrt a$。`mass a n` 表示 $M_n$，有别于 `total` 的测度总质量。`posLimit`、`pair_eq`、`pair_nonneg` 分别给出正 Legendre 有限和闭包、各波积分平方和非负性。`posLimit_sub` 给出 $(m/n)D_n-D_m$ 的正闭包和界 $(m/n)M_n-M_m$。`posLimit_linear` 使用共同线性界 $nM_1$。`trajectory_jump` 与 `trajectory_posLimit` 对应一次幂的带 $g$ 差商。

## 复用与核验

* 本机共享源码索引包含稳定过程及次级化方面的条目，经本地已取源码筛选，未见直接覆盖这组参数、复右半平面和角系数序的现成定理。直接使用固定 Mathlib 的 [Gaussian 可积性](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean#L115-L121)、[密度序](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Measure/WithDensity.lean#L101-L105) 和[局部受控求导](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Calculus/ParametricIntegral.lean#L569-L574)。
* `radius_mul_sinc` 取自 [TauCeti 的 mul_sinc](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/SpecialFunctions/Trigonometric/Sinc.lean#L63-L66)，改为私有名称，移除全局化简标签。源码头部与 [Apache-2.0 许可](../output/vendor/TauCeti.LICENSE) 俱在。原文件 SHA-256 为 `26dade03f05566b1d8f828ef8c3b2984968a3e1cde19869a5a8e8d5280e2e02a`。
* 本批五份源码按 Base、Measure、SeedGaussian、Transform、Derivative、SeedLevy 顺序接续。[类型、实部域、端点和传递公理](verification/Optical.log#L323)已经核验。对全题所需种子其余性质没有在此作结论。
