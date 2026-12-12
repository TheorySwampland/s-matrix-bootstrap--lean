# 移位幂与 Legendre 多项式的矩

[SeedMoment.lean](../output/Froissart/SeedMoment.lean) 使用锁版 Atlas 的 `legendre` 和 [Rate.pair](../output/Froissart/RatePair.lean)，命名空间为 `Froissart.SeedMoment`。已编译，见[类型和公理](verification/Seed.log#L1041)。

## 与原稿的对应

[延迟种子原稿](../input/manuscript/work/delayed-seed.md#positive-measure-for-the-trajectory) 第 146–156 行用球 Bessel 加法公式证明 sinc 投影非负。设 $z=\cos\theta$，$u=(1-z)/2$。本稿给出逐项投影所需的无条件实数矩

$$
M_{n,k}=\frac12\int_{-1}^1 u^k P_n(z)\,dz.
$$

* `moment_zero` 在 $k<n$ 时给出 $M_{n,k}=0$。
* `moment_add` 对任意 $n,m\in\mathbb N$ 给出
  $M_{n,n+m}=(-1)^n((n+m)!)^2/(m!(2n+m+1)!)$。

采用半积分约定，展开系数需另乘 $2n+1$。例如 $M_{0,0}=1$，$M_{1,1}=-1/6$。相邻的 [SeedSinc](../output/Froissart/SeedSinc.lean) 中 `pair_jet` 和 `hasSum_moment` 使用以上定义和两条结论。[SeedSquare](SEED-SQUARE.md) 负责实级数平方。此处只计算矩，不导出振幅的解析性或全偏波幺正性。

## 推导

`moment_zero` 对实多项式 $((1-X)/2)^k$ 使用 [Froissart.integral_mul_legendre_zero](../output/Froissart/Orthogonal.lean)，只需其次数不超过 $k$。这也是 [EllipseBound](../output/Froissart/EllipseBound.lean) 所用复多项式正交的实数版本。[EllipseContinuation](../output/Froissart/EllipseContinuation.lean) 对实轴使用同一个 `legendre_recurrence`，本稿无需复延拓。

`moment_spin_zero` 把 $z$ 换成 $u$，得到 $M_{0,k}=1/(k+1)$。`project` 对 $z=1-2u$ 应用 Bonnet 三项递推，

$$
(n+2)M_{n+2,k}=(2n+3)(M_{n+1,k}-2M_{n+1,k+1})-(n+1)M_{n,k}.
$$

`advance` 和 `moment_recurrences` 对 $n$ 同时归纳

$$
\begin{aligned}
(n+k+2)M_{n+1,k}&=(n-k)M_{n,k},\\
(k+1-n)(n+k+2)M_{n,k+1}&=(k+1)^2 M_{n,k}.
\end{aligned}
$$

第一行取指数 $k,k+1$，再联立第二行与三项递推。只消去严格为正的 $n+2$ 和 $n+k+2$，保留对角线上的退化系数。最后把第一行用于 $k=n+m+1$，以 $M_{n,m+1+n}$ 算出 $M_{n+1,(n+1)+m}$。阶乘递推即得闭式。

## 复用和查重

* [TauCeti e0c9948c](UPSTREAM.md) 的 [shiftedLegendre_eval₂_succ_succ](../output/TauCeti/Analysis/SpecialFunctions/Jacobi/Legendre.lean#L118) 在任意环上成立。这里经 [Orthogonal](../output/Froissart/Orthogonal.lean#L46) 取实数和 $u=(1-z)/2$。同一模块的低阶正交经 [Rodrigues 恒等式](../output/TauCeti/RingTheory/Polynomial/ShiftedLegendre/Rodrigues.lean#L70) 和分部积分导出。上游另有 [integral_eval_mul_legP_eq_zero](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/SpecialFunctions/Legendre/Orthogonality.lean#L57)，实多项式次数严格小于 $n$，含额外 Jacobi 权测度依赖。沿用已移植内容和 [Apache-2.0 许可](../output/vendor/TauCeti.LICENSE)。
* 锁版 [Mathlib 31ce06ea](../output/vendor/README.md) 直接提供 `intervalIntegral.integral_comp_sub_left`、`intervalIntegral.inv_mul_integral_comp_div`、`integral_pow` 和多项式次数界，见 [许可](../output/vendor/mathlib.LICENSE)。TauCeti 和 Mathlib 此处的已查模块均没有直接匹配这两个自然数指标的实数闭式。
* [lean-DLMF 6f0bc494 的 Jacobi Mellin 公式](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/OrthogonalPolynomials/Integrals/LaguerreFractional.lean#L513) 是更一般的数学结果。假设 $\alpha,\beta>-1$ 和 $\Re w>0$，取 $\alpha=\beta=0$，$w=k+1$，再除以 $2^{k+1}$，得到 $k!(-k)_n/(k+n+1)!$，与以上两式吻合。[jacobi_moment](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/OrthogonalPolynomials/Integrals/ConvolutionsAndFourier.lean#L165) 用 $(1+z)^k$，另须反射。[私有 lbsq_moment](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/OrthogonalPolynomials/Integrals/HermiteFourier.lean#L82) 取 $z=1-2x^2$ 后对应 $M_{n,k}/2$。同文件第 265 行的 `legendre_bessel_square_integral` 涵盖所有实频率，值域为复数。
* lean-DLMF 用 Lean 4.36.0、Mathlib `fc4f59e5`，采用 [Apache-2.0](../output/vendor/DLMF.LICENSE)。本单元用 4.37.0-rc1。按本机缓存 `.cache/source/lean-DLMF/deps.txt` 静态遍历，单独导入 Mellin 公式的模块已涉及 169 个 DLMF 与 DLMFMathlib 模块及 17 个 TauCeti 入口。还须将复 Jacobi 函数识别成 Atlas 多项式并化简 Gamma 函数与 Pochhammer 符号。依赖图中有其他定理的占位证明，如 `Topics.lean 中的 vietoris_inequality`，仅凭导入图不能判断某个结论是否传递依赖这些占位。本稿未复制或导入这组源码，改用上述已编递推和实数积分。

## 核验边界

本次用独立整数运算把 `advance` 中两条线性组合按五个矩分量逐项代入，检查了 $0\le n,k\le7$。这仅用于核对系数。正式核验需主端排队编译本稿并核对 `moment_zero`、`moment_spin_zero`、`moment_recurrences`、`moment_add` 的类型和传递公理。
