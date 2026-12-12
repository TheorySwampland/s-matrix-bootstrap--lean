# 物理双谱核的快度换元

[KernelPhysical.lean](../output/Froissart/KernelPhysical.lean) 有 303 行和 16 个公开定理，命名空间为 `Froissart.Kernel`。2026-12-12 05:16:48 UTC，主端[统一增量编译通过](verification/Build.tsv#L101)，含排队 2.29 秒，退出码 0，带有旧名和简写警告。此处报告单模块编译结果。

## 结论

设 $x>4$，$z\ge0$，$y=4e^z$，$q=\operatorname{ratio}(x)$，$\ell=\operatorname{delay}(x)$，$R=z+\operatorname{offset}(x,z)-\ell$，$d=R-u-v$。用 $T_x(u)=\tfrac{x-4}2[\cosh(\ell+u)-1]$ 表示 `transfer x u`。对任意 $a:\mathbb R^2\to\mathbb R$，`physical hx hz a` 的声明为

$$
\begin{aligned}
&\operatorname{projectionFactor}(x)\,
  \operatorname{integratePair}(x,a,4e^z) \\
&\quad=\frac1{2\pi}\sqrt{\frac{x-4}{x}}
\int_{(0,\infty)^2} k(d)\,\mathcal R(q,u,v,d)
   \,a(T_x(u),T_x(v))\,du\,dv .
\end{aligned}
$$

左端使用 [Projection.lean](../output/Froissart/Projection.lean) 的原始 `spectrum.prod spectrum`，右端使用 [KernelBound.lean](../output/Froissart/KernelBound.lean) 的 `ray.prod ray`。两个积分都采用 Mathlib 的 Bochner 约定。这里允许不可积的有符号函数。要推出原双谱核乘 $a$ 的绝对可积性，另用 `(physical_integrable_iff hx hz a).mpr`，前提是已经证明右端被积函数在两条正半轴的乘积测度下可积。两条结论均无 $x$ 的上界，也无需 $a$ 分离成单变量乘积。

## 原稿映射

[full-kernel-norm.md 的 Exact rapidity coordinate](../input/manuscript/work/full-kernel-norm.md#exact-rapidity-coordinate) 与 [weighted-regularity.md 的 Exact normalized kernel](../input/manuscript/work/weighted-regularity.md#exact-normalized-kernel) 在此相接。后者的输出快度增量等于 $z+\operatorname{offset}(x,z)$。指数和对数权保留在 $a$ 中，本模块的 $k(d)=e^{-d}/\sqrt{1-e^{-d}}$ 对应原稿的 $k_0$。

令 $r_1=\ell+u$，$r_2=\ell+v$，$r=r_1+r_2+d$，$c=(x-4)/2$。由 `angle_transfer`、`radial_transfer` 与双曲加法公式，两个 Landau 根分别为 $c[\cosh(r_1\pm r_2)-1]$。`edge_transfer` 和 [edge_lt_iff](../output/Froissart/KernelPhysical.lean#L62) 把严格的物理支撑条件化为 $d>0$，这里允许 $u=0$ 或 $v=0$。当 $d\le0$ 时，`mandelstam` 的指示分支给出零，[KernelTail.k_zero](../output/Froissart/KernelTail.lean) 同时给出右端为零，故端点无需另作几乎处处的约定。

在 $d>0$ 上写 $A=e^{-2r_1}$，$B=e^{-2r_2}$，$E=e^{-d}$，$D=(1-ABE)(1-AE)(1-BE)$。设 $S=ce^r/2>0$。`cosh_gap`、`root_product`、`landau_scale` 与 `jac_scale` 分别化出

$$
\begin{aligned}
\sqrt{(y-t_+)(y-t_-)} &= S\sqrt{1-E}\sqrt D,\\
T'_x(u)T'_x(v) &= S\frac c2 E(1-A)(1-B).
\end{aligned}
$$

`rapidity_density` 中只约去 $S$。由 [KernelCoordinate.lean](../output/Froissart/KernelCoordinate.lean) 的 `exp_neg_delay` 和本模块的 [coord_transfer](../output/Froissart/KernelPhysical.lean#L70)，$A,B$ 与 [KernelShape.lean](../output/Froissart/KernelShape.lean) 的 `coord` 相符。于是 [physical_density](../output/Froissart/KernelPhysical.lean#L149) 给出雅可比乘原核等于 $(x-4)k(d)\mathcal R(q,u,v,d)/4$。`projection_scale` 把该系数与原投影因子相乘得到上式。

## 换元与复用

`transfer_strictMonoOn` 在闭半轴上给出严格单调性，`transfer_zero` 给出阈值。给定 $t>4$，取 $z=\log(t/4)$，由 `offset_nonneg` 与 `transfer_offset` 得到正原像 $z+\operatorname{offset}(x,z)$。`transfer_image` 因此覆盖完整的开谱线。乘积映射的导数为对角块，`hasDerivAt_transfer`、`pair_deriv`、`pair_abs_det` 得到其行列式绝对值为 $T'_x(u)T'_x(v)$。[transfer_integral](../output/Froissart/KernelPhysical.lean#L228) 与 [transfer_integrable_iff](../output/Froissart/KernelPhysical.lean#L241) 直接对二维乘积使用换元定理，未作 Fubini 交换。

查重沿用 [上游筛查](UPSTREAM.md#移动边界与卷积)，补查了本机 OpenAI math 与 GDM PaperLib 源码、TauCeti 和 lean-DLMF。未发现同一双谱核和快度映射的现成定理。[lean-DLMF 的三角域换元](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/OrthogonalPolynomials/Multivariate.lean#L267-L325) 使用 $[0,1]^2$ 内的非对角映射 $(x,u)\mapsto(x,xu)$，只核对其通用定理入口。本稿未复制该源码。

本单元锁定 Lean 4.37.0-rc1、Mathlib `31ce06ea`，直接调用 Apache-2.0 的 [HasFDerivAt.prodMap](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Calculus/FDeriv/Prod.lean#L320-L322)、[LinearMap.det_prodMap](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/LinearAlgebra/Determinant.lean#L372-L378)、[ContinuousLinearMap.det_toSpanSingleton](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/Algebra/Module/Determinant.lean#L39-L40) 及 [Jacobian 的可积性等价与积分换元](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Function/Jacobian.lean#L1196-L1226)。后两条换元命题要求可测定义域、逐点相对微分及单射。取测度为两份实 Lebesgue 测度之积，沿用已有 Haar 测度实例。没有引入新库。

## 核验与缺口

* [Rapidity.log](verification/Rapidity.log#L176-L208) 已记录坐标引理的类型与传递公理。[同一记录](verification/Rapidity.log#L44) 中的 `ray_pair`、`clip_eq` 以及 [Scalar.log](verification/Scalar.log#L386) 中的 `k_zero` 均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。以上已有记录未覆盖新增模块。
* 以 92 位十进制运算独立抽查 $x\in\{4+10^{-24},5,16,17.5,36,104,10^6\}$，$u\in\{0,0.13,3\}$，$v\in\{0,0.77,5\}$，$z\in\{0,1,4,7,9,12,60,64,90\}$。从原角变量求根及从 $d$ 求出的支撑判定在 567 组上相同。将两侧乘 $\pi$ 后，328 个非零点的最大相对误差小于 $2\cdot10^{-75}$。抽查仅用于辨认尺度、支撑与投影常数的差错。
* [独立导入记录](verification/Kernel.log#L885) 已核查 `edge_lt_iff`、`physical_density`、`transfer_integral`、`transfer_integrable_iff`、[physical_integrable_iff](../output/Froissart/KernelPhysical.lean#L272) 和 [physical](../output/Froissart/KernelPhysical.lean#L294) 的实际类型与传递公理。实际输入的归一化、有界性和 $x=4$ 的连续延拓已在 [半条带](PROFILE.md) 中合成。该换元结果没有单独给出整题存在性证明，未运行整题 Comparator。
