# 直接项的实轴积分和全偏波界

2026-12-12 UTC。命名空间为 `Froissart.SeedL1`。`SeedL1Real.lean` 与 `SeedL1.lean` 初稿共 311 行。两模块皆已编译，`wave_pair_le` 的实际类型见[核验记录](verification/Completion.log#L985)。

## 输入和出处

对应[延迟种子原稿](../input/manuscript/work/delayed-seed.md#uniform-partial-wave-bound)第 244–277 行。以下只用实轴物理段，光学项的具体表达式、支撑和轨迹衰减均留给点态估计。令 $s\ge19$，$L=\log s$，$y=-t$，$f:\mathbb C\to\mathbb C$ 在 $[4-s,0]$ 连续。结构 `Bounds f s C` 要求 $C\ge0$ 和下表所列三个界。

| 字段 | 区间 | $\lvert f(-y)\rvert$ 的上界 |
| --- | --- | --- |
| `small` | $0\le y\le1$ | $CsL^2$ |
| `middle` | $0<y\le1$ | $Cs/(L(\sqrt y)^3)$ |
| `large` | $1\le y\le s-4$ | $Cs/y^2$ |

`Bounds.of_physical` 接受直接按 $t$ 表达的输入。`Bounds.of_envelope` 把原稿在 $[0,1]$ 上的单一上界 $CsL^2/(1+\sqrt yL)^3$ 转成前两个条件。

## 质量估计

`integral_three` 独立处理实函数 $g$，把 $Cs$ 换成任意 $A\ge0$，$s-4$ 换成任意 $U\ge1$，同时允许任意 $L\ge1$。在 $a=L^{-2}$ 和 $1$ 处分段。有

$$
\int_0^a AL^2\,dy=A,\qquad
\int_a^1\frac{A}{L(\sqrt y)^3}\,dy=2A(1-1/L),\qquad
\int_1^U\frac{A}{y^2}\,dy=A(1-1/U).
$$

后两段用 $-2A/(L\sqrt y)$ 与 $-A/y$ 的导数和微积分基本定理。零点只用第一段的常数控制。`Bounds.integral_le` 用 $e<3$ 推出 $L\ge1$，再反射积分得到 $\int_{4-s}^0|f(t)|\,dt\le4Cs$。

## 归一化和反射

`wave_transfer` 将 [SeedEllipse.wave_bankSlice](../output/Froissart/SeedEllipseCore.lean#L45) 的一般函数恒等式应用于只取第二坐标的函数。此步没有赋予 $f$ 任何振幅或岸值假设。`norm_wave_le_integral` 沿用 [ScalarCompletion](../output/Froissart/ScalarCompletion.lean#L266) 的物理段比较，用 [abs_legendre_le_one](../output/Froissart/Orthogonal.lean#L41) 及 $s\le2\sqrt{s(s-4)}$，对 $s\ge8$ 得 $|\mathrm{wave}(f,n,s)|\le\int|f|/s$。`Bounds.wave_le` 因而对所有 $n\ge0$ 给出 $4C$。

`symmetric_row` 将 [Rate.symmetric_row](../output/Froissart/RateFilter.lean#L416) 的实值证明改为复值，并沿用 [legendre_neg](../output/Froissart/Neumann.lean#L27)。`wave_pair` 在 $s\ge4$ 和偶数 $n$ 时给出

$$
\mathrm{wave}\big(t\mapsto f(t)+f(4-s-t),n,s\big)=2\,\mathrm{wave}(f,n,s).
$$

`Bounds.wave_pair_le` 给出 $8C$。`Bounds.wave_pair_sector` 再接受单项的非负虚部和扇形界，将同一扇形系数和虚部上界 $8C$ 同时传给实际和项。整个步骤不替代扇形、点态界或同一振幅物理分解的证明。

## 查重

已核本单元归一化、反射、角段正交及上游实积分入口。[lean-DLMF 6f0bc494](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/Legendre/SimplePole/CoefficientVariation.lean#L373-L405) 的私有逆线性权重估计也含 $y^{-3/2}$ 分段，使用不同的权与参数。这里直接用锁版 Mathlib 的 `Real.hasDerivAt_sqrt`、`intervalIntegral.integral_eq_sub_of_hasDerivAt`、`intervalIntegral.integral_mono_on` 和 `intervalIntegral.integral_comp_neg`。无需追加上游复制件或导入大包。[Mathlib 31ce06ea](../output/vendor/README.md) 与 [TauCeti 的 Legendre 依赖](UPSTREAM.md) 均采用 Apache-2.0。新增定理的传递公理均为标准三项。
