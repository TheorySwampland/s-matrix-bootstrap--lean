# 延迟背景的全能区比较

2026-12-12 UTC。`output/Froissart/SeedReserve.lean` 初稿有 189 行，公开 6 个定理。命名空间为 `Froissart.Background`，唯一的本单元依赖是 `Froissart.BackgroundWave`。以下记录区分显式背景的无条件下界和其余光学项的条件比较定理。

## 背景下界

设 $G=$ `productTrace`，即 [BoundarySeed.lean](../output/Froissart/BoundarySeed.lean) 中阈值 $17$ 的三个平方根乘积之和。记 $g_n(s)=\operatorname{partialWave}(G,n,s)$，$s_0=35/2$，并取

$$
\alpha_s=\operatorname{arcosh}\left(1+\frac{2(171/10)}{s-4}\right),
\qquad X_n(s)=e^{-n\alpha_s}.
$$

`uniform_reserve` 对同一个 $G$ 给出

$$
\exists c>0,\quad \forall s\ge s_0,\quad \forall n\in2\mathbb N,\qquad
\frac{c}{s^2}X_n(s)\le\operatorname{Im}g_n(s).
$$

**S 波。** `sWave_uniform` 使用原题的[物理积分](../input/atlas/Definition.lean#L73-L75)，保留整个 $[4-s,0]$ 上的非负性。在其中的 $[-1,0]$ 上，由 `realProfile_tenth` 和 $\sqrt{s-17}\ge1/2$，

$$
\begin{aligned}
f(t)&=(\sqrt{17}+\sqrt{17-t})^{-1}\ge1/10,\\
\operatorname{Im}G(s,t)&=\frac{\sqrt{s-17}}s(f(t)+f(4-s-t))\ge\frac1{20s}.
\end{aligned}
$$

该区间长度为 $1$，原投影分母为 $2\sqrt{s(s-4)}\le2s$。所以 $\operatorname{Im}g_0(s)\ge1/(40s^2)$。此步无需把有减除项的反演公式用于零次。

**其余偶波。** `higherReserve_uniform` 沿用 `Background.higherWave_lower` 在 $[17.01,17.02]$ 上的正反演积分。对 $s\ge s_0$ 有 $\alpha_s\le\alpha_{s_0}$，$\operatorname{projectionFactor}(s)\ge2/(\pi s)$，$\sqrt{s-17}\ge1/2$。把三条不等式逐项代入 `higherReserve`，得到 $\operatorname{higherReserve}(s)\ge c_1/s^2$，其中 `stripConstant` 化简为

$$
c_1=\frac{\operatorname{arcosh}(1001/1000)e^{-\alpha_{s_0}}}{18000\pi}>0.
$$

`reserve_lower` 已将 $n=0$ 和 $n\ge2$ 的结论合并为逐点最小值。这里取 $c=\min(1/40,c_1)$，无需对能量再取有限上界或对偏波截断。

## 光学项接口

令 $B$ 为光学部分的同一侧值族，$z_n(s)=\operatorname{partialWave}(B,n,s)$。`Comparison.of_exponential` 取 $Y\ge35/2$、$M\ge0$ 并要求下表条件对每个偶数 $n$ 成立。

| 能量范围 | 所需条件 |
| --- | --- |
| $(4,17]$ 与 $(17,35/2]$ | 分别给出 $\operatorname{Im}z_n(s)=0$ |
| $[35/2,Y]$ | $\lvert z_n(s)\rvert\le L X_n(s)$ |
| $(Y,\infty)$ | 有 $z_n(s)=d+w$，$0\le\operatorname{Im}d\le M$，$\lvert \operatorname{Re}d\rvert\le C\operatorname{Im}d$，$\lvert w\rvert\le R X_n(s)/s^2$ |

取

$$
K=\frac{\max(|L|Y^2,|R|)}{c},\qquad
D=2M(1+C^2),\qquad E=2K^2.
$$

紧区间上有 $|z_n|\le K\operatorname{Im}g_n$，故可在 `split_sector` 中暂取直接波为零，余项为 $z_n$，并利用 $0\le\operatorname{Im}g_n\le1$ 得到一阶比较与平方比较。高能段直接以同一 $K$ 得到 $\lvert w\rvert\le K\operatorname{Im}g_n$。用 `Comparison.of_split` 合成后即有 `∃ K D E, Comparison B K D E`，包括所有 $s>17$ 的一阶下界及所有 $s>35/2$ 的平方界。特别地，任取 $\kappa>K$ 即可继续使用 `Comparison.assemble`，但该定理还要求同一光学振幅的解析与交叉条件及其正向极限。

## 原稿与依赖

对应 [种子有限能比较](../input/manuscript/work/seed-finite-energy.md#background-coefficient-and-margin) 及 [高能交叉完成](../input/manuscript/work/delayed-seed.md#crossing-completion-above-a-fixed-energy)。原稿对数窗从 $18$ 起、背景阈值取 $17$。本接口配合把光学部分最近的阈值推迟至 $19$ 的方案，要求其角变量在 $17.1$ 处已有所列界，并要求光学项到 $17.5$ 仍为实。它没有从原稿旧窗直接推出这些条件。`Y` 可以由实际高能直接项的扇区估计决定，接口未将其固定为 $144/7$。

查重沿用 [上游记录](UPSTREAM.md) 和 [背景说明](BOUNDARY.md#延迟背景)。本地再次查阅 TauCeti、lean-DLMF 和 GDM PaperLib 中的 Legendre、球谐及正交多项式入口，未定位适配本题物理投影及阈值的背景比较定理。直接复用 `BackgroundWave` 的固定谱带反演、全波上界和扇区代数。数学库锁定 Lean 4.37.0-rc1、Mathlib `31ce06ea`，直接调用 Apache-2.0 的 [区间积分单调性与限制](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L1408-L1439)、[虚部与积分](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L902-L904) 及 [反双曲余弦单调性](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Arcosh.lean#L109-L116)。未复制其他工程代码或变动依赖。

## 核验与缺口

[背景吸收公式](verification/Compact.log#L500) 与 [Q 函数带下界](verification/Core.log#L772-L778) 已有传递公理输出，均只列 `propext`、`Classical.choice`、`Quot.sound`。[新记录](verification/Seed.log#L403)已另核 `sWave_uniform`、`higherReserve_uniform`、`uniform_reserve` 和 `Comparison.of_exponential` 的实际类型与传递公理。

独立抽查 $s=j/2$，$35\le j\le100$，以及 $s=10^j$，$2\le j\le15$。原积分中取 $u=\sqrt{17}$、$v=\sqrt{s+13}$，单份实轮廓的积分为 $2[v-u-u\log((u+v)/(2u))]$。反射项给出相同积分，正好消去投影分母中的 $2$。这 80 个能点中，解析 S 波和 `higherReserve` 均超过相应下界。该检查只能用于核对尺度。光学项的实性、紧区间椭圆界、高能扇区及交叉余项估计均须由实际构造补齐。
