# 显式光学分量

[SeedWitness](../output/Froissart/SeedWitness.lean) 使用同一个概率分布、三个根号与对数的同一组岸标、同一个振幅和光学截面归一化。这里的 $A$ 仅表示光学项。满足 Atlas 非线性酉性的最终振幅已加上背景并施行[耦合修正](REDUCTION.md)。

## 构造

设 $a=\sqrt{19}$，$g=10^{-6}$。取 $U_1,U_2$ 在 $[0,1]$ 上独立均匀，$\lambda=1+(U_1+U_2)/2$。其分布为 $\nu$，均值 $3/2$。对任意一组通道 $v,x,y$，设 $q^2=v$，取

$$
\begin{aligned}
L(z)&=2\log\frac{\sqrt{21-z}+\sqrt{20-z}}{2},&
H_v&=L(x)+L(y)-L(v),\\
\beta(v)&=\left(\frac{2a}{a+\sqrt{19-v}}\right)^{16},&
W(\xi)&=\exp(-\sqrt{a-\xi}),\\
\gamma(\xi)&=g(W(\xi)-W(0)),&
d&=\frac{g e^{-\sqrt a}}{2\sqrt a}.
\end{aligned}
$$

对于实轴割线的两条岸，公式中的平方根取相应的闭侧延拓。[双层根](../output/Froissart/SeedSheet.lean) 通过 $S=\sqrt{(a+\sqrt{19-v})/2}$ 选取内根 $R_\pm=S\mp q/(2S)$。已证 $R_\pm^2=a\mp q$、$R_+R_-=\sqrt{19-v}$、$\Re R_\pm\ge0$、$\Re S\ge1$。因此 $|\gamma(\pm q)|\le2g$。取 $t$ 非正时 $q=i\sqrt{-t}$，两者与主支的指数平方根一致。$q$ 换号只交换两支。

$$
F_v=-\beta(v)H_v e^{H_v/2}
 \int\frac{\exp(\lambda H_v\gamma(q)/2)-\exp(\lambda H_v\gamma(-q)/2)}{q}\,d\nu(\lambda).
$$

[整函数表示](SEED-ENTIRE.md) 中的归一化奇部在 $q=0$ 处有确定的值。由此定义 [SeedTrajectory.primitive](../output/Froissart/SeedTrajectory.lean)、[SeedTrajectory.integral](../output/Froissart/SeedPrimitive.lean) 和 [SeedOptical.piece](../output/Froissart/SeedOptical.lean)，无须另设穿孔点上的值。三项 $F_t+F_u+F_s$ 组成光学振幅，$u=4-s-t$。

## 已验对应

| 结论 | 源码与范围 |
| --- | --- |
| [SeedWitness.analytic](../output/Froissart/SeedWitness.lean) | 给出全域 $2-1/32$ 次增长，两种交换、反射和所有标签的边值。未对除以对数的实轴界作全域推广 |
| [SeedWitness.delayed](../output/Froissart/SeedWitness.lean) | 三条割线延迟到 19 的域上，振幅本身为全纯函数 |
| [SeedWitness.positive_limit](../output/Froissart/SeedWitness.lean) | 同一振幅的普通光学极限与严格正性 |
| [SeedWitness.physical_split](../output/Froissart/SeedWitness.lean) | 物理实段上等于直接项的对称和加已验的[交叉项](SEED-ELLIPSE.md)，包含前向和后向端点 |
| [SeedWitness.exists_of_direct](../output/Froissart/SeedWitness.lean) | 这个归约保留下节的两个输入。存在结论与锁定题面逐字相同 |

$H_0=h_0-i\pi$ 时本变体有 $F_0=-\frac32 d e^{H_0/2}H_0^2$。[SeedOptical.forward_error](../output/Froissart/SeedOpticalLimit.lean) 处理与原稿多出的 $\pi^2$ 项之间的差。其他两个转移的 $H$ 有界，并由[全域估计](../output/Froissart/SeedGrowth.lean)给出振幅的常数界。[双根对数](SEED-LOG.md)给出 $h_0-2\log s\to-L(0)$，所以

$$
\lim_{s\to\infty}\frac{\sigma_{F_t+F_u+F_s}(s)}{\log^2s}
=32\pi d\frac32\,\frac{2}{\sqrt{21}+\sqrt{20}}>0.
$$

[原稿](../input/manuscript/work/delayed-seed.md) 使用不同的对数窗、轨迹、正割项、平滑平均和能量分离，见[分界](SEED.md)。上述常数只用于变体施加共同正缩放之前。

## 已满足的两个输入

[SeedHigh](../output/Froissart/SeedHigh.lean#L91) 和 [SeedTransfer](../output/Froissart/SeedTransfer.lean#L61) 分别给出以下两项。[最终定理](../output/Froissart/Solution.lean) 将两者代入同一个条件归约。

* 存在 $M\ge0$ 使直接项的对称和在 $s>e^{16}+100$ 及每个偶数 $n$ 的偏波 $d_n(s)$ 满足 $0\le\Im d_n(s)\le M$ 和 $|\Re d_n(s)|\le100\Im d_n(s)$。这个内部能量范围由[紧区与交叉项估计](SEED-ELLIPSE.md)补全。$h-8$ 的 Legendre 正性只需比较 $8$ 与角度展开中心处的 $\Re L_+(s)$。后向端点 $h$ 的极限为 $L(0)<8$，全区强行要求 $h\ge8$ 将不成立。
* 存在 $F$ 属于半条带 $1/8$-Hölder 空间，其带权读出等于同一振幅的转移跳跃。$4<x\le35/2$，$y>4$，包括任意高的转移能量，见[精确输入](COMPONENT.md)。

## English summary

The optical component is a symmetric sum of three averaged exponential divided differences. Its analytic continuation uses the half-sum of the two inner square roots, which stays in the half-plane with real part at least one. The sum is holomorphic on the delayed domain, has compatible traces on all closed bank pieces, satisfies the global polynomial bound, and has a positive ordinary Froissart coefficient. The subsequent construction supplies a uniform sector estimate for the direct angular pair and a weighted transfer profile of the same trace. The positive limit here is for the optical component before the common scaling and unitarity correction.
