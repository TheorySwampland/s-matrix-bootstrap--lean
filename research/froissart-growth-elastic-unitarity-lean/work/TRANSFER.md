# 光学项在无界半条带上的真实跳跃

[SeedWitness.profile](../output/Froissart/SeedTransfer.lean#L61) 无前提给出一个去权函数。它定义于 $x\in[4,35/2]$ 与 $z\in[0,\infty)$，在两方向上有界且为 $1/8$ 阶 Hölder。取 $y=4e^z$。对任意 $4<x\le35/2$、$y>4$，乘回 [Profile.weight](../output/Froissart/State.lean#L75) 后的值等于同一岸值函数的

$$
\frac{B_{(+,+,-)}(x,y)-B_{(+,-,-)}(x,y)}{2i}.
$$

实际等式与定义的上侧、下侧次序见 [transferJump](../output/Froissart/Projection.lean#L376) 和 [tJump](../output/Froissart/BoundaryPair.lean#L271)。延伸到 $x=4$ 或 $y=4$ 并未借助除以阈值速度的极限。

## 两个距离

[SeedTransferLog](SEED-TRANSFER-LOG.md) 处理参数半条带上的距离 $\delta=d(x,x')+d(z,z')$。设 $v$ 是 $x,y,4-x-y$ 的任一坐标，$b$ 为相应岸标。用[显式光学项](OPTICAL.md)的三元参数 $P=(S_b(v),v,H)$，$W_v=(1+|v|)^2$。在 $\delta\le1$ 时，[tag_dist](../output/Froissart/SeedTransferTag.lean#L74) 给出

$$
d(P,P')\le480 W_v\sqrt\delta.
$$

这条估计可交换两个基点。$s$ 通道直接使用 $d(x,x')$。其余两通道有 $y\le|v|$，足以吸收移动坐标的线性增长。对数差须另用双根模长的下界处理，因为 $v$ 也可取始终有界的 $x$。

## 吸收增长

取 $a_0=2001/2000$，记光学核为 $K(P)$。[球上估计](SEED-NEIGHBORHOOD.md) 中 $C$ 同时控制中心范数和相对中心的差。只要 $\Re H\le2\log y+10$、$|H|\le3\log y+24$，即有

$$
|K(P)|\le\frac{C y^{a_0}}{W_v},\qquad
|K(P')-K(P)|\le\frac{C y^{a_0}}{W_v}d(P',P)
\quad\text{if }d(P',P)<1/4.
$$

[SeedTransferScale](../output/Froissart/SeedTransferScale.lean) 控制去权时分母的改变。若 $d(z,z')\le1/2$，则 $|(y'/y)^{a_0}-1|\le4d(z,z')$。对 $J=K(P)/y^{a_0}$，分以下三种情况。

* 在上述两个近距离条件下，先在同一分母下比较分子，得 $480C\sqrt\delta$。改变分母另加至多 $4C\sqrt\delta$。
* 若 $d(P',P)\ge1/4$，同一个位移估计给出 $1/W_v\le1920\sqrt\delta$。交换两个基点再用一次，故两个端点范数之和至多为 $3840C\sqrt\delta$。
* 若 $d(z,z')\ge1/2$，两个范数的和至多 $2C$，由 $\delta\ge1/2$ 直接吸收。

[SeedTransferFit.row_dist](../output/Froissart/SeedTransferFit.lean) 使用常数 $4000C$。结合全域有界性，[fits_of_half](../output/Froissart/SeedJump.lean#L49) 降阶到所需的指数。在同一权重下先加三个方向，再取两条岸的差并除以 $2i$，最后用 [SeedWeight.identifies](../output/Froissart/SeedWeight.lean#L204) 切换至原模型的变指数权重。传递公理和精确输入见 [Completion.log](verification/Completion.log#L279)。

## English summary

Let $P$ be the complex triple passed to the optical kernel on a fixed bank. The displacement of $P$ is bounded by the square root of the parameter distance times a coordinate-dependent cost. The same cost occurs in the denominator of the uniform neighborhood estimate. If the two triples lie within the Schwarz radius, those factors cancel in the difference bound. Otherwise the norm estimate at each endpoint pays for its own cost. This proves boundedness and a uniform local half-Hölder estimate after removing the fixed power of the energy. The resulting profile restores the actual signed jump of the optical component on the entire half-strip.
