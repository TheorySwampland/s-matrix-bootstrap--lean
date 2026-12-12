# 轨迹参数的固定邻域

`Froissart.SeedNeighborhood` 采用 `SeedTrajectory` 的同一组 $a=\sqrt{19}$、$g=10^{-6}$、$S,U,V$，以及 `SeedOptical.kernel` 中的阻尼因子 $D(s)=(a/s^2)^{16}$。度量取 `Triple` 上的乘积最大值度量。下述常数与唇 $b$、变量 $v,H$、能量 $y$ 和概率测度 $\nu$ 都无关。

## 固定半径下的平方根

`SeedNeighborhood.lean` 允许 $v\in\mathbb C$ 任意，独立扰动 $|s-S_b(v)|,|z-v|\le 1/4$。由 $\operatorname{Re} S_b(v)^2\ge2$ 得 $|S_b(v)|\ge 5/4$，因而 $|s|\ge1$。写 $S=S_b(v)$。若 $p^2=v$，则 `SeedSheet.shift_sq` 和 `Background.root_re` 给出
$$
\left|\frac p{2S}\right|^2
=\frac{|a-\mathrm{root}_{19,b}(v)|}{2}
\le\frac{|a+\mathrm{root}_{19,b}(v)|}{2}
=|S|^2.
$$
由此 $|p|\le 2|S|^2$，$1+|v|\le65|s|^4$。`damp_le_pow` 对整数 $0\le m\le8$ 给出 $|D(s)|\le a^{16}65^m/(1+|v|)^m$，`damp_le` 取 $m=2$，令 $K=a^{16}65^2$。`beta_le` 取 $s=S$。

对每个 $q^2=z$，由 $|q-p||q+p|=|z-v|\le1/4$，可逐点选 $p^2=v$ 且 $|q-p|\le1/2$。该选择只用于估计。`nearby_root` 和 `shift_diff` 给出
$$
\left|\frac q{2s}-\frac p{2S}\right|
=\frac1{|s|}\left|\frac{q-p}{2}-(s-S)\frac p{2S}\right|
\le1.
$$
复用 `SeedSheet.R_re` 并对 $q,-q$ 分别应用，得到 $|\operatorname{Re}(q/(2s))|\le\operatorname{Re}s+2$。`V_le`、`value_le` 以 $e^2\le9$ 得
$$
|V(s,z)|\le10g,\qquad |U(s,z)+qV(s,z)|\le10g.
$$
`expDiv_le` 调用 `SeedEntire.norm_expDiv_of_norm`，包括 $q=0$。

## 核与能量

`SeedNeighborhoodKernel.lean` 的 `primitive_le` 在 $r\in[1,2]$ 成立。`integral_le` 和 `kernel_norm` 要求 $\nu$ 为概率测度且 $\nu$ 几乎处处 $r\in[1,2]$。对任意复数 $J$，后者给出
$$
|\mathrm{kernel}_\nu(s,z,J)|
\le \frac{K}{(1+|v|)^2}
20g|J|^2\exp\left(\frac{\operatorname{Re}J}{2}+10g|J|\right).
$$

令 $p_0=(S_b(v),v,H)$。假设 $y\ge4$，$\operatorname{Re}H\le2\log y+10$，$|H|\le3\log y+24$。当 $|J-H|\le1/4$ 时，`absorb_half` 以 $r=|J|/2$、$l=20g$ 直接套用 `SeedOptical.absorb_log`。将平方因子乘回 $4$，所需指数为 $\operatorname{Re}J/2+10^{-4}|J|$。`exp_budget` 证明它至多为 $6+\frac{2001}{2000}\log y$。这里 $\frac{2001}{2000}$ 与 `SeedWeight.budget` 相同。

令 $B=K\cdot80g\cdot25000^2 e^6$、$C=8B$。`kernel_bound` 在闭球 $d(p,p_0)\le1/4$ 给出 $B y^{2001/2000}/(1+|v|)^2$ 的范数界。`ball_regular` 从 $|s|\ge1$ 得开球上 `SeedOptical.kernel_diff` 适用。以像球半径 $2B y^{2001/2000}/(1+|v|)^2$ 应用 Schwarz 引理，因此 `C_pos`、`kernel_le`、`kernel_dist_le` 共用正数 $C$，满足
$$
|\mathrm{kernel}_\nu(p)|\le \frac{Cy^{2001/2000}}{(1+|v|)^2}\quad(d(p,p_0)\le1/4),
$$
$$
d(\mathrm{kernel}_\nu(p),\mathrm{kernel}_\nu(p_0))
\le \frac{Cy^{2001/2000}}{(1+|v|)^2}d(p,p_0)\quad(d(p,p_0)<1/4).
$$
后式比较中心与邻点。其前提没有将 $v$ 或 $z$ 限于物理区间。

## 原稿边界与来源

对应 [delayed-seed 的解析性](../input/manuscript/work/delayed-seed.md#analytic-property) 和 [coupled-map 的参数裕量](../input/manuscript/work/coupled-map.md)。此处按指数平方根变体和当前常数做固定半径核估计。原稿使用另一轨迹和 $g=1/2000$。三坐标代入和不同中心间的全局 Hölder 控制见[转移证明](TRANSFER.md)。

已查本机公开源码索引与现有单元。未见本变体的固定球估计。`Background.root_diff_le_sum` 需要两个输入满足同侧条件，因此这里仅借用实部非负的平方范数论证。`SeedSheet`、`SeedEntireBound`、`SeedTrajectory`、`SeedPrimitive`、`SeedOptical`、`SeedGrowth`、`SeedWeight` 直接导入或经现有依赖引用。Schwarz 接口沿用 `SeedWindow.bounded` 的方法，直接调用锁定 mathlib `v4.37.0-rc1`、`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`、Apache-2.0 的 `Mathlib/Analysis/Complex/Schwarz.lean` 中 `Complex.dist_le_div_mul_dist_of_mapsTo_ball`。指数常数取自 `Mathlib/Analysis/Complex/ExponentialBounds.lean` 的 `Real.exp_one_lt_three`。未另引第三方源码。

## 核验

本批 207 行和 157 行，共 364 行 Lean。已逐项比对所用局部声明和 mathlib 入口，并做静态扫描。两模块已编译，最终类型与传递公理见 [Completion.log](verification/Completion.log#L279)。
