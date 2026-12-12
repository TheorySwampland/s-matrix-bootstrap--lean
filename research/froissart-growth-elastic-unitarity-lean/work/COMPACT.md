# 紧能区

## 定理

[Compact](../output/Froissart/Compact.lean) 的 `compact_of_bands` 从两段估计推出 [统一紧能区条件](ASSEMBLY.md)。`exists_of_bands` 继承 [滤波行定理](FLOOR.md) 的隐参数和正性条件，以两段输入取代 `CompactInput`。因此它仍是条件定理。该步骤采用 [原稿的区间划分](../input/manuscript/work/finite-energy-margin.md)，并直接用对正实核的显式估计处理大自旋。

沿用种子 $B$ 和修正家族 $G_\varepsilon$，对应偏波记为 $b_n,d_n$。$\alpha_s(t)=\operatorname{arcosh}(1+2t/(s-4))$。记 $Q_s(t)$ 为右顶点 $t$ 的转移椭圆上修正边值的模的最大值。形式上 `OnContour` 要求每个参数值的逐点不等式，包含两个端点。

## 延迟区间与带符号谱

`Early` 要求 $q>0$、$C,D\ge0$。对 $17.5<s\le22$ 和每个偶数 $n$，

$$
\Im b_n\ge q e^{-n\alpha_s(17.1)}.
$$

对充分小的正 $\varepsilon$，在整个区间同时要求

$$
Q_s(3.6)\le C\varepsilon^2,
\qquad \Im d_n\ge -D\varepsilon^2 e^{-n\alpha_s(18)}.
$$

[紧区间椭圆积分](../output/Froissart/EllipseIntegrated.lean) 给出 $|d_n|\le H\varepsilon^2 e^{-n\alpha_s(3.6)}$，其中 $H=6C\cdot22/3.6$。由 $4\cdot3.6+4\cdot3.6^2/(22-4)=17.28$，得到 $2\alpha_s(3.6)\ge\alpha_s(17.1)$。同时 $\alpha_s(18)\ge\alpha_s(17.1)$。因此对 $0<\varepsilon\le1$ 可取 $L=(4H^2+D)/q$，获得

$$
4|d_n|^2\le\Im d_n+L\varepsilon^2\Im b_n.
$$

原始上、下界本身仍要由指定重构与种子推出。

## 其余紧区间

`Late` 要求 $s\ge22$ 时每个偶波的种子吸收严格为正。另取 $c>0$ 和 $0<\delta\le1/100$，对充分小的正 $\varepsilon$ 要求

$$
\Re J_{\varepsilon B+G_\varepsilon}(x,u)\ge c\varepsilon^2\sqrt{u-4},
\qquad 15\le x\le15.5,\quad 4+\delta\le u\le4+2\delta.
$$

对每个 $S\ge22$，另需 $C_S\ge0$ 使充分小正 $\varepsilon$ 的 $Q_s(3.99)\le C_S\varepsilon^2$ 在 $22\le s\le S$ 同时成立。

固定 $S$，`compact_floor` 给出轻密度下界 $c^2\delta^3\varepsilon^4/(14\pi S)$。滤波次数现在有与耦合无关的上界。由 [RateCompact](../output/Froissart/RateCompact.lean) 的 `partialWave_im_compact`，保留正的轻区间实轴核已足以产生 $D_S\varepsilon^4 e^{-n\alpha_s(15.75)}$，其中 $D_S>0$。椭圆平方指数满足 $2\alpha_s(3.99)>\alpha_s(15.75)$，其差在紧区间上有严格正的最小值。故存在共同的 $n_0$，对 $n\ge n_0$ 有 $4|d_n|^2\le\Im d_n$。这一步 $\varepsilon^4$ 在两边消去。

余下有限个偶数 $n$ 用原题边值推出的偏波连续性和紧性取到共同正下界。再次使用上述带符号估计，取两段 $L$ 的最大值即可。取 $S$ 的步骤发生在这一切之前。

## English summary

The early compact interval permits a negative absorptive error with exponential rate given by transfer 18. An upper ellipse at 3.6 has a squared rate that dominates the seed rate at 17.1 up to energy 22. On the later compact interval a positive threshold square supplies a uniform fourth-order lower bound. The actual filtered projections retain a light pole with inflated transfer 15.75, while the squared contour estimate at 3.99 decays faster. The finite set of degrees below the resulting cutoff uses strict positivity and continuity of the seed waves. Every constant on a fixed interval is common to all sufficiently small positive couplings.

## 重谱核界

[Signed](../output/Froissart/Signed.lean) 的 `weightQ_exponential` 对 $17.5<s\le22$、$t\ge18$、$n\ge2$ 给出

$$
Q_n(1+2t/(s-4))\le 8^2\cdot9^3 e^{-n\alpha_s(18)}t^{-3}.
$$

在 Heine 积分中留出二阶项，其余 $n-2$ 次的分母至少为 $\exp((n-2)\alpha_s(18))$。二阶项用已有三次衰减界。这是逐点不等式，无须对大自旋或大能量取极限。

`signed_transfer_bound` 只需真实归一化跳跃的虚部在 $(4,18]$ 非负、在 $t>18$ 至少为 $-Ct^p$。对 $0\le p<2$ 的解析振幅和上述能区，全部偶数 $n\ge2$ 的偏波虚部下界为

$$
-8^2\cdot9^3 C\left(\int_4^\infty t^{p-3}\,dt\right)e^{-n\alpha_s(18)}.
$$

$C$ 可带 $\varepsilon^2$。零阶波可直接由紧区间绝对值估计控制。
