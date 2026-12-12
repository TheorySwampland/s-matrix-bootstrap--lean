# 单振幅的条件定理

## 已证结论的范围

[Projection](../output/Froissart/Projection.lean) 中的 `Froissart.exists_of_estimates` 含有额外前提。它的结论逐字沿用 [Challenge](../input/atlas/Challenge.lean) 中的存在式。这里没有引入名为 `exists_froissart_amplitude` 的新声明。工程中的 [Solution](../output/Froissart/Solution.lean) 已为最终归约提供全部输入，[Comparator](verification/Comparator.json) 验收通过。

`Point` 为 $\mathbb C^2$，`Bank` 是从三个通道到布尔值的函数，`Trace` 是 `Bank → Point → ℂ`。隐参数是实数 $p,K,R,C,M,c,N,a,c_B$，内部函数 $A$，边值 $B$，以及分别以实数为参数的修正族 $F_\varepsilon,D_\varepsilon$。没有额外类型类参数。令 $b_n,d_n,w_n$ 分别为 $B,D_\varepsilon,\varepsilon B+D_\varepsilon$ 的题面偏波。所有自旋指数均为自然数。

| 形式条件 | 量词及含义 | 原稿位置 |
| --- | --- | --- |
| `hp`、`hp'`、`hR`、`hc`、`hcB` | $0\le p<2$ 且 $R,c,c_B>0$。$p$ 控制全域增长，和滤波速率函数 $p(t)$ 分开 | [固定参数](../input/manuscript/output/existence-proof.md) |
| `h` | `Amplitude p A B` 含原题的全纯、反射、两种交叉、全域 $p$ 次界和全套边值。允许 $p=0$ 时将常数界放宽成正幂界 | [解析构造](../input/manuscript/work/delayed-seed.md) |
| `hseed` | 对每个偶数 $n$，在 $4<s\le17$ 时 $\Im b_n=0$，在 $s>17$ 时 $\Im b_n\ge0$，在 $s>17.5$ 时 $|b_n|^2\le K\Im b_n$ | [有限能量种子](../input/manuscript/work/seed-finite-energy.md) |
| `hl` | 原题光学截面 $\sigma_B(s)/\log^2 s\to c_B$，实变量普通极限 | [前向系数](../input/manuscript/work/delayed-seed.md) |
| `hf` | 对所有充分小的正 $\varepsilon$，$F_\varepsilon,D_\varepsilon$ 构成相同指数的解析振幅，且满足下文的 `LowInput` | [耦合方程](../input/manuscript/work/coupled-map.md) |
| `hcompact` | 每个实数 $S\ge22$ 对应一个实数 $L$。对所有充分小的正 $\varepsilon$、$17.5<s\le S$ 和偶数 $n$，$4|d_n|^2\le\Im d_n+L\varepsilon^2\Im b_n$ | [有限能量余量](../input/manuscript/work/finite-energy-margin.md) |
| `htail` | 对所有充分大的实数 $s$ 和所有 $0<\varepsilon\le R$，`TailInput` 的积分界与全偶波下界同时成立 | [高能余量](../input/manuscript/work/high-energy-margin.md) |

## 低能谱条件

记 $a_s(t)=1+2t/(s-4)$、$q_n(t)=Q_n(a_s(t))$、$P_s=2/(\pi\sqrt{s(s-4)})$。$J_B(s,t)$ 表示在上 $s$ 岸的 $t$ 跳跃除以 $2i$。把双谱密度的输入置为同一总边值 $W=\varepsilon B+D_\varepsilon$。令 $K_s$ 为 [物理分支](PRODUCT.md) 中的正核，不含 $P_s$，并记

$$
\mathcal Q_s[J](t)=P_s\int_{(4,\infty)^2}
K_s(u,v,t)\Re(J(u)\overline{J(v)})\,du\,dv,
\qquad
\Delta(s,t)=\Im J_{D_\varepsilon}(s,t)-\mathcal Q_s[J_W(s,\cdot)](t).
$$

`LowInput` 要求以下四项。

* 对 $4<s\le17.5$，$\Im w_0-|w_0|^2=\varepsilon\Im b_0$。
* 在相同能量，所有偶数 $n\ge2$ 对 $W$ 和 $D_\varepsilon$ 分别满足 [反演](DISPERSION.md) $a_n=P_s\int_4^\infty q_n(t)J(s,t)\,dt$。此处 $a_n$ 指对应的偏波。04:24 UTC 起 `LowInput.of_defect` 已能从解析振幅和 $0\le p<2$ 推出本项。
* 对 $4<s\le17$ 和每个 $t>4$，$\Delta(s,t)=0$。
* 对 $17<s\le17.5$ 和每个 $t>4$，$\Delta(s,t)\ge0$。

`quadratic_projection` 的输入只需 $s>4$、自然数 $n$、可测复函数 $f$ 以及 $q_nf$ 可积。它证明双重积分对几乎每个输出可积、加权结果可积和下式。交换次序先对绝对值使用同一个乘积公式，允许实部乘积变号。

$$
P_s\int_4^\infty q_n(t)\mathcal Q_s[f](t)\,dt=
\left|P_s\int_4^\infty q_n(t)f(t)\,dt\right|^2.
$$

`weightQ_le` 及 `integrable_transferJump` 给出 $n\ge2$ 时 $q_n(t)=O_s(t^{-3})$ 和真实跳跃所需的可积性。由 `higher_defect` 得到

$$
\Im w_n-|w_n|^2=\varepsilon\Im b_n+P_s\int_4^\infty q_n(t)\Delta(s,t)\,dt.
$$

故所有偶波在 $4<s\le17$ 满足弹性等式，并在 $17<s\le17.5$ 进入酉性圆盘。奇波由换位对称性消失。精确弹性延至 17 与题面相容，题面在 16 以上允许等号。

## 高能条件和选参顺序

用 [速率说明](RATE.md) 的 $\tau=21/20$、$b=41/10$、$b'=83/20$、$\kappa=1/10$、$\alpha_s(v)=\operatorname{arcosh}(1+2v/(s-4))$ 和 $p(v)=49/50+\kappa\phi(v)$。$\mathcal C_{s,\tau}$ 是右顶点为 $\tau$ 的转移椭圆。`TailInput` 的两式为

$$
\int_{\mathcal C_{s,\tau}}|D_\varepsilon(s+i0,t)|\,|dt|
\le C\varepsilon^2(\log s)^M s^{p(\tau)},
$$

$$
c\varepsilon^2(\log s)^N s^{-\kappa\phi(b)}
 e^{-(n+a\sqrt{s\log s}+1)\alpha_s(b')}\le\Im d_n
\quad(n\ \text{even}).
$$

`large_energy` 先取独立于 $n,\varepsilon$ 的 $S\ge22$。固定 $S$ 后再取紧能区常数 $L$，并把 $\varepsilon$ 选至同时满足全部小量要求、$0<\varepsilon\le R$、$\varepsilon(4K+L)\le1$ 及 $4K\varepsilon\le1$。`eventually_admissible` 证明对所有充分小的正 $\varepsilon$，**同一对** $(\varepsilon A+F_\varepsilon,\varepsilon B+D_\varepsilon)$ 符合 `Admissible` 的每一项。前向修正由同一个积分界控制，故最终截面比趋向 $\varepsilon c_B>0$。可取上下界 $\varepsilon c_B/2$、$3\varepsilon c_B/2$ 及一个公共阈值。

## English statement

The conditional assembly theorem proves the original existential conclusion from the hypotheses in the table. It uses one seed, one family of corrections, and a single positive coupling chosen after the common large-energy threshold and all compact estimates. The exact defect identity uses the transfer discontinuities of the indicated boundary values. All odd partial waves vanish by crossing. The same contour mass controls the forward error and all even degrees at high energy. No existence claim for the required inputs follows from the assembly theorem alone.

## 类型与传递公理

2026-12-12 04:14 UTC 独立导入已通过。[原始输出第 999 行](verification/Core.log#L999) 保留 `@exists_of_estimates` 的全部参数与前提。第 512–670 行展开自定义条件，第 872 行为 `@quadratic_projection`。这两项及同次检查的其他声明均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。条件定理的传递公理检查不会解除参数所带的数学前提。
