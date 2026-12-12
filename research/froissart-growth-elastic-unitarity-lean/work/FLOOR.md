# 谱密度下界

## 已核验的量词

[Floor.lean](../output/Froissart/Floor.lean) 给出两条逐点下界，并把第一条接入 [全能区条件定理](ASSEMBLY.md)。谱输入 $f_x(u)=J_W(x,u)$ 来自在上 $x$ 岸的总振幅 $W$。输出为修正项的 $\Im J_D(x,s)$。在这里假设 $\Im J_D(x,s)=\mathcal Q_x[f_x](s)$，且谱输入的相位积非负。$W$ 具有 $0\le p<2$ 的全域界及原题边值。$D$ 也必须具有原题的边值。形式化中的转移和能量都是连续实变量。

设 $m,w$ 是 [物理根](../output/Froissart/Projection.lean) 的中点与半距。恒等式 $m^2-w^2=(u-v)^2$ 保证 $m\ge w>0$。在 $s>m+w$ 的物理分支上，未乘归一化的核满足

$$
K=\frac1{\sqrt{(s-m-w)(s-m+w)}}\ge\frac1s.
$$

## 大能量方块

固定 $x\in[81/20,41/10]$。若 $u,v\ge V$ 时 $\Re(f_x(u)\overline{f_x(v)})\ge m_0uv$，$m_0\ge0$，则对 $s>\max(40000,1600V^2)$，

$$
\Im J_D(x,s)\ge\frac{m_0}{1280000\pi}s.
$$

只取 $u,v\in[\sqrt{s}/40,\sqrt{s}/20]$。这里 $m+w\le2m$，$2uv/(x-4)\le s/10$，故方块整体落在正分支。方块面积为 $s/1600$，上面的核界抵消 $uv\ge s/1600$ 中的 $s$。剩余归一化 $2/(\pi\sqrt{x(x-4)})\ge2/\pi$。`light_floor` 只给出这里需要的线性下界。原稿[更强对数估计](../input/manuscript/work/high-energy-margin.md)无需用于这一步。

## 紧能量方块

取 $x\in[15,31/2]$，$22\le s\le S$。假定 $0<\delta\le1/100$ 且 $f_x$ 的实部和虚部都在整个正谱上非负。只要 $\Re f_x(u)\ge c\varepsilon^2\sqrt{u-4}$ 对 $u\in[4+\delta,4+2\delta]$ 成立，$c\ge0$，就有

$$
\Im J_D(x,s)\ge\frac{c^2\delta^3}{14\pi S}\varepsilon^4.
$$

此方块的上根严格小于 $21.99$。先在开区间 $(21.99,2S)$ 上做积分估计，以保留闭区间两个端点。核下界为 $1/(2S)$，面积为 $\delta^2$，归一化不小于 $1/(7\pi)$。

## 从几乎处处到每一点

加权 Fubini 给出固定 $x$ 后几乎每个 $s$ 上内层积分可积。只在这个集合上进行积分比较。令 $g(s)=\Im J_D(x,s)$、$b(s)$ 为待证下界。两者都连续，故 $\min(g,b)=b$ 在上述开区间上几乎处处成立就推出处处成立。`matched_bound` 对每个 $x$ 分别做这一步，不需要对不可数多个依赖 $x$ 的满测度集取交集。

## 滤波与同一振幅

`exists_of_filtered` 的隐参数为实数 $p,K,R,C,M,c_B,U$，种子内部函数 $A$ 和边值 $B$，修正内部函数族 $F$ 和边值族 $G$。$0\le p<2$，$R,c_B>0$。保留前述条件定理中 `Amplitude`、`SeedInput`、种子截面比的正极限 $c_B$、`CompactInput` 和尾部的轮廓积分界。以以下三项代替独立的吸收偏波下界。

* 对每个 $0<\varepsilon\le R$，修正振幅及其指定边值满足 `Amplitude` 和 `LowInput`。在 $4<x\le17$，总跳跃取闭第一象限内的值。
* 在每个 $s\ge22$，必须有一条表示同一修正边值物理吸收的 `FilteredRow`。其密度 $\sigma$ 在 $[4,18]$ 连续非负，在 $(4,17]$ 上等于 $\Im J_{G_\varepsilon}(x,s)$。次数 $n$ 满足 $n+1\le\kappa\log s+U$，相邻次数按 $\theta\in[0,1]$ 混合。物理角域上两交叉滤波行之和须**等于**修正边值的虚部。
* 对所有充分大的 $u$，所有同一范围的 $\varepsilon$ 及 $x\in[81/20,41/10]$，$\Re f_x(u)\ge\varepsilon\Im B(u+i0,0)$。该种子和相位比较由 [ModelExistence](../output/Froissart/ModelExistence.lean) 提供，能量起点与耦合常数无关。

`forward_linear` 使用光学定理推出充分大 $u$ 时 $\Im B(u+i0,0)\ge c_Bu/(32\pi)$。取 $m_0=\varepsilon^2(c_B/(32\pi))^2$。套用实轴混合核和 [滤波行定理](RATE.md)，`TailInput` 的常数可取

$$
N=0,\quad a=2,\qquad
c=\frac{(c_B/(32\pi))^2}{1280000\pi}
\frac{\operatorname{arcosh}(201/200)\exp[-U\phi(b)]}{40\pi}.
$$

实际振幅族与滤波行由 [ModelExistence](../output/Froissart/ModelExistence.lean#L121) 选出。

## English statement

A single square of transfers comparable to the square root of the output energy gives a uniform linear lower bound on the light density. A second square near threshold supplies the fourth-order coupling reserve on any prescribed compact interval above 22. Weighted Fubini only proves integrability of almost every output slice. The comparison is upgraded to every output energy using continuity of the matched boundary jump at each fixed input energy. The conditional filtered theorem combines this lower bound with the original angular projection and a positive forward limit for the seed.
