# 高能偏波的统一余量

本节处理 [原稿的高能不等式](../input/manuscript/output/existence-proof.md#uniform-high-energy-inequality) 中的修正项。所有 Lean 名称均位于 `Froissart.Rate`。其中 `gap` 无条件成立。把绝对估计与吸收下界组合的结论带有显式前提。它们没有构造满足这些前提的解析振幅。

## 参数与原稿速率

[Rate.lean](../output/Froissart/Rate.lean) 固定 $c=77/4$，$d=3/4$，$q_0=49/50$，$\kappa=1/10$，$b=41/10$。令

$$
r(t)=\exp[-\operatorname{arcosh}((c-t)/d)],\qquad
D(t)=\sqrt{(c-t)^2-d^2},\qquad
\phi(t)=\log(r(t)/r(0)).
$$

`hasDerivAt_φ` 给出 $\phi'=1/D$。在 $0\le t\le b$，有 $15<D(t)<c-t$。`φ_slope` 由中值定理得出一对割线斜率界，在 $[0,2]$ 与 $[2,4]$ 分用下界即得 `p_four`。配合 `p_cap`、`P₀_lt`、`p_le_P₀`，得到 $p(4)>1.001$，$q_0\le p(t)<1$ 对 $0\le t\le2$ 成立，并有 $p(t)\le P_0<3/2$ 对 $t\le c-d$ 成立。

`U` 与 `L` 分别对应 [原稿的上速率](../input/manuscript/work/intermediate-spin-upper.md#optimized-rate) 与 [下速率](../input/manuscript/work/intermediate-spin-lower.md#statement)。依照本机查重记录 `review/solved-core.md` 的提示，对下速率中任意 $t$，在上速率取 $t/4$。界 $t/c\le\phi(t)\le t/15$ 已经给出 $2\phi(t/4)\le\phi(t)$，而自旋项完全抵消。故任意实 $\lambda$ 均满足

$$
2U(\lambda)-L(\lambda)-1\le 2q_0-2+\kappa\phi(b)<-19/1500.
$$

[RateMargin.lean](../output/Froissart/RateMargin.lean) 的 `uniform_power` 使用 Mathlib 的 `isLittleO_log_rpow_rpow_atTop` 吸收任意实数次对数。`uniform_quarter` 接受修正偏波的绝对值上界和吸收下界，给出 $|z|^2\le\operatorname{Im}z/4$。能量起点的存在量词在耦合与自旋全称量词之前。证明不除以吸收，允许零耦合。

## 固定椭圆与有限正多项式

下面给出用于同一目标的新推导。它避开了对增长截断次数、Bessel 鞍点和极大自旋区间分别优化的步骤。实际重构在固定椭圆上的[积分上界](ELLIPSE.md)和非线性反馈产生的[谱密度正下界](FLOOR.md)分别证明。

设 $s>4$，$t=(s-4)(z-1)/2$，$-1\le z\le1$，$r_0=r(0)$。记投影为 $\Pi_l f=\frac12\int_{-1}^1 f(z)P_l(z)\,dz$。令 $a=d/(2c+s-4)$，$\beta=(s-4)/(2c+s-4)$。在 [RateApprox.lean](../output/Froissart/RateApprox.lean) 中取

$$
R_0(z)=0,\qquad R_{m+1}(z)=a+\beta zR_m(z)+a R_m(z)^2.
$$

由 $r+r^{-1}=2(c-t)/d$，极限应为 $r(t)$。`approx_error` 给出统一误差 $(\beta+2a)^m$，底数严格小于一。`approx_pow_bound` 给出 $|R_m^n|\le r_0^n$。`approx_pow_deriv` 直接归纳证明 $(R_m^n)'(1)\le snR_m(1)^n$，仅对有限多项式求导。

[RatePositive.lean](../output/Froissart/RatePositive.lean) 用 [TauCeti 的乘积公式](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/RingTheory/Polynomial/ShiftedLegendre/Linearization.lean#L360) 将每个 $R_m^n$ 写成有限和 $\sum w_kP_k$，其中 $w_k\ge0$。[RateMarkov.lean](../output/Froissart/RateMarkov.lean) 直接由 Mathlib 的 `coeff_shiftedLegendre` 取出 $P_k(1)=1$ 和 $P_k'(1)=k(k+1)/2$，从而

$$
\sum w_k k(k+1)\le 2sn\sum w_k.
$$

若 $n\le A^2\log s/4$，$H=A\sqrt{s\log s}$，至少一半权重位于 $k\le H$。`markov_lower` 用逐项不等式证明这个结论，不涉及截断处取整。设 $X_b=1+2b/(s-4)$，$b'=83/20$，$\alpha(s,u)=\operatorname{arcosh}(1+2u/(s-4))$。若

$$
\Pi_l\frac{P_k}{X_b-z}\ge c' e^{-(\max(l,k)+1)\alpha(s,b')},
$$

则 [RateMoment.lean](../output/Froissart/RateMoment.lean) 的 `resolvent_lower` 利用 [RatePair.lean](../output/Froissart/RatePair.lean) 的有界收敛给出

$$
\Pi_l\frac{r(t)^n}{X_b-z}\ge\frac12 c' r_0^n e^{-(l+H+1)\alpha(s,b')}.
$$

此处仍显示单项核假设。配合 [Wave.lean](../output/Froissart/Wave.lean) 的 `Froissart.light_resolvent_lower`，可由正交多项式除法与 Heine 短区间下界取 $c'=\operatorname{arcosh}(201/200)$。

## 强制谱下界

下面说明如何从 [Mandelstam 映射](../input/manuscript/work/classical-construction.md#growth-generated-by-the-mandelstam-map) 提取本节所用的谱下界。取 $81/20\le x\le41/10$，记 $q=x-4\ge1/20$，$u,v$ 为两个输入转移动量。按照 [Projection.lean](../output/Froissart/Projection.lean) 的记法，设

$$
C=u+v+\frac{2uv}{q},\qquad
W=\frac{2}{q}\sqrt{uv(u+q)(v+q)},\qquad
K=\frac{\mathbf 1_{\{C+W<s\}}}{\sqrt{(s-C-W)(s-C+W)}}.
$$

被积函数用 $\operatorname{phasePair}_x(u,v)=\operatorname{Re}(F_x(u)\overline{F_x(v)})$。假设支撑上它非负，且 $u,v\ge V\ge4$ 时满足 $\operatorname{phasePair}_x(u,v)\ge c_F^2\varepsilon^2 uv$。例如同一象限的相位控制和 $\operatorname{Re}F_x(u)\ge c_F\varepsilon u\ge0$ 足够。需要这些常数在所选耦合及 $x$ 区间上一致。

对 $s\ge\max(40000,1600V^2)$，只保留正方形 $[\sqrt{s}/40,\sqrt{s}/20]^2$。它的面积为 $s/1600$。在此区域 $C^2-W^2=(u-v)^2$，故

$$
0\le C-W,\qquad C+W\le 2C\le\frac{\sqrt{s}+s}{5}\le\frac{2s}{5}.
$$

因此 $K\ge1/s$，且 $\operatorname{phasePair}_x(u,v)\ge c_F^2\varepsilon^2 s/1600$。由于 $x(x-4)\le41/100<1$，只要双重积分可积，就有

$$
\operatorname{quadratic}(x,F_x,s)=\frac{2}{\pi\sqrt{x(x-4)}}
\iint K\operatorname{phasePair}_x\,du\,dv
\ \ge\ \frac{c_F^2}{1280000\,\pi}\varepsilon^2 s .
$$

原稿保留的额外对数因子对这里的统一幂差没有影响。这个正方形给出的是逐点、对耦合一致的下界。

逐点可积性也能直接由几何估计处理。支撑强制 $4<u,v<s$。根号内的判别式为

$$
s^2+u^2+v^2-2su-2sv-2uv-\frac{4suv}{q}.
$$

交换 $s,v$ 后写为 $(B-v)(E-v)$，其中 $B=C(x,s,u)-W(x,s,u)$，$E=C(x,s,u)+W(x,s,u)$。在支撑上 $E-v\ge u>4$，因此 $v<B$ 且 $K\le(B-v)^{-1/2}$。对 $v$ 积分至 $\min(B,s)$，所得值不超过 $2\sqrt s$，与 $u$ 无关。对固定能量，连续输入在 $[4,s]$ 有界，遂可控制双重绝对积分。仅有几乎处处的可积性不能用于每个固定实能量。

在有限能区，取 $15\le x\le31/2$，$22\le s\le S$，$0<\delta\le1/100$。若核心相位非负，且输入在 $[4+\delta,4+2\delta]$ 上实值并满足 $F_x(u)\ge c_F\varepsilon^2\sqrt{u-4}$，其中 $c_F>0$，则保留这个区间的直积。由 $u,v\le201/50$ 和 $q\ge11$ 得

$$
C+W\le2C\le4\cdot\frac{201}{50}+\frac4{11}\left(\frac{201}{50}\right)^2<22.
$$

该正方形上 $K\ge1/S$，相位乘积至少为 $c_F^2\varepsilon^4\delta$。又 $x(x-4)<196$，所以

$$
\operatorname{quadratic}(x,F_x,s)\ge\frac{c_F^2\delta^3}{7\pi S}\varepsilon^4.
$$

[Floor.lean](../output/Froissart/Floor.lean) 采取了另一条能与实际跳跃直接衔接的路线。`matched_bound` 先用 Fubini 得到几乎处处的估计，再由匹配的跳跃连续延伸。`light_floor` 在 $s>\max(40000,1600V^2)$ 使用上述高能常数。`compact_floor` 在开区间 $(2199/100,2S)$ 建立下界，因而在 $[22,S]$ 的保守常数是 $c_F^2\delta^3/(14\pi S)$。它只需同一象限的控制和实部下界。上面的 $7\pi S$ 版本是独立逐点可积性论证所给的常数。两处推广到实际谱密度都需要不动点等式，输入的相位及增长条件仍有待解析构造。

## 核的正分解

[原稿的实轴谱滤波](../input/manuscript/work/conformal-spectral-filter.md#matching-a-variable-transfer-exponent) 中记 $u=r(x)$，$v=r(t)$。在 $t<x<c-d$，有

$$
K_n(x,t)=\frac{2/d}{u^{-1}-u}
\left(\frac{(v/u)^{n+1}}{1-v/u}-\frac{(vu)^{n+1}}{1-vu}\right)
=\left(\frac{v}{u}\right)^n
\left(\frac{1}{x-t}+\frac{2u^2}{d}\sum_{j=0}^{n-1}u^{2j}\frac{v}{1-vu}\right).
$$

[RateFactor.lean](../output/Froissart/RateFactor.lean) 由 $2(x-t)uv=d(u-v)(1-uv)$ 推出此式。[RateClosure.lean](../output/Froissart/RateClosure.lean) 控制正多项式序列的有界极限。第二项的每个 Legendre 投影都非负。若 $x\le b$，第一项内的 $(x-t)^{-1}$ 还能换为 $(b-t)^{-1}$，因为差为 $(b-x)(x-t)^{-1}(b-t)^{-1}$，同样有非负投影。单看点值不等式不能推出这一步。

将上节结论和 $(b-t)^{-1}=2/((s-4)(X_b-z))$ 合并，对任意 $l$ 得

$$
\Pi_l K_n(x,t)\ge\frac{c'}{s-4}
\left(\frac{r_0}{r(b)}\right)^n e^{-(l+H+1)\alpha(s,b')}.
$$

[RateFilter.lean](../output/Froissart/RateFilter.lean) 按 $1/\pi$ 归一化谱积分，在 $[4,18]$ 对连续非负密度积分，允许 $n,n+1$ 间任意凸插值。若 $[81/20,b]$ 上密度至少为 $m\varepsilon^2s$，保留该段长度 $1/20$。取 $A=2$，若 $n+1\le\kappa\log s+R_0$，则对充分大 $s$ 可保证 $n+1\le\log s$。用 `degree_floor` 获得 $(r_0/r(b))^{n+1}\ge e^{-R_0\phi(b)}s^{-\kappa\phi(b)}$。偶数自旋的 $t,u$ 两个贡献相等，故题面偏波的吸收等于 $\sqrt{(s-4)/s}$ 乘上述谱行投影。这里 `partialWave_im_row` 只要求 `HasBankValues`、密度连续性及上侧实转移吸收行恒等式。若上述正性、次数和单项核界皆满足，`partialWave_im_lower` 给出的常数为

$$
\operatorname{Im} a_l(s)
\ \ge\ \frac{m c' e^{-R_0\phi(b)}}{40\pi}\varepsilon^2 s^{-\kappa\phi(b)}
 e^{-(l+2\sqrt{s\log s}+1)\alpha(s,b')}.
$$

`uniform_row` 把此式与下一节的上界合并，给出同一 $s$ 起点对所有 $0\le\varepsilon\le R$、连续谱行及偶数自旋都成立的 $\lvert a_l\rvert^2\le\operatorname{Im}a_l/4$。

## 一致合成

[RateFixed.lean](../output/Froissart/RateFixed.lean) 的 `fixed_gap` 在单一转移动量 $\tau=21/20$ 使用 $D(t)>18$ 对 $t\in[0,\tau]$ 的估计，得到

$$
2(p(\tau)-1)+1/1000<-\kappa\phi(b).
$$

`α_double` 在所有 $s>4$ 给出 $\alpha(s,b')\le2\alpha(s,\tau)$。由 `α_sqrt_le`，$s\ge16$ 时 $\sqrt s\alpha(s,b')\le6$。`cutoff_cost` 证明 $(A\sqrt{s\log s}+1)\alpha(s,b')\le\delta\log s$ 对每个固定 $\delta>0$ 最终成立。取 $\delta=1/2000$，另留 $1/2000$ 吸收任意有限对数幂。因此只要修正偏波在固定椭圆上满足

$$
|a_l|\le C\varepsilon^2(\log s)^M s^{p(\tau)-1}e^{-l\alpha(s,\tau)},
$$

就可配合前节结果统一处理任意大的偶自旋。证明并未假设 $l/(\sqrt s\log s)$ 有界。

## 有限能区的复用

[原稿的有限能桥接](../input/manuscript/work/finite-energy-margin.md) 在 $22\le s\le S$ 假设谱密度在 $15\le x\le15.5$ 至少为 $m\varepsilon^4$。同一正分解可直接保留 $x$ 处的极点。取 $b_2'=63/4$，$\tau_2=399/100$，以及 $H=2\sqrt{S(N+1)}$，其中 $N$ 为两相邻次数的共同上界。有 $(201/200)^2 x < b_2'$。利用 Heine 积分在 $(0,\operatorname{arcosh}(201/200))$ 上的正贡献和有限多项式的 Markov 界，得到对每个 $n\le N$、每个 $l$ 成立的估计

$$
\Pi_l K_n(x,t)\ge
\frac{\operatorname{arcosh}(201/200)}{S-4}
e^{-(H+1)\alpha(22,b_2')}\, r_0^N e^{-l\alpha(s,b_2')}.
$$

这里使用了 $r(x)<1$，因此常数可粗略取 $r_0^N$。在区间 $[15,15.5]$ 保留长度 $1/2$，再乘 $1/\pi$ 和至少为 $1/2$ 的运动学因子，就得到对所有偶 $l$ 的 $\varepsilon^4$ 吸收下界。由 $4\tau_2>b_2'$ 和双角公式，$2\alpha(s,\tau_2)-\alpha(s,b_2')$ 在 $[22,S]$ 有正的最小值。若修正偏波满足 $|a_l|\le C\varepsilon^2 e^{-l\alpha(s,\tau_2)}$，就能在 $l\ge l_0(S,N,C,m)$ 时取得四分之一余量，与耦合大小无关。有限多个剩余自旋仍需种子的正性。该段的 [Lean 证明](../output/Froissart/RateCompact.lean) 已编译，完整常数见 `compactConstant` 和 `partialWave_im_compact`。

## 复椭圆估计的接口

[逐点估计](../output/Froissart/RateAnalytic.lean) 已通过 Lean 核验。它同时处理 $\operatorname{Re}z\le\tau$ 和 $\operatorname{Re}z\ge2c-\tau$。在 [BoundarySeed.lean](../output/Froissart/BoundarySeed.lean) 的同向分支上，取 $A=\sqrt{20-z}$，$B=\sqrt{18.5-z}$，$w=(A-B)/(A+B)$。由同一象限和 $(A+B)(A-B)=2d$ 可得 $|A+B|\ge1$，$|w|\le1$。`conformal_root` 推出根的代数方程，`SmallRoot.unique` 给出与实轴小根的一致性。设小根 $w=w(z)$ 满足 $|w|\le1$ 和 $d(1+w^2)=2(c-z)w$。这里 $w$ 延拓实轴上的 $r$，与原稿用来作幂级数展开的 $w$ 相差负号。记 $\rho=|w|$，$r_\tau=r(\tau)$，$r_x=r(x)$。由方程得 $0<\rho$ 且

$$
2(c-\tau)\rho\le 2|c-z|\rho\le d(1+\rho^2).
$$

$u+1/u$ 在 $(0,1]$ 严格递减，故 $\rho\le r_\tau$。方程同时给出 $(1+|z|)\rho\le1+c+d$。对 $4\le x\le18$，两个几何分母的模都至少为 $1-r_\tau/r(4)>0$，且 $1/r_x-r_x\ge1/r(18)-r(18)>0$。令 $j$ 为实际保留的截断次数之一，设 $j+1\ge m+\kappa\log y-B$，$m$ 为固定非负整数。于是

$$
(1+|z|)^m |K_j(x,z)|
 \le C_m(r_\tau/r_x)^{j+1-m}
 \le C_{m,B} y^{\kappa\log(r_\tau/r_x)}.
$$

首个不等式还需 $j+1\ge m$。选择 $m=3$ 与原稿基准次数至少 $6$ 相容。第二个不等式使用 $r_\tau/r_x\in[r_\tau/r(18),r_\tau/r(4)]\Subset(0,1)$。乘上 $\sigma_y(x)=y^{p(x)}F_y(x)$ 时，$x$ 依赖的幂恰好抵消。若 $\sup_x|F_y(x)|\le M$，则

$$
(1+|z|)^m |E_y(z)|\le C M y^{p(\tau)}.
$$

若 $F_y$ 在能量比介于 1/2 与 2 时对对数能量以常数 $M$ 满足一致 $\mu$-Hölder 估计，插值系数在该变量中一致 Lipschitz，前式可用于差值。令 $s/2\le y\le2s$。两处活跃次数的并集至多四项，按次数分别作差，未出现的项用零权重。每一项仍有 $j+1\ge m+\kappa\log s-B-\kappa\log2$。对固定 $j$，核 $K_j$ 与能量无关，故只需估计谱密度与插值系数。$p(x)$ 在 $[4,18]$ 有界，从而 $|(y/s)^{p(x)}-1|\le C|\log(y/s)|$，最终得到

$$
(1+|z|)^m |E_y(z)-E_s(z)|\le C M s^{p(\tau)}|\log(y/s)|^\mu.
$$

实轴上 $s>2c$ 时，小根满足 $|w(s)|=r(2c-s)$。将上述估计用于 $\tau=0$ 和 $m=N_0$，可得交叉项所需的 $|E_y(s)|\le C M y^{q_0}s^{-N_0}$，适用于所有充分大的 $s$。上述界本身没有给出所有转移动量上的能量 Cauchy 积分正则性。

## 插值和权重

[RateInterpolation.lean](../output/Froissart/RateInterpolation.lean) 与 [RateWeight.lean](../output/Froissart/RateWeight.lean) 选用一组具体的次数。对 $y\ge4$ 取 $n=6+\lfloor\kappa\log y\rfloor$、$\theta=\kappa\log y-\lfloor\kappa\log y\rfloor$。它与原稿许可的 $6+\kappa\log(y/Y)+O(1)$ 相容。这里用分段线性插值，原稿用平滑插值。用于当前估计的是全局 Lipschitz 界。若后续证明需要能量方向可微性，应改用平滑插值并重新核查相应 Hölder 常数。高能起点的基准常数可取 $R_0=7$，在有限能区统一上限可取 $N=n(S)+1$。

当 $0<y\le v\le2y$ 时，$0\le h=\log(v/y)\le1$。在超过阈值的部分，次数改变至多一格。固定 $\sigma_y$，在相邻区间端点处使用 `complexRow_next` 的恒等式。若各端点的行范数至多 $U$，`neighboring_difference` 给出不超过 $2U\kappa h$ 的变化量。对密度的变化使用 `complexRow_sub` 并固定较大能量的次数，它仍能压制基准能量 $y$ 的幂。若 $y<1$，两行都因延迟支撑而为零。

取原稿的 $\mu=1/8$，设去权函数 $f$ 在 $y=4$ 消失，实转移变量上连续，且在 $y\ge4$ 有 $\lvert f_y\rvert\le M$，$\lvert f_v-f_y\rvert\le M h^{1/8}$。设

$$
\sigma_y(x)=y^{p(x)}\left(1+\log\frac{\max(4,y)}4\right)^{-2} f_{\max(4,y)}(x).
$$

钳制到 4 的操作只会缩短对数距离。平方倒数因子在对数尺度上的变化量至多 $2h$。由 $0\le p(x)\le2$、$1-1/a\le\log a$，对 $a=v/y\in[1,2]$ 有 $0\le a^{p(x)}-1\le6h$。于是对任意 $0<\nu\le1/8$，$\lvert\sigma_v(x)-\sigma_y(x)\rvert\le9M y^{p(x)} h^\nu$。`Deweighted.lightFamily` 取 $\nu=1-p(\tau)$。对 $C_0=(14/\pi)\,C_{\rm geom}(21/r_4)^3$，`profile_size` 和 `profile_relative` 的共同常数可取 $27 C_0 M$，与 [EllipseFilter.lean](../output/Froissart/EllipseFilter.lean) 的 `TransferEstimate` 接口相符。这两个文件与 `EllipseFilter` 均待编译。

## 从滤波式到同一重构

[RateCauchy.lean](../output/Froissart/RateCauchy.lean) 的 `complexTail_eq` 与 `complexRow_formula` 对 $z\notin[4,18]$，包括签名重割线上的角点，使用严格有限恒等式

$$
K_n(x,w)=\frac{1}{x-z}-
\sum_{j=1}^n \frac{2/d}{r_x^{-1}-r_x}
  \left(r_x^{-j}-r_x^j\right)w^j.
$$

将 $2(x-z)wr_x=d(r_x-w)(1-wr_x)$ 代入首项可直接得到 $n=0$。相邻几何尾作差就得到下一项，所以不需在单位圆边界主张几何级数收敛。对 $x$ 积分，令 $L\sigma$ 为 $\sigma$ 在 $[4,18]$ 上的零延拓，$P_n$ 为上式有限和在乘 $\sigma$ 后的积分。全局转移行及其图册分别定义为

$$
F_y(z)=\frac{\operatorname{Cauchy}(L\sigma_y)(z)-P_{n,\theta}(w(z))}{\pi},
\qquad
G_y(e,z)=\frac{\operatorname{bank}(L\sigma_y,e,z)-P_{n,\theta}(w_e(z))}{\pi}.
$$

这里 $P_{n,\theta}=(1-\theta)P_n+\theta P_{n+1}$。轻区 $x\in[4,18]$ 上两侧的 $w_e$ 一致，故跳跃严格等于 $2i\,\sigma_y(x)$。重割线以上 $x>20$，有 $w_e(x)=-r(2c-x)$，而轻区密度已为零，故整个跳跃为零。`regularRow_physical` 对实 $t\le0$ 给出与 `RateFilter.row` 的恒等式。

[RateReconstruction.lean](../output/Froissart/RateReconstruction.lean) 的 `RegularRows.compressedRegion` 给出 `MatchesFilter` 两个区域所需的等式。`RegularRows.high_row` 从 [BoundaryEnergy.lean](../output/Froissart/BoundaryEnergy.lean) 的 `Family.high_absorption` 和同一对 $F,G$ 推出 `partialWave_im_row` 的输入。`compact_absorption` 与 `light_double_jump` 分别处理紧支撑区的吸收及双跳跃。此处尚未加入标量抬升。`RegularRows.family` 仍要求每行零延拓满足 `Cauchy.Regular`，且实际全图册具有能量 `TailEstimate` 与相同权重下的局部转移 Hölder 估计。两区域上的衰减只够用于椭圆估计，不能提供全部图册条件。这些前提由紧接的全图册估计提供。

## 全图册的正则性估计

以下推导补足 `RegularRows.family` 的两个输入。对应的全图册估计已经编译并经独立导入核验。在 `Deweighted` 的前提上增加 $f_y(4)=f_y(18)=0$，以及单独的空间模估计

$$
|f_y(x)-f_y(x')|\le M|x-x'|^{1/8},\qquad y\ge4.
$$

这两项在原稿的去权空间与轻密度延拓中有明确意义。只在最终构造解析振幅时降低一次正则性指数，不能将降阶估计代回每轮不动点迭代。

取 $\nu=1/16$。令 $u_y=L\sigma_y$，其中 $L$ 为轻区零延拓。对 $y\ge1$，有 $\|u_y\|_\infty\le M y^{3/2}$。在 $[4,18]$ 上 $D(x)\ge1$，故 $0\le p'(x)\le\kappa$。若 $y\ge4$ 且 $|x-x'|\le1$，中值定理给出

$$
|u_y(x)-u_y(x')|\le M y^{3/2}
  \frac{1+\kappa\log y}{(1+\log(y/4))^2}|x-x'|^{1/8}.
$$

分式小于 $3$。若 $|x-x'|\ge1$，使用两倍上确界。若一端在轻区外，将它投影到相邻的零值端点。故整个实轴上空间 $1/8$ 与 $\nu$ 两个指数均可取半范数常数 $3M y^{3/2}$。支撑长度为 $14$，于是得到 `Cauchy.Regular`。

若 $1\le y\le v\le2y$，记 $h=\log(v/y)$ 和 $\Delta=u_v-u_y$。`Deweighted.weighted_relative` 在 $\nu'=1/8$ 给出 $\|\Delta\|_\infty\le9M y^{3/2}h^{1/8}$。由 $2^{3/2}<3$ 与两行各自的空间估计，

$$
|\Delta(x)-\Delta(x')|\le M y^{3/2}
  \min\left(12|x-x'|^{1/8},\,18h^{1/8}\right)
 \le18M y^{3/2}|x-x'|^\nu h^\nu.
$$

令 $C_\nu$ 为 [CauchyHolder.lean](../output/Froissart/CauchyHolder.lean) 的 `factor ν`。利用 [CauchyBank.lean](../output/Froissart/CauchyBank.lean) 的 `bank_add`、`bank_smul` 与 `bank_bound`，对任意签名 $e$ 和转移 $z$ 有

$$
\begin{aligned}
\|\operatorname{bank}(u_y,e,z)\|&\le(3C_\nu/2+14)M y^{3/2},\\
\|\operatorname{bank}(u_v,e,z)-\operatorname{bank}(u_y,e,z)\|
 &\le(9C_\nu+126)M y^{3/2} h^\nu.
\end{aligned}
$$

由 `bank_holder`，同一闭半平面上的转移差常数至多 $3C_\nu M y^{3/2}$，指数仍为 $\nu$。

考虑重根多项式，记 $a_j(y)$ 为 `moment (σ y) (j−1)`。在两个能量的全部保留项中，

$$
1\le j\le n(v)+1\le8+\kappa\log y\le9y^{1/8}.
$$

最后一步使用 $\log y=8\log(y^{1/8})\le8y^{1/8}$。令

$$
C_* =14 \frac{2/d}{1-r_{18}}r_4^{-8}.
$$

因为 $y^{p(x)}r_x^{-\kappa\log y}=y^{P_0}$，每个矩的值和变化量满足

$$
|a_j(y)|\le C_* M y^{3/2},\qquad
|a_j(v)-a_j(y)|\le9 C_* M y^{3/2}h^{1/8}.
$$

取 $|w|\le1$，记 $P_y(w)=P_{n(y)}(w)+\theta(y)a_{n(y)+1}(y)w^{n(y)+1}$，其中 $P_{n(y)}$ 使用同一行的矩。则 $|P_y(w)|\le9 C_* M y^{13/8}$。比对 $v,y$，先固定 $v$ 的次数与插值，改变所有矩，支付至多 $81 C_* M y^{13/8}h^{1/8}$。再固定 $y$ 的矩，改变次数和插值。每个单元的斜率恰好为一个单项，故跨整数节点也至多支付 $\kappa h\,C_* M y^{3/2}$。总差不超过 $82 C_* M y^{13/8}h^\nu$。

对同一闭半平面的 $z,z'$，由 `smallRoot_holder` 和根的模上界，有 $|w_e(z)-w_e(z')|\le4|z-z'|^\nu$。再用 $|w^j-{w'}^j|\le j|w-w'|$ 和 $\sum_{j=1}^N j\le N^2$，得到

$$
|P_y(w_e(z))-P_y(w_e(z'))|
 \le324 C_* M y^{7/4}|z-z'|^\nu.
$$

综上，取

$$
C=\frac{(9C_\nu+126+82C_*)M}{\pi},\qquad
L=\frac{(3C_\nu+324C_*)M}{\pi}.
$$

由于 $7/4<2-\nu$，`TailEstimate.of_log_power` 给出能量估计常数 $C$。$y<4$ 时谱行恒为零，$y<1$ 时两个相邻能量的谱行同时为零。转移估计取 $L$ 即可，并且不依赖所选紧集。`Family.ofSeparate` 再将指数降至 $1/32$，故全域增长指数 $63/32<2$。这一推导只说明给定合适的实密度后如何验证正则性。它没有证明相位锥、不动点存在性或全部偏波酉性。

[RateGlobalLight.lean](../output/Froissart/RateGlobalLight.lean) 的 `Spatial` 用上述实函数的假设，`light_clamp` 用 Mathlib 的 `projIcc` 实现端点零延拓，`change_regular` 取较宽常数 $18$ 以便按 $|x-x'|\le h$ 分情况。[RateGlobalMoment.lean](../output/Froissart/RateGlobalMoment.lean) 中 `matched_moment_power` 的 $x$ 依赖指数完全消去，`bank_fixed_bound` 使用同一 Cauchy 模估计。[RateGlobalModes.lean](../output/Froissart/RateGlobalModes.lean) 的 `power_difference` 直接调用 Mathlib 的 `geom_sum₂_mul`，逐项求和得到 `modeMix_size`、`modeMix_relative` 和 `modeMix_transfer`。

[RateGlobal.lean](../output/Froissart/RateGlobal.lean) 将这些界合成为 `Spatial.family`。`Spatial.analytic` 与 `Spatial.crossing` 使用同一 `filteredAmplitude (weighted f)` 和 `filteredBanks (weighted f)`，`Spatial.high_projection` 给出后者所有偶偏波的精确吸收行公式。`Spatial.light_double_jump` 另外假设延迟谱支撑。若 $\|f\|\le M\varepsilon^2$，`chartCost_mul` 将 $C$ 从 `chartCost (M * ε^2)` 改写为 `chartCost M * ε^2`，因而可结合 [Rebuild.lean](../output/Froissart/Rebuild.lean) 与 [EllipseFilter.lean](../output/Froissart/EllipseFilter.lean)。这一部分仍是关于给定实谱输入的条件证明稿，单谱抬升和种子加入前的解析块本身不满足整题的全部要求。

## 固定延拓与相位

本节各证明已逐项编译。独立核验见 [进展](STATE.md)。它们针对 [原稿的固定球延拓](../input/manuscript/work/coupled-map.md#fixed-ball-majorant-and-buffer) 以及 [相位条件](../input/manuscript/work/elastic-phase.md#filter-boundary-in-a-cauchy-coordinate)。原稿相位单篇以 16 为示例，装配时使用 17。以 $q_y(x)$ 表示已去权的辅助行，$M$ 为事先固定的球半径，包含耦合因子。取

$$
S_c=(144/7+560/27)/2,\quad
C(x)=(\max(x,17)-17)^{1/8},\quad X(x)=\min(17,\max(4,x)).
$$

[RateSlice.lean](../output/Froissart/RateSlice.lean) 用 Mathlib 的 `Real.smoothTransition` 构造能量开关 $\chi$，在对数能量的 $[S_c,560/27]$ 过渡。取 $\theta(x)=1$ 直到 $35/2$，$x\ge141/8$ 时为零。平滑非负缓冲 $\psi$ 支撑于 $[282/16,286/16]$，在 $[283/16,285/16]$ 为一。这些函数有共同 Hölder 界 $K\ge1$。`Slice` 明确要求两端消失，包括 $4,18$，从而闭区间零延拓与截断到端点完全一致。

[RateExtend.lean](../output/Froissart/RateExtend.lean) 取

$$
B_y(x)=\theta(x)\big(q_y(X(x))+M C(x)\big),\qquad
f_y(x)=\chi(y)\big(B_y(x)+\Lambda M\psi(x)\big).
$$

辅助核支撑使 $q_y$ 在 $y\le560/27$ 整行消失，所以 $\chi(y)q_y=q_y$。这使实际光滑开关作用于整个括号，过渡区无需除以一个趋零的开关值。`Auxiliary.agree` 在闭核心 $[4,17]$ 上给出逐点相等。`majorant` 在 $[17,35/2]$ 上给出支配关系，包括 $x=17$。`spatial` 及 `extended_quarter` 分别给出空间 $1/8$ 与能量 $1/4$ 的界，常数为 $(2+2K+\Lambda K)M$，后一项使用独立的 `CoreQuarter` 假设。同半径两输入相减，`Auxiliary.difference` 只留下 $\theta(x)$ 乘截断后的输入差。

[RatePhaseCore.lean](../output/Froissart/RatePhaseCore.lean) 在原实变量完成 Cauchy 奇点消去。设 $u=r(x)$、$v=r(t)$、$t\le18$，$C_n(x,v)$ 为有限扣除多项式。记

$$
A_n(x)=\frac2d u^2\sum_{j<n}u^{2j},\qquad
J_n(t,x)=\frac{A_n(x)v}{1-vu}.
$$

`phase_cancellation` 给出

$$
u^n-v^n=(x-t)\left(u^n C_n(x,v)+v^n J_n(t,x)\right).
$$

由 $u^n c_{n+1}=2/d+A_n(x)$ 和 $A_{n+1}=u^2(2/d+A_n)$ 直接归纳，含对角 $x=t$。若 $f-a g=(x-t)H$，$H$ 可积，且 $f,g$ 各有正 Hölder 指数，则 `bank_cancel` 从竖直上侧极限和 $\lvert(x-t)/(x-t-i\delta)\rvert\le1$ 得 $\operatorname{bank}(f)-a\operatorname{bank}(g)=\int H$。两行指数可不同。这一步仅用于识别已有完整边界的值，原题要求的非竖直极限仍由整个图册保证。对 $\sigma(x)=a r(x)^n g(x)$，得到

$$
E_n(t+i0)=\frac{a r(t)^n}{\pi}
  \left(\operatorname{bank}(L g)(t+i0)+\int_4^{18}g(x)J_n(t,x)\,dx\right).
$$

[RatePhaseWeight.lean](../output/Froissart/RatePhaseWeight.lean) 对两个保留次数都取 $\delta=n-\kappa\log y$，$\beta_\delta(x)=r(x)^{-\delta}$。区间 $4\le\delta\le8$ 也覆盖二倍范围内的邻近能量。$1\le\beta_\delta\le W=r_4^{-8}$，空间 Lipschitz 常数至多 $8W$。上式中取 $a=y^{P_0}(1+\log(y/4))^{-2}\chi(y)$ 和 $g=\beta_\delta(B_y+\Lambda M\psi)$，精确恢复实际 $\sigma$。因 $J_n\in[0,(2/d)/(1-r_{18})^2]$，去除这一公共尺度后，基础部分即使带符号也只造成 $O(M)$ 的误差。

[RateReserve.lean](../output/Froissart/RateReserve.lean) 保留缓冲平台的长度 $1/8$ 和核下界 $1/14$，得到实部至少 $1/112$。令 $D\ge0$，$C_{\rm rsp}=C_{1/8}/2+14+14(2/d)/(1-r_{18})^2$，固定

$$
\Lambda=112\left(C_{\rm rsp}\,9W(2+2K)+\pi D W\right).
$$

于是 [RatePhase.lean](../output/Froissart/RatePhase.lean) 的 `Auxiliary.sector` 在闭核心上给出 $\operatorname{Re}E\ge D|\operatorname{Im}E|$，包括 $x=17$ 和开关两端。`feedback_sector` 与 `feedback_quadrant` 对真实 `Froissart.transferJump` 再使用正核心锥，以保证反射行实且非负。这些结论处理 $y>20$ 的双谱项。低转移区的总相位仍要结合种子、单谱抬升及各区间的正性。

## 去权后的高转移反馈

本节的高能反馈和同球差分已编译。沿用 [Profile.lean](../output/Froissart/Profile.lean) 的变量次序，$x\in[4,18]$ 是低通道，$y\ge4$ 是转移能量。状态在空间和对数能量分别取指数 $1/8,1/4$，反馈输入两个方向都取 $1/8$。这与 [原稿的权重和正则性讨论](../input/manuscript/work/weighted-regularity.md) 采用的混合范数路线不同。使用单独模估计还需要双线性核将状态的能量指数提升至 $1/4$，该提升不在本节的证明范围内。`physicalWeight y x` 为

$$
W(x,y)=y^{p(x)}(1+\log(y/4))^{-2}.
$$

在 [RateFeedbackWeight.lean](../output/Froissart/RateFeedbackWeight.lean) 中，取 $y\le v\le2y$，$h=\log(v/y)$。对两个能量的全部活跃次数 $n$，令 $\delta_y=n-\kappa\log y$，$g_y(x)=\beta_{\delta_y}(x)f_y(x)$。两处偏移量同时属于 $[4,8]$，指数变量的导数满足 $|\partial_\delta\beta_\delta|\le6r_4^{-8}$。若 `Spatial f M`、`LightQuarter f M` 成立，记 $W_*=r_4^{-8}$。则

$$
\|g_v-g_y\|_\infty\le2W_*M h^{1/4},\qquad
[g_y]_{1/8}\le9W_* M.
$$

对差的空间变化使用 $\min(h^{1/4},d^{1/8})\le h^{1/8}d^{1/16}$。`Spatial.strip_regular_difference` 对实际零延拓给出空间 $1/16$ 半范数常数 $18W_*M h^{1/8}$。因此前节的响应 $R_{n,y}(t)=\operatorname{bank}(L g_y)(t+i0)+\int g_y(s)J_n(t,s)\,ds$ 在固定次数上满足 $O(M h^{1/8})$ 的能量差估计。每一行单独使用空间指数 $1/8$，所以同一变量上的空间模仍是 $O(M d^{1/8})$，不需要额外假设矩形混合差。

[RateFeedbackKernel.lean](../output/Froissart/RateFeedbackKernel.lean) 和 [RateFeedbackMode.lean](../output/Froissart/RateFeedbackMode.lean) 处理反射项。令 $u=4-x-y$，$\rho=r(u)/r(x)$。剥除 $W(x,y)$ 后，单个次数的两个实际行组合为

$$
\frac{R_{n,y}(x)+\rho^n R_{n,y}(u)}{\pi\beta_{\delta_y}(x)}.
$$

有 $\rho\le r_0/r_4<1$，故对任意次数 $|\rho^n-\rho'^n|\le(1-r_0/r_4)^{-1}|\rho-\rho'|$。同时 $y r(u)\le1$，故 $n\ge1$ 时反射参数变化带来的 $|v-y|^{1/8}$ 由 $\rho(v,x)^n$ 吸收，代价至多 $r_4^{-1}h^{1/8}$。根差用恒等式 $2(t-s)r(s)r(t)=d(r(t)-r(s))(1-r(s)r(t))$ 估计，全程未限制自旋或取高能极限。

[RateFeedback.lean](../output/Froissart/RateFeedback.lean) 用同一 $n(y)$、$\theta(y)$ 跨格插值，得到 `highValue f y x`。分段线性插值的换格代价为 $O(Mh)$。若 $v>2y$，由 $\log(v/y)\ge1/2$ 直接使用两行的大小界。`Spatial.high_eq` 在 $y>20$ 给出原题面同一重构跳跃除以 $W$ 的结果。`high_zero` 在密度为零的行消去该贡献。

[RateDifference.lean](../output/Froissart/RateDifference.lean) 在同一球上使用完全相同的 $M,\Lambda$。若两个辅助输入之差只满足带符号的 `Auxiliary` 与 `CoreQuarter`，范数界为 $N$，实际去权延拓之差的 `Spatial` 与 `LightQuarter` 界均为 $(1+K)N$，没有缓冲系数。`Spatial.feedback_sub` 给出高反馈相减的恒等式。

## 紧转移反馈和拼接

本节的紧区及拼接已编译。每个积分能量 $b>Y=144/7$ 上，设 $\Delta_b(y)=G_b(+,y)-G_b(-,y)$。取的是完整复值图册的差。当 $y\in[18.5,20]$ 时，跳跃由重根多项式产生，不能替换成轻密度。$y>20$ 时它严格为零。在 $18,18.5,20$ 各端点均使用同一连续模，没有按支撑硬切割。

[RateLowKernel.lean](../output/Froissart/RateLowKernel.lean) 的 `Spatial.real_chart_space` 在实转移上保留原始 $1/8$ 指数。`jump_size` 与 `jump_space` 分别给出 $O(Mb^{7/4})$ 的上确界与空间 $1/8$ 半范数。令 $u=4-x-y$，则去权的平滑核为

$$
P(a,x,y)=W(x,y)^{-1}\left[\frac{x^2}{1-ax}+\frac{u^2}{1-au}\right].
$$

在 $a\in[0,1/20]$、$x\in[4,18]$、$y\in[4,40]$ 上两个分母至少为 $1/10,1$。`lowKernel_smooth` 和 Mathlib 的 `ContDiffOn.exists_lipschitzOnWith` 给出该紧盒上的统一上界和 Hölder 界。$y$ 的上端特意取到 40，使 $y\le20<v\le2y$ 时能在同一闭盒内比较。

[RateLowIdentity.lean](../output/Froissart/RateLowIdentity.lean) 用 `BoundaryEnergy` 中的 `Family.feedback`、`OffSpectrum.of_gap` 和 `Density.energy_of_offSpectrum` 得出

$$
\operatorname{lowValue}(f,y,x)=
 \frac{1}{2i\pi}\int_{b>Y} b^{-3}P(1/b,x,y)\,\Delta_b(y)\,db.
$$

其中 $b^{-3}$ 来自二次扣除。由 $b^{-3} b^{7/4}=b^{-5/4}$，[RateLow.lean](../output/Froissart/RateLow.lean) 用统一可积函数给出其上界和两个方向的差估计。若 $y\le v\le2y$ 且 $y\le20$，则 $v-y\le40\log(v/y)$。若 $y>20$，两处同时为零。大于两倍的能量比用上确界估计。

记 $Q_y(x)=\operatorname{sumValue}(f,y,x)=\operatorname{highValue}(f,y,x)+\operatorname{lowValue}(f,y,x)$。[RateSum.lean](../output/Froissart/RateSum.lean) 的接口与 [State.lean](../output/Froissart/State.lean) 所需反馈量的关系为

$$
\operatorname{transferJump}(\operatorname{filteredBanks}(\operatorname{weighted} f),x,y)
   = W(x,y)Q_y(x),\qquad 4\le x\le18,\quad y\ge4.
$$

`Spatial.sum_eq` 需要 `DelayedRows (weighted f) (144/7)`。`sum_size`、`sum_space` 和 `sum_energy` 给出共用常数 `sumCost * M`，其中 `sumCost = feedbackCost + 40 * lowCost`。能量差只要求 $y\le v$ 与 `LightQuarter f M`。`Spatial.sum_sub` 与 `delayed_sub` 用同一公式处理输入之差。因此不需在 $y=20$ 或 $Y$ 以指示函数重新定义反馈。该恒等式只处理双谱项，未包括种子和单谱项。

## 来源

* 参数、核和目标归一化来自 [原稿版本](../input/README.md)。原稿的变分上、下速率与本次固定椭圆路线分别保留。
* 直接引用 [Mathlib 的反双曲余弦求导](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Arcosh.lean) 及 [实幂渐近](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean)。[PaperLib 的 Arcosh](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/SpecialFunctions/Arcosh.lean) 增加了常用求导封装，所需实变量结论已在锁定 Mathlib 中。[OpenAI 的 ExteriorJoukowski](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Probability/SLE/Geometry/ExteriorJoukowski.lean) 处理上半平面与单位圆外部，未给出此处实区间的正多项式迭代或端点矩界。
* [TauCeti 乘积公式](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/RingTheory/Polynomial/ShiftedLegendre/Linearization.lean) 为 Apache-2.0。用原题面的 `aeval` 接上其 `eval/map` 表达。正系数的有限求和归纳与乘积步骤改编自并行单元 lean-102 的 `ScalarHull/Legendre.lean` 和 `ScalarHull/LegendrePositive.lean`，分别读取自 SHA-256 `8773501e6ac35bb193eba6a8128fc052faa384255811635a510535383bb59a36` 与 `120ace60f6e531e5465fb054bf5dda2105d2d75ec3e1c6e1055785600dcb6df7`。本单元允许任意有限支撑和混合奇偶性，不依赖 #102 的题面或其构建目录。
* 相位部分直接复用本单元 `Cauchy.Regular` 及 TauCeti 的 [Holder 扩张](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Topology/MetricSpace/Holder.lean)。[PaperLib 的 PerturbedSokhotski](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Complex/HilbertTransform/PerturbedSokhotski.lean) 要求的光滑性高于此处闭区间尖点的 Hölder 正则性。`bank_cancel` 改用精确消极点之后的有界收敛。平滑过渡、截断和分数幂不等式分别调用锁定 Mathlib 的 `SmoothTransition`、`Set.abs_projIcc_sub_projIcc`、`Real.rpow_add_le_add_rpow`。

## 核验

2026-12-12 UTC，锁定 Lean 4.37.0-rc1 与 Mathlib `31ce06ea`。03:05 的 [独立导入检查](../draft/RateCheck.lean) 覆盖速率、幂指数比较和固定椭圆合成，16 条声明各自只用 `propext`、`Classical.choice`、`Quot.sound`。03:25 前已分别编译 RateApprox、RateMarkov、RatePositive、RatePair、RateClosure、RateFactor。03:40 编译通过 RateMoment。03:50:10 编译通过 RateFilter，包含 539 行与全部实际谱行投影及统一高能余量。至此 11 个模块共 1960 行 Lean 源码含注释与空行，均已分别通过编译。检查日志 138.2 秒含等待外部共享锁的时间，另有本单元排队等待，不用它推算 CPU 时间或账号消耗。

03:50:55 收到 Owner 调低优先级的通知。此前在队的 [独立导入检查](../draft/RateProjectionCheck.lean) 退出码 143，无输出。主端在 04:14:19 通过 [Core.lean](verification/Core.lean) 统一补验了全部 20 条声明。[Core.log](verification/Core.log#L305) 第 305–324 行显示它们，包括 TauCeti 乘积定理、RateMoment 与 RateFilter 的实际波下界及合成，均只依赖标准三公理。其后八个关键类型也均已打印。04:35:46 主端编译通过 RateCompact，增加 321 行。12 个模块共计 2281 行。04:45:35 的 [紧能区统一检查](verification/Compact.log#L117) 覆盖 [原核验清单](../draft/RateCompactCheck.lean)，12 条公理核查只见标准三公理，6 个类型已打印。

解析延伸证明稿的依赖顺序为 `BoundarySeed` 与 `RateFilter` 之后的 `RateAnalytic`，随后 `RateInterpolation`。`RateWeight` 及 `RateCauchy` 为两个独立分支，后者还需 `CauchyJump`。`RateReconstruction` 需 `RateCauchy` 和 `BoundaryEnergy`。五个模块在 05:02–05:08 UTC 已编译，传递公理及类型见 [Rapidity](verification/Rapidity.log)。两分支汇合后按 `RateGlobalLight`、`RateGlobalMoment`、`RateGlobalModes`、`RateGlobal` 的顺序推进。四个全图册模块于 05:10–05:12 UTC 已逐项编译。另有 [独立核验](verification/Kernel.log) 覆盖上述全图册模块及 `RateSlice`、`RateExtend`。上述证明稿都没有替代题面的 `exists_froissart_amplitude`。

后续反馈模块的依赖顺序为

1. `RateGlobal → RateSlice → RateExtend → RatePhaseCore → RatePhaseWeight → RateReserve → RatePhase`，末项另依赖 `Projection`。
2. `RatePhase → RateFeedbackWeight → RateFeedbackKernel → RateFeedbackMode → RateFeedback → RateDifference`。
3. `RateDifference → RateLowKernel → RateLowIdentity → RateLow → RateSum`。

05:36 UTC 上述三个阶段的模块均已在原锁版项目中逐项编译。核查清单包括 `bank_cancel`、`Auxiliary.feedback_quadrant`、`Spatial.strip_regular_difference`、`Spatial.high_eq`、`Spatial.sum_eq` 和 `Spatial.sum_sub`。这些结果在同一状态与延拓下成立。它们没有给出原题种子，不能计为整题核验。
