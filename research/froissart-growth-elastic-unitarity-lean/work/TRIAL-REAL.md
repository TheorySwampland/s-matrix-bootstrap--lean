# 双谱试探项的 S 波实部

[TrialReal.lean](../output/Froissart/TrialReal.lean) 538 行，05:39:16 UTC 编译通过。[TrialRealModel.lean](../output/Froissart/TrialRealModel.lean) 接入试探函数。05:46:37 UTC 已编译，见 [核验记录](verification/SeedReduction.log)。

## 对应的数学步骤

对应 [耦合映射稿的 S 波消去](../input/manuscript/work/coupled-map.md#s-wave-elimination-with-a-prescribed-positive-defect) 与 [有限能裕量](../input/manuscript/work/finite-energy-margin.md)。实部数据属于 [标准窗口](../output/Froissart/ScalarOperator.lean) 的 `standard.Data`，即 $H=35/2$、$\mu=1/8$ 的有界 Hölder 空间，使用上确界与最优半范数之和。

令 $Y=144/7$，$B_f=\operatorname{filteredBanks}(\operatorname{weighted} f)$，$t_s(z)=(s-4)(z-1)/2$。对 `Rate.Spatial f M` 和 `Rate.DelayedRows (Rate.weighted f) (144/7)`，已编模块直接构造
$$
b_f(s)=\tfrac14\operatorname{Re}\int_{-1}^{1} B_f(s+i0,t_s(z))\,dz,
\qquad
\operatorname{Re}a_0[B_f]\,(s)=\sqrt{\frac{s-4}{s}}\,b_f(s).
$$
在 $s=4$ 也用角平均，故 $b_f(4)=\operatorname{Re}B_f(4+i0,0)/2$。用原偏波除以相空间因子会漏掉该端点值。

## 固定指数的估计

1. 对所有 $s\in[4,35/2]$ 和 $z\in[-1,1]$，三个实坐标 $s,t_s(z),t_s(-z)$ 都在 $[-18,18]$。取同一个 $z$ 时，三个坐标的变化各至多为 $|s-s'|$。在任意有序方向上，延迟支撑使能量极点与谱隔开。`piece_integral` 使用 [BoundaryEnergy](../output/Froissart/BoundaryEnergy.lean) 的 `OffSpectrum.of_gap` 和倒数变量的普通积分恒等式，逐项得到
   $$
   \operatorname{piece}_f(x,t)=\int_Y^\infty
     y^{-3}\frac{x^2}{1-x/y}\,E_f(y,+,t)\,dy.
   $$
   $E_f$ 是同一滤波行的真实上侧图，已包含转移变量 Cauchy 归一化。能量变量的 $1/\pi$ 在六个方向合并时一次乘入。
2. 写 $P_a(x)=x^2/(1-ax)$，$0\le a\le1/20$。分母至少为 $1/10$，所以 $|P_a(x)|\le3240$。差的分子为 $(x-x')(x+x'-axx')$，第二因子绝对值至多为 $60$，故 Lipschitz 常数可取 $6000$。距离超过 $1$ 时用两个上确界，得到统一的 $1/8$-Hölder 常数 $6500$。
3. [RateGlobal](../output/Froissart/RateGlobal.lean) 的 `Spatial.global_size` 给出 $A M y^{7/4}$ 的图上界，$A=\operatorname{chartCost}(1)$。[RateLowKernel](../output/Froissart/RateLowKernel.lean) 的 `Spatial.real_chart_space` 给出 $D M y^{7/4}|t-t'|^{1/8}$ 的实轴增量界，$D=\operatorname{realChartCost}(1)$。后者用 [RateGlobalLight](../output/Froissart/RateGlobalLight.lean) 的实密度端点延拓及 [CauchyBank](../output/Froissart/CauchyBank.lean) 的保指数估计。全域 `Family` 中的 $1/32$ 只用于确认边值确属同一振幅。本稿的 $1/8$ 来自上述单独的实轴估计。
4. 因 $y^{-3}y^{7/4}=y^{-5/4}$，可复用 [RateLow](../output/Froissart/RateLow.lean) 的可积权重。写
   $$
   C=\frac{6}{\pi}\,6500(A+D)\int_Y^\infty y^{-5/4}\,dy.
   $$
   `sample_size`、`sample_dist` 的上界分别为 $CM$ 和 $CM|s-s'|^{1/8}$。角积分长度 $2$ 与因子 $1/4$ 使两项各贡献 $CM/2$，故 `TrialReal.norm_le` 的目标为 $\|b_f\|\le CM$。
5. [RateLowIdentity](../output/Froissart/RateLowIdentity.lean) 的 `Spatial.chart_sub` 在同一点和相同滤波次数对图做差。经绝对可积性、同六个有序对以及角平均得到 `b_sub`。若差本身满足 `Spatial (fun y x => f y x - g y x) L`，则 $\|b_f-b_g\|\le CL$。两行均满足延迟条件时，`delayed_sub` 给出差的同一条件。这里无须两行或差为非负。

## 试探映射接口

| 文件及命名空间 | 入口 | 内容 |
| --- | --- | --- |
| [TrialReal](../output/Froissart/TrialReal.lean)，`Froissart.TrialReal` | `b`、`wave_re`、`b_threshold`、`norm_le`、`exists_profile` | 只用同一 `Spatial` 输入和谱延迟，输出固定 $1/8$ 空间上的同一实部函数与范数界 |
| 同上 | `b_sub`、`sub_norm_le`、`wave_sub` | 分别为函数的精确差、范数界、差分边值的原偏波实部 |
| [TrialRealModel](../output/Froissart/TrialRealModel.lean)，`Froissart.TrialReal` | `trial`、`trial_bound`、`trial_lip`、`trial_wave` | 输入 [State](../output/Froissart/State.lean) 的 $q$，共用球半径 $M$ 和缓冲参数 $\Lambda$。由 [TrialJump](../output/Froissart/TrialJump.lean) 的 `Profile.spatial_sub` 和 [RateDifference](../output/Froissart/RateDifference.lean) 的 `Auxiliary.diff_spatial`，得到与 $\Lambda,M$ 无关的常数 `trialLip J = cost * (1 + J)` |
| 同文件，`Froissart.Model` | `trialReal Z Q r J ε q` | [ModelFixed](../output/Froissart/ModelFixed.lean) 中拟采用的 $b(q)=\varepsilon Z+b_{\mathrm{profile}(q)}$。$Z$ 是未乘 $\varepsilon$ 的种子实部数据 |
| 同上 | `trialReal_bound Z hJ hε hq`、`trialReal_lip Z hJ hq hq'` | 在 $0\le\varepsilon\le1$ 上用 [TrialImagState](../output/Froissart/TrialImagState.lean) 的 `center_bound` 控制 $\|b(q)-T d(q)\|$。同球差分中种子与固定缓冲均消去 |
| 同上 | `trialReal_background hB hZ hJ hq he` | 复用 [TrialImag](../output/Froissart/TrialImag.lean) 的 `background`，以 `TrialImag.data (profile Q r J ε q)` 为 $d(q)$，在真实组合迹 $\varepsilon B+B_{\mathrm{profile}(q)}$ 上给出实部、虚部两项 |

设 $M_0=\operatorname{ballCoeff}(Q,r)$，$\Lambda=\operatorname{bufferSize}(J,0)$。由 [RateExtend](../output/Froissart/RateExtend.lean) 的延拓界，双谱实部的大小至多为 $C\,\operatorname{coreSize}(Q,r,J)\varepsilon^2$。在标量中心的估计中可取
$$
L_b=\|Z\|+C\,\operatorname{coreSize}(Q,r,J)
       +\|T\|\operatorname{TrialImag.trialCost}(J,\Lambda)M_0.
$$
这是 `Model.trialRealCost Z Q r J`。`TrialReal.trialLip J` 是 $b$ 的差分常数。与其他分量统一的常数见[试探族](TRIAL-BRIDGE.md)。

## 复用与核验

* 复查本机三家查重记录与缓存公开 Lean 源码，未发现能直接给出本题六方向滤波修正实部的声明。沿用本单元 [ScalarHolder](../output/Froissart/ScalarHolder.lean) 对 Mathlib Snowflaking 和 PaperLib 的实现，以及 [ScalarCompletion](../output/Froissart/ScalarCompletion.lean) 原有的角投影方法。其 `exists_real_profile` 只保证某个可用指数，本处重新给出指定指数与常数的估计。版本与许可见 [SCALAR](SCALAR.md) 和 [BOUNDARY](BOUNDARY.md)。两稿没有新增外部代码或依赖仓。
* [统一记录](STATE.md) 标明实部投影和上层合成各自的核验范围。
* `trialReal_background` 还需要种子的 `hB : HasBankValues A B`，满足 $\operatorname{Re}a_0[B]=vZ$ 的 $Z\in C^{1/8}$ 及对应等式 `hZ`，和满足 $v^2e=\varepsilon\operatorname{Im}a_0[B]$ 的 `he`。`AngularBound.wave` 可在已知种子真实角行的 $1/8$ 界时构造 $Z$。题面只保证存在某个正 Hölder 指数，不能直接充当所需的定量种子条件。其余试探分量、固定点和所有偏波酉性由别处验证。

## English summary

The real projection evaluates each ordered reconstruction on the physical window as an ordinary integral above the delayed support. A real-axis estimate at exponent $1/8$ and an integrable $y^{-5/4}$ envelope preserve the exact exponent required by the scalar Banach space. Averaging at fixed scattering angle supplies the threshold value without dividing by the vanishing phase-space factor. The difference estimate uses the same trial ball and buffer at both inputs. The seed profiles and the remaining trial equations are separate inputs.
