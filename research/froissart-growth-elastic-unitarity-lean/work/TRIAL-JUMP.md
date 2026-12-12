# 试探球上的双谱反馈

[TrialJump.lean](../draft/TrialJump.lean) 是未编译证明稿。目标是把 [去权反馈](RATE.md#紧转移反馈和拼接) 打包为 `Froissart.Profile.Input`。这里只处理同一个双谱修正的实际转移跳跃。种子项和单谱抬升项在装配时分别加入。文件不导入 `Trial`、`ModelFixed`、`TrialReal` 或 `TrialImag`。

## 映射

取 $x\in[4,35/2]$、$z\in[0,\infty)$、$y=4e^z$。设 $q$ 属于 `Profile.cone`，$\|q\|\le M$，固定的延拓参数满足 `Rate.MaskBound K` 和 $0\le\Lambda$。原稿位置为 [耦合映射的固定球延拓与反馈](../input/manuscript/work/coupled-map.md#bounded-feedback-on-the-exact-space)。本稿使用 `Profile.State` 的两个单变量指数，空间为 $1/8$，对数能量为 $1/4$。`Profile.Input` 在两方向都取 $1/8$。

设 $f_q=$ `Profile.data M Λ q`，$\sigma_q=$ `Profile.rows M Λ q`。取 $Cq=$ `Profile.trialJump M K Λ q`，则 `trialJump_read` 给出的函数值为

$$
(Cq)(x,z)=\operatorname{Rate.sumValue}(f_q,4e^z,x).
$$

`sum_bounds` 使用 `Rate.Spatial.sum_size`、`sum_space` 和 `sum_energy`。对能量次序分两种情形，由 `variableTime_dist` 和 `variableTime_energy` 得到 $\lvert\log(y/y')\rvert=|z-z'|$。`Bounds.pack` 将两条单变量估计装入同一个雪花距离的乘积空间。因此 `Profile.lift` 的乘数精确消去去权所用的 $W(x,y)$。`trialJump_lift` 的结论为

$$
W(x,y)(Cq)(x,\log(y/4))
 = \operatorname{transferJump}(\operatorname{Rate.filteredBanks}(\sigma_q),x,y),
\quad
W(x,y)=y^{p(x)}(1+\log(y/4))^{-2}.
$$

此式针对所有 $y\ge4$，包括重割线、支撑间隙及阈值 $x=y=4$。`trialJump_identifies` 将它限制到 `Profile.Identifies` 要求的开下端。为适配 `State → Input` 的全定义类型，在球和正锥之外或掩码参数不满足条件时，将映射值取零。下述范数及 Lipschitz 估计均只用于给定的同一闭球与锥。

## 范数及同球差分

令 $S=$ `Rate.sumCost`，$A(K,\Lambda)=2+2K+\Lambda K=$ `Rate.extensionCost K Λ`。`Bounds.norm` 将两个方向共用的界乘以 $3$，其中上确界占一份，乘积距离的 Lipschitz 半范数占两份。得到

$$
\begin{aligned}
\|Cq\|&\le 3S A(K,\Lambda)M,\\
\|Cq-Cq'\|&\le 3S(1+K)\|q-q'\| \\
&\le 3S A(K,\Lambda)\|q-q'\|.
\end{aligned}
$$

这三个声明依次为 `trialJump_bound`、`trialJump_lip`、`trialJump_lip_common`。`trialJumpCost K Λ` 是 $3S A(K,\Lambda)$，`trialJumpLip K` 是 $3S(1+K)$。

差分证明没有假设 $q-q'$ 在锥内。`auxiliary_sub` 只对两个输入分别使用支撑等式，差的大小与两个单变量模直接来自 `Profile.point`、`Profile.ofTransfer_space`、`Profile.ofTransfer_time` 作用于 $q-q'$。在同一个 $M,\Lambda$ 下，固定主项和缓冲恰好消去。`spatial_sub hc hq hc' hq' hK Λ`、`stronger_sub hc hq hc' hq' hK Λ` 共享同一个实函数

$$
(y,x)\longmapsto f_q(y,x)-f_{q'}(y,x)
$$

和同一个常数 $(1+K)\|q-q'\|$。`Rate.Spatial.sum_sub` 同时处理高转移与全部紧转移项，`Profile.read_ext` 将打包后的相减等同于打包后的真实差分。没有分别取范数再将 $M$ 当作输入距离。

## 装配位置

在 [ModelFixed.lean](../draft/ModelFixed.lean) 的试探区域，取 $M=$ `Scalar.Coupled.ballCoeff Q r * ε^2`，$K=J$，$\Lambda=$ `Rate.bufferSize J 0`。若 $q$ 属于 `region Q r ε cone`，则 `hc` 用 `hq.1`，范数假设用 `Metric.mem_closedBall_zero_iff.mp hq.2`。所需 $L$ 对双谱项只要同时盖过 `trialJumpCost J Λ * ballCoeff Q r` 和 `trialJumpLip J`。此时双谱反馈为 $O(\varepsilon^2)$，两态差的界独立于耦合。若另有已识别的种子输入 $F_B$ 且 $\|F_B\|\le r$，则试探基项可取 $\varepsilon F_B+Cq$。其大小来自三角不等式，差分中种子完全消去。真实标量映射 $U$ 与实际种子输入的构造仍由其他模块处理。

## 复用与核验

本稿只导入 `Froissart.State` 和 `Froissart.RateSum`。直接复用 [Profile.lean](../output/Froissart/Profile.lean) 的打包、范数、时间坐标及外延相等引理。底层 `PaperLib.LipschitzSum.sub_apply` 来自 [ScalarSum.lean](../output/Froissart/ScalarSum.lean) 中保留的 [GDM PaperLib SumNorm](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/FunctionSpace/LipschitzSpace/SumNorm.lean)，版本和 Apache-2.0 来源见 [SCALAR.md](SCALAR.md)。本地检索没有第二份把 `Rate.sumValue` 接到该双谱试探映射的实现。

2026-12-12 UTC，[Profile 的既有审计](verification/Scalar.log#L68) 中，`Bounds.norm`、`Bounds.unpack`、`read_ext`、`ofTransfer_space`、`ofTransfer_time` 和相关能量变量引理只依赖 `propext`、`Classical.choice`、`Quot.sound`。这份记录未覆盖 `TrialJump`。当前新增证明稿 193 行，含注释及空行。本端按统一调度未运行 Lean、Lake 或 Comparator，不据此声称整题已证明。依赖齐备后应由主端检查 `spatial_sub`、`stronger_sub`、`trialJump_lift`、`trialJump_identifies`、`trialJump_bound`、`trialJump_lip` 和 `trialJump_lip_common` 的类型及传递公理。
