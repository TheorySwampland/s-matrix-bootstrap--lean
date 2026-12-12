# 试探双谱项的零波虚部

[TrialImag](../draft/TrialImag.lean) 和 [TrialImagState](../draft/TrialImagState.lean) 是未编译证明稿。它们构造 [ModelFixed](../draft/ModelFixed.lean) 中 `Trial.d` 所需的标量函数。取值用实际双谱上边值的零波虚部确定。两稿均位于 `Froissart.Model.TrialImag`，不导入 `ModelFixed`。本节对应 [原稿的耦合映射](../input/manuscript/work/coupled-map.md) 和 [低波减除公式](../input/manuscript/work/elastic-low-wave.md)。

## 对应关系

令 $H=35/2$，$Y=144/7$，$v(s)=\sqrt{(s-4)/s}$，$a=s-4$。取去权数据 $f$，记 $\sigma_y(x)=\operatorname{weighted}(f,y,x)$。令 $B_f$ 为 `Rate.filteredBanks (Rate.weighted f)`。在 $s\in[4,H]$ 与 $4-s\le t\le0$ 上，[RateReconstruction](../output/Froissart/RateReconstruction.lean) 的 `RegularRows.compact_absorption` 给出

$$
\Im B_f(s,t)=\frac1\pi\int_Y^\infty
  \sigma_y(s)\big[K_2(y,t)+K_2(y,4-s-t)\big]\,dy,
\qquad K_2(y,t)=\frac{t^2}{y^2(y-t)}.
$$

这里 $H<18<Y$，故全带都在该定理的有效范围内。其核 `Reconstruction.realKernel` 和 [ScalarSubtraction](../output/Froissart/ScalarSubtraction.lean) 中的 `Scalar.Subtraction.kernel` 具有同一表达式。两个变量按能量 $y$、固定外能量 $s$ 的次序送入实密度。两项使用同一上边值与同一实谱行。

`RowBound.im_profile` 用已证实的换序与角平均，消去转移积分。记

$$
m(a,y)=\int_0^1\frac{\theta^2}{1+a\theta/y}\,d\theta,
\qquad J_2(a,y)=\frac{a^2}{y^3}m(a,y).
$$

`data_value` 所用的标量函数为

$$
d_f(s)=\int_Y^\infty \sigma_y(s)\frac{s v(s)(s-4)}{\pi y^3}m(s-4,y)\,dy.
$$

由于 $s v(s)(s-4)=\sqrt{s}(s-4)^{3/2}$，这正是原稿中的归一化。由 `wave` 得到的目标等式为

$$
\Im a_0(B_f;s)=\frac{v(s)}{\pi}\int_Y^\infty \sigma_y(s)J_2(s-4,y)\,dy
=v(s)^2 d_f(s).
$$

全过程保留 $s=4$。在阈值处不作除法，`at_threshold` 给出 $d_f(4)=0$。`value_nonneg` 单独使用谱密度在 $y>20$ 时非负这一前提，直接从积分得到 $d_f\ge0$。对有符号差分不施加非负性。

## 正则性与常数

`Rate.Spatial f M` 提供空间 $1/8$-Hölder 估计。[RateGlobalLight](../output/Froissart/RateGlobalLight.lean) 中的 `Spatial.weighted_holder` 允许取到端点 $1/8$。对 $y\ge4$，其 `damping_derivative_cost` 已给出

$$
\frac{1+\kappa\log y}{(1+\log(y/4))^2}\le3.
$$

因此求 $y^{p(x)}$ 对 $x$ 的变化量产生的对数因子由原权重吸收。取能量幂 $P=3/2$ 即可，保留 $2-P=1/2$ 的余量。限制到 $[4,H]$ 后，对每个 $y>Y$ 有

$$
\|\sigma_y\|_\infty\le M y^P,\qquad
[\sigma_y]_{1/8}\le3 M y^P,\qquad
\|\sigma_y\|_{\mathrm{standard.Data}}\le4 M y^P.
$$

`slice` 通过 [ScalarHolder](../output/Froissart/ScalarHolder.lean) 的 `ofBounds` 把这两个界装入和范数。底层沿用已移植的 [PaperLib 和范数](../output/Froissart/ScalarSum.lean)，来自 Google DeepMind [formal-papers 6fbdced1](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/FunctionSpace/LipschitzSpace/SumNorm.lean)，[Apache-2.0 许可](../output/vendor/PaperLib.LICENSE) 和裁剪记录见 [SCALAR](SCALAR.md)。为在整个实轴上定义辅助行，能量实参取 $\max(1,y)$。在实际积分域 $y>Y$ 上这不改变任何取值。

对于固定 $s$，`weighted_continuous` 从 [BoundaryEnergy](../output/Froissart/BoundaryEnergy.lean) 的 `Family.transfer_density` 取得压缩跳跃函数的连续性。若 $j_s(y)$ 是该滤波行的未归一化跳跃，则 $y^2(\operatorname{compress} j_s)(1/y)=j_s(y)$ 对 $y>0$ 成立。再用 `RegularRows.light_jump` 得到 $j_s(y)=2i\sigma_y(s)$。这证明逐点标量行在正能量上的连续性，足以给出 `RowBound.measurable`。没有使用取值于整个 Hölder 空间的强可测性假设。

将 $4M$ 和 $P$ 代入 `RowBound.profile_norm`，稿件给出的固定常数为

$$
C_d=\frac{4H^2}{\pi}\left(\frac53+\frac H4\right)
     \frac{Y^{P-2}}{2-P}.
$$

`bound` 的右端为 $C_d M$。`data` 对存在 `Spatial` 见证的输入选择一个界来打包，`data_eq` 以逐点外延证明所有有效见证给出同一元素。不存在见证时取零，仅用于把映射写在整个环境空间上。

## 差分与试探态

`data_sub` 在能量积分前作差，利用权重对谱线性和 `RowBound.profile_sub` 得到 $d_f-d_g=d_{f-g}$。若 $f-g$ 具有 `Spatial` 常数 $L$，则 `sub_bound` 给出 $\|d_f-d_g\|\le C_d L$。`wave_sub` 的左端取两个原始边值函数之差的真实偏波。

设两个输入属于同一个支撑锥与半径 $M$ 的闭球。固定 $K$ 为 `Rate.MaskBound` 的常数，$\Lambda\ge0$ 为同一个缓冲系数。用 [TrialJump](../draft/TrialJump.lean) 的 `Profile.spatial_sub` 以及 [RateDifference](../draft/RateDifference.lean) 的 `Auxiliary.diff_spatial`，两个试探态的固定缓冲项在作差时完全消去。写 $d(q)=\operatorname{trial}(M,\Lambda,q)$，则

$$
\|d(q)\|\le C_d\operatorname{extensionCost}(K,\Lambda) M,
\qquad
\|d(q)-d(q')\|\le C_d(1+K)\|q-q'\|.
$$

`trial_wave` 通过 [RateExtend](../output/Froissart/RateExtend.lean) 的 `delay_target` 取得 $Y$ 以下支撑为零的条件。`trial_nonneg` 通过 [State](../output/Froissart/State.lean) 的 `Profile.reconstruct` 取得谱非负性。这里无需额外使用四分之一阶对数能量估计，因 [ScalarSubtraction](../output/Froissart/ScalarSubtraction.lean) 的行积分只需标量求值可测。

在 `Model.Trial` 中可取 `d := TrialImag.trial (ballCoeff Q r * ε^2) (Rate.bufferSize J 0)`。相应的 `trial_bound_scaled`、`trial_lip` 和 `trial_background` 分别处理大小、差分和零波方程。最后一个接口只再要求种子的原始边值、保留项 $e$ 的等式和背景实部 $b$ 的等式。若 $0\le\varepsilon\le1$ 且 $\|b\|\le L_b\varepsilon$，`center_bound` 给出

$$
\|b-\mathcal T d(q)\|\le
\left(L_b+\|\mathcal T\|\operatorname{trialCost}(K,\Lambda)R\right)\varepsilon
\quad\text{当}\quad M=R\varepsilon^2.
$$

## 核验与缺口

截至 2026-12-12 05:10 UTC，本端遵照主端调度要求未启动 Lean、Lake 或 Comparator。仅进行了源码和接口核对。[既有标量核验记录](verification/Scalar.log#L287) 列出 `RowBound.profile_norm`、`profile_zero`、`profile_sub` 和 `im_profile` 的真实类型，[其传递公理记录](verification/Scalar.log#L354) 仅列 `propext`、`Classical.choice` 和 `Quot.sound`。这些记录不覆盖新稿。

先需核验 `RateGlobal` 及其依赖，再核验 `TrialImag`。状态接口另依赖 `TrialJump`。两份稿件进入输出树后，[TrialImagCheck](../draft/TrialImagCheck.lean) 可核查 24 个主要类型和 33 个公开定理的传递公理。该检查尚未运行。新稿未建立独立的背景实部、种子保留项、其余试探数据、非线性核映射或整题存在性。
