# 从固定种子构造整族试探映射

[TrialBridge.lean](../output/Froissart/TrialBridge.lean) 已于 2026-12-12 05:47 UTC 通过 Lean。它将 [耦合映射的 S 波消去与压缩映射](../input/manuscript/work/coupled-map.md#s-wave-elimination-with-a-prescribed-positive-defect) 接到 [存在性原稿的耦合固定点](../input/manuscript/output/existence-proof.md#coupled-fixed-point)。[完整类型与前提](REDUCTION.md) 对应 [独立检查](verification/SeedReduction.log#L1236)，整题尚缺种子。

## 条件与结论

`Froissart.Model.exists_of_seed a d` 的结论与 [ModelFixed](../output/Froissart/ModelFixed.lean) 的 `exists_of_trials` 一致，包括同一振幅及其边值的 `Admissible` 与所有充分大能量的截面上下界。该归约仍需两项种子输入。

* [ModelExistence](../output/Froissart/ModelExistence.lean) 的 `a : Seed A H B K c b`。这里包含种子的解析性和延拓、`SeedInput`、阈值实部正性、全部偶波在 17 以上的严格吸收、早期统一下界以及正的前向极限等。
* `d : SeedRegular B` 把同一未缩放种子的三项数据与其边值联系起来。`F : Profile.Input` 满足 `Profile.Identifies F B`，即去权输入重乘物理权重后给出真实转移跳跃。`b e : standard.Data` 属于 $[4,35/2]$ 上的 $C^{1/8}$，在整个闭带上满足 $\operatorname{Re}a_0[B]=v b$ 和 $v^2e=\operatorname{Im}a_0[B]$，其中 $v=\sqrt{(s-4)/s}$。两条等式在阈值也按乘法书写。一般存在某个正 Hölder 指数的边值条件尚不足以直接提供这三项数据。

较一般的 `exists_of_seed_with_kernel` 还用到 [State](../output/Froissart/State.lean) 的 `hQ : Profile.Realizes Q`。要求有界实双线性算子在对角线上满足阈值零值和实际二次积分核恒等式。[Profile](../output/Froissart/Profile.lean) 的输入在转移和对数能量上均取 $1/8$，状态则分别取 $1/8,1/4$。[KernelRealization](../output/Froissart/KernelRealization.lean) 已证明该对象无条件存在，故 `exists_of_seed` 的接口不再含有核的前提。

## 常数的次序

先由 `d.F` 和 $Q$ 取 $r=1+\|F\|$ 与 $R=8(1+\|Q\|)r^2$。由 [RateSlice](../output/Froissart/RateSlice.lean) 的 `Rate.exists_maskBound` 取 $J$，令 $\Lambda=\operatorname{bufferSize}(J,0)$。`SeedRegular.cost` 取 $1$ 与下列七项的最大值为 $L$。

| 界 | 固定系数 |
| --- | --- |
| $\|\varepsilon e\|$ 的一次项 | $\|e\|$ |
| $\|b_q-\mathcal T d_q\|$ 的一次项 | `trialRealCost d.b Q r J` |
| $\|d_q\|$ 的二次项 | `TrialImag.trialCost J Λ` 乘 $R$ |
| 去权双谱跳跃的二次项 | `Profile.trialJumpCost J Λ` 乘 $R$ |
| $b_q$ 的差分 | `TrialReal.trialLip J` |
| $d_q$ 的差分 | `TrialImag.trialLip J` |
| 去权跳跃的差分 | `Profile.trialJumpLip J` |

这些常数均在选取 $\varepsilon,q$ 前固定。对 $0\le\varepsilon\le1$，同一试探球中两个状态共用 $M=R\varepsilon^2$ 与 $\Lambda$，不以各自的范数调整延拓。初始范围 $R_0=1$ 仅给出数据适用区间。[ModelFixed](../output/Froissart/ModelFixed.lean) 再结合符号条件和 [ScalarCoupled](../output/Froissart/ScalarCoupled.lean) 的压缩条件缩小耦合区间。

## 实际试探数据

令 $f_q=$ `Model.profile Q r J ε q`，$\sigma_q=$ `Rate.weighted f_q`。对任意同球同锥输入，`SeedRegular.trial` 在仅需种子 `HasBankValues` 的层次构造 [ModelFixed](../output/Froissart/ModelFixed.lean) 所用的全部字段。

* [TrialRealModel](../output/Froissart/TrialRealModel.lean) 给出 $b_q=\varepsilon b+\operatorname{TrialReal.b}(f_q)$，并控制 $b_q-\mathcal T d_q$。[TrialImagState](../output/Froissart/TrialImagState.lean) 给出 $d_q=\operatorname{TrialImag.data}(f_q)$。用 `reserve_smul` 和 `trialReal_background` 得
  $$
  a_0[\varepsilon B+\operatorname{filteredBanks}(\sigma_q)]
   =v b_q+i v^2(\varepsilon e+d_q).
  $$
* [TrialJump](../output/Froissart/TrialJump.lean) 给出 $G_q=$ `Profile.trialJump M J Λ q`。基础输入为 $\varepsilon F+G_q$，范数至多 $r\varepsilon+L\varepsilon^2$。种子在两状态的差中精确消去。
* [ScalarInput](../output/Froissart/ScalarInput.lean) 的固定有界算子 $U$ 与 `identifies_sum` 对每个 $Z$ 将 $\varepsilon F+G_q+UZ$ 识别为 $\varepsilon B+\operatorname{Model.trace}(\sigma_q,Z)$ 的去权转移跳跃。标量修正进入同一振幅及其二次更新。

由此直接给 `exists_of_trials` 的 `hT` 传入这族构造。该步骤无需另给试探族、锥不变性或固定点。具体种子及其正则数据见[光学分量](OPTICAL.md)和[真实剖面](TRANSFER.md)。

## 复用范围

本层复用 [实部](TRIAL-REAL.md)、[虚部](TRIAL-IMAG.md)、[双谱反馈](TRIAL-JUMP.md) 及 [单谱反馈](SCALAR-INPUT.md) 的专用接口。已有 `ScalarInput.identifies_sum` 可一次完成三项物理跳跃的合并，故只添加组合逻辑和常数上界。未新增外部代码、依赖版本或许可。上游来源与许可沿用 [SCALAR](SCALAR.md) 和 [BOUNDARY](BOUNDARY.md) 的记录。

## English summary

The checked reduction constructs every trial map from three unscaled seed profiles. The ball coefficient, buffer, seven uniform bounds and scalar input operator are fixed before the state is evaluated. The same trace enters the S wave and the transfer jump for every scalar correction. The remaining hypotheses are an analytic seed with the quantitative estimates and its three regular profiles. The kernel realization has been proved separately.
