# 单谱项的实际反馈算子

## 接口

[ScalarInputCore.lean](../output/Froissart/ScalarInputCore.lean) 在 `Froissart.ScalarInput` 中构造 `U : Scalar.Window.standard.Data →L[ℝ] Profile.Input`。依赖 `Profile`、`Rate`、`ScalarOperator` 和 Mathlib，不依赖试探态、耦合常数、闭锥或双线性核。`weighted_U` 的类型已经展开物理权重。

[ScalarInput.lean](../output/Froissart/ScalarInput.lean) 再导入 [State.lean](../output/Froissart/State.lean)，`lift_U Z x hy` 的目标为

```lean
Profile.lift (U Z) x y = transferJump (Scalar.Window.standard.trace Z) x y
```

其中 $x\in[4,35/2]$，$4\le y$。正权给出全半带的唯一性，`read_quotient` 与 `U_unique` 说明紧支撑之外选取的延拓不影响算子。`identifies_trial h Z` 以背景 `h : Profile.Identifies F (ε • B + Rate.filteredBanks ρ)` 为输入，直接给出 [ModelFixed.lean](../output/Froissart/ModelFixed.lean) 中 `Trial.identifies` 所需的等式。取 $F=\varepsilon F_B+F_\rho$ 时，`identifies_sum` 分别接收种子与双谱项的识别证明。`Profile.Identifies.add`、`.smul` 也可单独复用。

## 构造与估计

对照[耦合原稿](../input/manuscript/work/coupled-map.md#concrete-contraction)。此处实际采用 [Profile.Input](../output/Froissart/Profile.lean) 的两个 $1/8$ 次幂距离的最大值，以及上确界加 Lipschitz 半范数。`Profile.State` 在对数能量方向用 $1/4$，与输入空间不同。单谱项只需构造输入。这里没有给一般坐标拉回假设混合增量界。

令 $f_Z$ 为 [ScalarOperator](../output/Froissart/ScalarOperator.lean) 含 $2/\pi$ 的密度。改变 $t$ 标签时，$s,u$ 标签不变，故它们的两项相消。由 [CauchyJump](../output/Froissart/CauchyJump.lean) 的 `bank_jump`，除以 $2i$ 后得 $\pi f_Z(y)$。该公式在所有实 $x,y$ 成立，$y\ge71/4$ 时为零。

取 $z=\log(y/4)$，$\hat z=\min(z,4)$。临界传递能量 $4e^4\ge20$，因此 $f_Z(4e^z)=f_Z(4e^{\hat z})$。定义

$$
D(x,z)=e^{-(\log 4+\hat z)p(x)}(1+\hat z)^2,\qquad
(UZ)(x,z)=D(x,z)\,\pi f_Z(4e^z).
$$

$p$ 使用 [Rate.p](../output/Froissart/Rate.lean) 的精确参数。$\operatorname{arcosh}$ 的自变量在 $x\le35/2$ 时大于 1，故截断之前的 $D$ 在紧矩形 $[4,35/2]\times[0,4]$ 为 $C^1$。两点距离不超过 1 时使用 Lipschitz 常数，否则用两倍上确界。将 $z$ 截断的映射是 1-Lipschitz，遂得 `Profile.localInverse` 属于输入空间。$4\le y\le20$ 时它与真实权重 $y^{p(x)}/(1+\log(y/4))^2$ 相乘恰好为 1。更高能量区间的跳跃为零。`Profile.lift_localInverse_mul` 对任何在 $y>20$ 消失的输入都适用。

截断能量的 Lipschitz 常数可取 $4e^4$。密度的上确界与 Hölder 半范数均至多 $20\|Z\|$。使用 `Profile.Bounds.norm` 和点乘的次乘性，得到

$$
\|U\|\le \|D\|\,60\pi (4e^4)^{1/8}.
$$

因此该项对状态差分的贡献由 `U_norm` 和 `Scalar.lift_sub_le_of_le` 控制。实际种子与双谱输入估计、核的有界性与完整固定点见[逐节映射](MAP.md)。

## 复用及核验

复查了本地 `screen/core.md`、`review/upstream.md` 与共享源码索引。未检到适配本题权重、指定岸和双线性输入的完整算子。直接复用单元内的 [PaperLib 范数代数](SCALAR.md#复用来源)、[TauCeti 扩张及单变量跳跃](CAUCHY.md#源码复用与边界)，无新增移植文件或依赖。紧凸集上的 Lipschitz 估计采用固定 Mathlib [ContDiffOn.exists_lipschitzOnWith](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Calculus/ContDiff/RCLike.lean#L163-L167)，反双曲余弦采用 [Real.contDiffAt_arcosh](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Arcosh.lean#L169-L176)。

2026-12-12 05:37–05:38 UTC 两个模块均编译通过。独立核验范围见 [进展](STATE.md)，主要接口包括 `ScalarInput.U_norm`、`ScalarInput.weighted_U`、`ScalarInput.lift_U`、`ScalarInput.identifies_sum` 和 `Profile.lift_localInverse_mul`。
