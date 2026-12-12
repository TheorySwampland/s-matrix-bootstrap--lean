# S 波方程与 Hölder 代数

## 数学对应

[有限能区原稿的标量方程](../input/manuscript/work/finite-energy-margin.md#a-scalar-equation-with-a-prescribed-positive-defect) 和 [耦合原稿](../input/manuscript/work/coupled-map.md#s-wave-elimination-with-a-prescribed-positive-defect) 采用多项式更新。把 [早期稿](../input/manuscript/work/elastic-low-wave.md#local-exact-solution-including-background-absorption) 中的零储备情形记为 $e=0$。这里不依赖该稿中 Catalan 级数、解析参数依赖或相应的常数。

在任意完备实范数交换代数 $E$ 中，给定连续实线性算子 $T:E\to E$、元素 $V,b,d,e$，取 $B=b-Td$。令

$$
\max(\|B\|,\|e\|)\le\delta\le\frac1{8(1+\|V\|)(1+\|T\|)},\qquad R=8(1+\|V\|)\delta^2.
$$

[Scalar.lean](../output/Froissart/Scalar.lean) 的 `Froissart.Scalar.update_norm_le` 和 `update_contracts` 保证 $W\mapsto(B+TW)^2+V(e+W)^2$ 在半径 $R$ 的闭球内取值于半径 $R/2$ 的闭球，压缩比至多 $1/2$。`exists_unique` 与 `tendsto_solve` 由 Mathlib 的 [ContractingWith.exists_fixedPoint'](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/MetricSpace/Contracting.lean#L154-L160) 给出该球内唯一解及从零迭代的收敛。

* `solve_sub_le` 对同一个 $T,V,\delta$ 下两组输入给出 $\|\Delta W\|\le8\delta(\|\Delta B\|+\|V\|\,\|\Delta e\|)$。
* `exists_lift` 给出 $Z=W-d$ 在平移球内的唯一性和原变量方程。`lift_norm_le` 保证 $\|Z\|\le R+\|d\|$，故若 $\delta=O(\varepsilon)$ 且 $d=O(\varepsilon^2)$，则 $Z=O(\varepsilon^2)$。固定 $e$ 且 $\|\Delta b\|,\|\Delta d\|\le L D$ 时，`lift_sub_le_of_le` 保证 $\|\Delta Z\|\le 2 L D$。
* [ScalarHolder.lean](../output/Froissart/ScalarHolder.lean) 在 $[4,H]$ 上实现 $V(s)=(s-4)/s$，证明任意 $0<\mu<1$ 下的 $C^\mu$ 范数至多 2。零点无需除以 $V$。若已知 $a$ 的实部为 $v(b+TZ)$，虚部为 $v^2(e+d+Z)$，则 `lift_defect` 给出 $\operatorname{Im}a-|a|^2=v^2 e$。`solve_nonneg` 逐点证明 $W\ge0$。用 $e=0$ 或 $e\ge0$ 即可分别获得弹性等式或非负余量。
* `Froissart.BoundedHolder.mixed_increment` 对双层 Hölder 空间给出矩形增量界。这里使用全域 Hölder 半范数。原稿在对数能量变量上仅对距离不超过 1 的点对取半范数。结合两倍上确界可控制距离超过 1 的点对。

## 复用来源

Mathlib 的 [Snowflaking](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/MetricSpace/Snowflaking.lean#L398-L405) 把距离换成 $d^\mu$。以下来自 Google DeepMind [formal-papers](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) 的 PaperLib，原版 Lean 4.36.0 与 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，沿用 [Apache-2.0](../output/vendor/PaperLib.LICENSE)。保留的源段没有替换任何证明。

| 本地文件 | 原文件及范围 | 原文件 SHA-256 |
| --- | --- | --- |
| [ScalarSeminorm.lean](../output/Froissart/ScalarSeminorm.lean) | [LipschitzSeminorm.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Topology/MetricSpace/LipschitzSeminorm.lean) 的 81–130、136–143、161–176、191–224、243–253、309–318、323–333、338–361、446、568–569 行。裁去未用部分与凸性导入 | `63d9fe944f7ee6f348268a5a7d071bd386172ae93046d39e46bbee93f8d067d4` |
| [ScalarSum.lean](../output/Froissart/ScalarSum.lean) | [SumNorm.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/FunctionSpace/LipschitzSpace/SumNorm.lean#L80-L612) 的 80–612 行。改导入并公开定义，保留完备空间和代数实例 | `e4574463ec6644145fc481674a758d2a9e033b522b63bd42be1f749857cb945d` |

上游另有 [TauCeti Holder.Algebra](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/Holder/Algebra.lean)。按本机固定源码导入图，其闭包约 20 个非 Mathlib 模块。PaperLib 的两份裁剪方便复用标量或向量值空间，且能直接适配锁定环境。[OpenAI HolderAlgebra](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/AncientFlat/Regularity/HolderAlgebra.lean) 处理抛物距离的 Hölder 界，本次未移植。

## 核验范围

2026-12-12 UTC 02:58–03:05，四模块按依赖顺序在锁定 Lean 4.37.0-rc1 与 Mathlib `31ce06ea` 上编译通过。新增证明和接口 456 行，另有 732 行第三方裁剪与头部。独立导入 [ScalarCheck.lean](../draft/ScalarCheck.lean) 的 [实际输出](../draft/ScalarCheck.out) 记录完整类型及 15 项公理审计，均只含 `propext`、`Classical.choice`、`Quot.sound`。

本组结果的实质条件为给定有界 $T$ 和小的正则化输入。仍须构造单谱算子并核实其投影、具体背景估计及耦合方程。全题与 Comparator 见 [主状态](STATE.md)。
