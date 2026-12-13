# Atlas 61 · Lean 形式化

**整题已证明，锁定版 Comparator 判定为 `accepted`。** [主定理](output/Froissart/Solution.lean#L12) · [实际类型与传递公理](work/verification/Target.log) · [原始判定](work/verification/Comparator.json) · [独立导出散列](work/verification/Export.json)

本机使用 Lean 4.37.0-rc1、Mathlib `31ce06ea` 与题面 `72201c4`。按调度分项导出，陈述、公理和 Lean 默认内核均通过。macOS 的沙箱未启用，没有运行干净全编或扩展检查器。

[恢复与核验](output/README.md) · [双语定理说明](output/PROOF.md) · [原稿逐节映射](work/MAP.md) · [独立模块索引](output/REUSE.md) · [上游复用](work/UPSTREAM.md)

## 任务

### 形式化目标

证明 Atlas #61 [锁定题面](input/atlas/Challenge.lean) 的 `ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.exists_froissart_amplitude`。以 [research-atlas-comparator 固定提交](https://github.com/ACACIA0047/research-atlas-comparator/tree/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0061FroissartGrowthElasticUnitarity) 为准，保持 [Definition.lean](input/atlas/Definition.lean) 原样。解析域、交叉、反射、全域多项式界、含交点和端点的割线边值、所有实能量与偏波的酉性、阈值连续性和最终逐点双边界须对同一振幅成立。

采用 [本机原稿](input/manuscript/output/existence-proof.md) 及其推导，版本见 [输入](input/README.md)。文稿的正极限是充分条件。不得改题、添加公理、导入带目标占位的 Challenge 或以条件定理替代整题。交付完整解时按题面锁定版本运行 Comparator。

### 已有材料

从 [状态](work/STATE.md) 接续。已验的 [光学项](work/OPTICAL.md) 给出同一振幅的全域解析要求和正光学极限。[直接项的高能界](output/Froissart/SeedHigh.lean#L91) 和[真实去权跳跃](output/Froissart/SeedTransfer.lean#L61) 已对同一分量证明。查重与外部结论范围见 [上游记录](work/UPSTREAM.md)。[原稿状态](input/manuscript/output/status.md) 标明待独立复核。

### 资源和权限

* 在本单元内工作，可读原稿、题面仓、查重记录、共享依赖和相关参考工程。可联网查文献和公开源码。
* 与 Ising 及其他 Atlas 端共享 M2，Ising 优先。只用一个实际编译队列，设置 `LEAN_NUM_THREADS=1`，复用 Lake overrides。大型全编前协调错峰。
* 可使用 GPT-6.3-Astra 子代理。无额外 hc 终端。只在里程碑、实质阻塞和收尾向协调端短报，按需与 lean-102 共享可复用结果。
* 分批只提交本单元改动，保留原有同步机制和其他改动，不推送、不删除 remote、不对外发布。依 Owner 指示在本项完成、另有指令或 codex1 周额度低于 1% 时停下。

## 证明推进

围绕目标定理补齐关键缺口，复用适用的证明和库。开始大型实现前，先查找已有的形式化结果，核对其实际声明和假设。日常采用增量构建、复用编译结果。额外检查围绕具体问题展开，解决后继续推进证明。

将未完成的 Lean 草稿、辅助程序和必要数据保存在持久的 `draft/` 中，暂时不能构建的源码也要保留。有复用价值的补充证明和备选路线也可保留。在 [进展](work/STATE.md) 中记录当前进展、剩余条件和材料用途，方便后续接续工作。目标或工作方式发生变化时，同步修订对应说明。

## 交付

正式项目放在 [output/](output/)，交付前确认构建通过。项目应有清楚的架构，并随附必要源码、修改过的第三方代码、工具链和依赖的版本、许可及恢复说明，使其能够独立构建。参考原文与采用版本保存在 [input/](input/)。

将最终定理的实际完整 Lean 类型整理成便于 Owner 阅读的形式，保留全部参数和假设，包括隐式参数与类型类参数。说明自定义概念和额外假设，并列明实际公理依赖。Owner 核对陈述是否表达了原题，Lean 检查证明的正确性。

## 旧路径

记录中的全机锁（`ising.lock`、`analysis.lock`、`proof.lock`）是 2026-12-12 的临时安排，已撤销，编译与核验不再加全机锁。
