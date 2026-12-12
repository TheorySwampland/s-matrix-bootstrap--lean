# 查重与复用

2026-12-12 UTC。以 [题面原文](../input/atlas/source/entry.md) 的条件为准。核对了 research-discussion 的 `zoo/lean/review/{solved-core,statement,upstream}.md` 与稍后落盘的 `screen/{core,upstream}.md`。OpenAI math `231fff3d`、Anthropic formal-math `6bb031d7` 与 Google DeepMind formal-papers `6fbdced1` 的默认分支与查重快照相同。本机及公开索引暂未识别等价的完整 Lean 定理。未检出不能证明不存在。

## 核对中

* [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c) 与本题均用 Lean 4.37.0-rc1，但其 Mathlib 为 `9a422c5b`，本题为 `31ce06ea`。与 lean-102 分工复用多项式基础。第二类函数的自变量为实数，不能直接用于复椭圆。
* [lean-DLMF](https://github.com/bjbraams/lean-DLMF/tree/6f0bc49410a9759d879c784235b5f5af2c80f52a) 用 Lean 4.36.0、Mathlib `fc4f59e5` 与 TauCeti `d91980bd`。核对整数阶 Neumann 积分和椭圆展开的前提与依赖。两库均为 Apache-2.0。

## 数学边界

* [Atlas 最新条目](https://github.com/chimingchang/theoretical-physics-research-atlas/blob/a722fedb9ed234a86b93970e30ffcc32a6a0c9f5/research/problems/61-froissart-growth-elastic-unitarity.md) 与 `c239c9d` 的源文件 Git 对象相同。锁定题面并未要求 16 以上立即出现严格吸收，原稿延至 17 与之相容。
* [Kupsch](https://arxiv.org/abs/0801.4871v3) §2 确定归一化。已有增长构造与弹性构造分属不同结果，参见 [Martin–Richard](https://arxiv.org/abs/hep-ph/0103283) 与 [原稿的外部来源核对](../input/manuscript/work/source-update.md)。[Correia、Georgoudis 与 Guerrieri](https://arxiv.org/abs/2506.04313v1) 处理有限能量积分及数值极值振幅，无法由这些结论推出同一极限振幅的逐点渐近与所有偏波的精确弹性。[近期筛查所列 Ghosh–Sarkar](https://arxiv.org/pdf/2612.00234v1#page=17) §3.2 的能量积分抵消与本题逐点条件有别。
* [原稿](../input/manuscript/output/existence-proof.md) 给出的是待独立复核的解析构造。需要证明的包括固定点、投影乘积公式、双割线任意趋近、相位及整体一致估计。正向普通极限强于题面。局部构造不包含全多粒子散射矩阵或局域量子场论重建。
