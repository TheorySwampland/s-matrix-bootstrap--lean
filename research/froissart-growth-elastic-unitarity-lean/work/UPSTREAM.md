# 查重与复用

2026-12-12 UTC。以 [题面原文](../input/atlas/source/entry.md) 的条件为准。核对了 research-task 的 `task/research-swarm/lean/review/{solved-core,statement,upstream}.md` 与稍后落盘的 `screen/{core,upstream}.md`。OpenAI math `231fff3d`、Anthropic formal-math `6bb031d7` 与 Google DeepMind formal-papers `6fbdced1` 的默认分支与查重快照相同。本机及公开索引暂未识别等价的完整 Lean 定理。未检出不能证明不存在。

## 固定版本

* [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c) 与本题均用 Lean 4.37.0-rc1，但其 Mathlib 为 `9a422c5b`，本题为 `31ce06ea`。与 lean-102 分工复用多项式基础。第二类函数的自变量为实数，不能直接用于复椭圆。
* [lean-DLMF](https://github.com/bjbraams/lean-DLMF/tree/6f0bc49410a9759d879c784235b5f5af2c80f52a) 用 Lean 4.36.0、Mathlib `fc4f59e5` 与 TauCeti `d91980bd`。核对整数阶 Neumann 积分和椭圆展开的前提与依赖。两库均为 Apache-2.0。

## 数学边界

* [Atlas 最新条目](https://github.com/chimingchang/theoretical-physics-research-atlas/blob/a722fedb9ed234a86b93970e30ffcc32a6a0c9f5/research/problems/61-froissart-growth-elastic-unitarity.md) 与 `c239c9d` 的源文件 Git 对象相同。锁定题面并未要求 16 以上立即出现严格吸收，原稿延至 17 与之相容。
* [Kupsch](https://arxiv.org/abs/0801.4871v3) §2 确定归一化。已有增长构造与弹性构造分属不同结果，参见 [Martin–Richard](https://arxiv.org/abs/hep-ph/0103283) 与 [原稿的外部来源核对](../input/manuscript/work/source-update.md)。[Correia、Georgoudis 与 Guerrieri](https://arxiv.org/abs/2506.04313v1) 处理有限能量积分及数值极值振幅，无法由这些结论推出同一极限振幅的逐点渐近与所有偏波的精确弹性。[近期筛查所列 Ghosh–Sarkar](https://arxiv.org/pdf/2612.00234v1#page=17) §3.2 的能量积分抵消与本题逐点条件有别。
* 2026-12-12 复查 [Correia、Georgoudis 与 Guerrieri 的期刊版](https://journals.aps.org/prl/abstract/10.1103/8dqf-qpd6)，Phys. Rev. Lett. 137, 231905，2026-12-04。期刊摘要明确陈述有限能量平均截面的界和极值振幅的定性表现。该处没有给出本题对同一个振幅逐点成立的下界与低能精确等式。原稿 [source-update](../input/manuscript/work/source-update.md) 记录的是发表前的接收状态。这里仅据公开摘要更新范围，不对未核实的期刊正文作断言。
* [原稿](../input/manuscript/output/existence-proof.md) 给出的是待独立复核的解析构造。[本次形式化](MAP.md) 已验证固定点、投影公式、任意联合逼近、相位及一致估计，使用了另一光学分量。正向普通极限强于题面。局部构造不包含全多粒子散射矩阵或局域量子场论重建。

## 已采用的源码

* [TauCeti 第二类函数](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/SpecialFunctions/Legendre/SecondKind.lean#L112-L469) 第 112–203、286–469 行移入 [Heine.lean](../output/Froissart/Heine.lean)，保留作者、[许可](../output/vendor/TauCeti.LICENSE)和原声明。删去超几何函数、ODE 与复次数微分部分及相应依赖，用 `cosh_eq` 展开一次替代外部不等式。原版此文件的 SHA-256 为 `e9d21db64996ecccd4818c57bd4a2147fb611bdf908f16820bd0247ba1f93086`。实变量 $x>1$，Heine 复次积分要求 $\operatorname{Re}\nu>-1$，递推要求 $\operatorname{Re}\nu>0$。整数阶在新证明中逐项转为实函数。
* [Neumann.lean](../output/Froissart/Neumann.lean) 直接定义 [lean-DLMF 整数阶积分等式](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/Legendre/IntegerSecondKind.lean#L462-L466) 的右端，使用 Atlas 的多项式。原版 Q 的定义涉及复阶超几何函数。将 DLMF 源码依赖按模块名对新 TauCeti 匹配会引入数百个文件并有已迁移的导入名，因此保留所需等式在本题上的直接证明。DLMF 的 `analyticLegendreCoefficient` 比裸积分多 $n+1/2$，投影时须消去这个因子。
* 取自 [Ghosh–Sarkar v1](https://arxiv.org/abs/2612.00234v1) 的作者源码亦已核对。第 3.2 节在局域性生成函数框架下要求有补偿的谱支撑。$\lambda\phi^4$ 例中交叉代表的能量约为 $28.32M^2$。未由此得到本题在 $16<s\le17$ 上的逐点严格不等式。

## 多项式与边界积分

* `output/TauCeti/` 下 [SchlafliLaplace](../output/TauCeti/Analysis/SpecialFunctions/Legendre/SchlafliLaplace.lean) 与来自 lean-102 同步的 27 个文件逐字匹配 [TauCeti e0c9948c](https://github.com/TauCetiProject/TauCeti/tree/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c)。本机借用 lean-102 锁版构建的 27 个缓存，独立保留相同源码，不依赖该端目录。其余 [OddSymmetric](../output/TauCeti/MeasureTheory/Integral/OddSymmetric.lean) 仅取 [原件](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/MeasureTheory/Integral/OddSymmetric.lean#L76-L124) 的对称区间三条引理及必要导入。参见 [许可](../output/vendor/TauCeti.LICENSE) 与 [文件校验](../output/vendor/TauCeti.sha256)。
* 原版 [Legendre.Orthogonality](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/SpecialFunctions/Legendre/Orthogonality.lean) 经 Jacobi 权测度、Beta 和 Gamma 函数引入额外依赖。本题只需低阶多项式检验，已有的 Rodrigues 恒等式和 Mathlib 分部积分可同时覆盖复系数与实系数。
* S 波使用 PaperLib 的两段源码及 Mathlib 的压缩映射，见 [说明](SCALAR.md)。该定理在给定有界算子和小数据时成立。传递公理核验不消去这些命题的显式假设。

## 椭圆

[Ellipse](../output/Froissart/Ellipse.lean) 与 [EllipseProjection](../output/Froissart/EllipseProjection.lean) 改编 [lean-DLMF 椭圆展开](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/Legendre/AnalyticNeumannExpansion.lean) 和 [Joukowski 坐标](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMFMathlib/Analysis/Complex/Joukowski.lean)，沿用 [Apache-2.0](../output/vendor/DLMF.LICENSE)。从右端点逆时针走一圈，焦点为 ±1。用圆环上的积分和显式核分解替代通用绕数理论，Neumann 积分直接使用 Atlas 的多项式。[EllipseBank](../output/Froissart/EllipseBank.lean) 的局部一致极限、[EllipseWave](../output/Froissart/EllipseWave.lean) 的动量投影及 [EllipseKernel](../output/Froissart/EllipseKernel.lean) 的 Chebyshev 比较按本题重证。

## 参数积分

* [BoundaryParametric](../output/Froissart/BoundaryParametric.lean) 摘自 [lean-DLMF 的多变量积分全纯性](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMFMathlib/Analysis/Complex/ParametricHolomorphy.lean)，在本版以 `StrongDual.smulRightL` 替换旧名。需局部统一的可积控制，不能无条件交换微分和积分。
* [CauchyExtension](../output/Froissart/CauchyExtension.lean) 来自 [TauCeti 的 Hölder 扩张](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Topology/MetricSpace/Holder.lean)。[CauchyKernel](../output/Froissart/CauchyKernel.lean)、[CauchyHolder](../output/Froissart/CauchyHolder.lean) 与 [CauchyBank](../output/Froissart/CauchyBank.lean) 直接证明所需实轴 Banach 值估计。PaperLib 的 [PerturbedSokhotski](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Complex/HilbertTransform/PerturbedSokhotski.lean) 假设更强的光滑性和受限扰动。TauCeti 的有限测度一致可积性结果适用于弱收敛时积分的传递，当前没有把它当作 Cauchy 奇异核的界。

## 实轴反演

[双割线反演](DISPERSION.md) 使用锁版 Mathlib 的 [闭矩形定理](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Complex/CauchyIntegral.lean#L300-L308)、[补值差商](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Calculus/DSlope.lean) 和 [实轴反常积分](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean#L292-L296)。直接核过 [TauCeti 的 Plemelj](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/Hyperfunction/Plemelj.lean)，结论是紧支撑分布的测试函数配对极限。[PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Complex/SokhotskiLimit.lean) 讨论正则化奇异核的极限。[lean-DLMF 的上半平面积分](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMFMathlib/Analysis/Fourier/Pichorides/HalfPlaneIntegrals.lean) 从给定可积实数据构造变换，[其边值模块](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMFMathlib/Analysis/Integral/CauchyBoundary.lean) 处理有限区间的奇异积分。未找到可直接从次二次增长的双割线解析函数导出本题全部偶偏波的上游声明。这几篇未导入或复制。这里从原题边值出发，在角变量的半平面上消去减除项。

## 移动边界与卷积

检索了上文三家清单和本地稳定版本中的加权卷积、Abel 变换、Hölder 正则性和奇异核。另在公开网页上以原题名、定理标识和 Mandelstam 核查询，未定位完整形式化。找到的最接近接口有以下限制。

* TauCeti [Holder](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/Convolution/Holder.lean)、[PointwiseWeight](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/Convolution/PointwiseWeight.lean) 和 [Weighted](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/Convolution/Weighted.lean) 处理群卷积的差分或加权积分估计。这里的核另依赖两个输入快度，带有移动奇异边界，参数和位移须同时受控。
* GDM [BoundaryHolder](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Convolution/BoundaryHolder.lean) 使用径向光滑化推导边界到全局的正则性。我们的核在原点单侧发散。
* 沿用已移植的 PaperLib 有界 Lipschitz 空间及完备性，换用 Mathlib 的 [乘积积分](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Integral/Prod.lean)、[平移、反射不变性](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Group/Integral.lean) 和半直线微积分基本定理。上述卷积文件没有复制或导入。

## 一致延拓的移植

[EllipseContinuation](../output/Froissart/EllipseContinuation.lean) 适配 [lean-DLMF Sums](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/Legendre/Sums.lean#L372-L410) 第 372–410、695–715、742–806、826–837 行和 [AnalyticNeumannExpansion](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/Legendre/AnalyticNeumannExpansion.lean#L479-L643) 第 479–643 行，保留版权行及 [Apache-2.0 许可](../output/vendor/DLMF.LICENSE)。用锁定题面多项式和本地 Neumann 积分，保留椭圆分离前提。延拓到真实上岸的实线性投影另用 [EllipseExtension](../output/Froissart/EllipseExtension.lean) 和 [EllipseDelayed](../output/Froissart/EllipseDelayed.lean)。含移植的 706 行文件全额扣除，核验见 [类型及公理](verification/SeedReduction.log#L375)。

## 指数平方根与正投影

2026-12-12 UTC 再按定理标识、Froissart、互易高斯与指数平方根的 Lean 表示查重。公开索引未定位可直接导入的 Atlas 61 全题证明。回到锁版本归档识别出以下可用材料。

* [lean-DLMF 互易高斯](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMFMathlib/Analysis/SpecialFunctions/Integrals/ReciprocalExponential.lean#L31-L132) 的实轴证明已移植为 [SeedGaussianReal](../output/Froissart/SeedGaussianReal.lean)，参见[原件哈希、替代入口与范围](SEED-GAUSSIAN.md)。改动导入、命名空间和可见性。以原有多变量全纯积分引理和解析恒等定理延至开右半平面。[实际类型和公理](verification/Optical.log#L212)已核。
* [TauCeti 的 mul_sinc](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/SpecialFunctions/Trigonometric/Sinc.lean#L63-L66) 私有化用于 [SeedLevy](../output/Froissart/SeedLevy.lean)，来源见[正测度](SEED-LEVY.md)。两份文件均保留署名和 Apache-2.0 许可指引，整份从净新增统计中扣除。
* 球 Bessel 直接平方公式与现有上游的归一化、复阶及端点条件对照见[移位矩](SEED-MOMENT.md)、[实卷积](SEED-SQUARE.md)和[正测度混合](SEED-SINC.md)。实平方和端点已在[锁定版本](verification/Optical.log#L43)核验。
