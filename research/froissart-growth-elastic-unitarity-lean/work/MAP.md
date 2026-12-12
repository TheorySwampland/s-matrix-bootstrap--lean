# 原稿与 Lean 的对应 / Manuscript crosswalk

原稿锁定为 [24a73e0](../input/manuscript/output/existence-proof.md)，题面为 [72201c4](../input/atlas/Challenge.lean)。下表按论证次序列出原稿的工作笔记和可独立导入的 Lean 模块。每一行只说明该步承担的任务。完整结论见 [Solution](../output/Froissart/Solution.lean#L12) 与 [Comparator 判定](verification/Comparator.json)。

## 逐节核对 / Section map

| 原稿 | Lean 入口 | 范围与变化 |
| --- | --- | --- |
| [存在定理](../input/manuscript/output/existence-proof.md#theorem) | [原始类型](verification/Target.log#L62)、[双语说明](../output/PROOF.md) | 完全保留单一振幅、同一岸值、两个阈值、所有实能量和自旋，以及逐点尾部。Exact locked quantifiers. |
| [种子公式](../input/manuscript/work/delayed-seed.md) | [双层根](../output/Froissart/SeedSheet.lean)、[整函数](SEED-ENTIRE.md)、[三通道](../output/Froissart/SeedOptical.lean)、[全域界](../output/Froissart/SeedGrowth.lean) | 保留交叉和与差商结构，改用指数平方根、无正割的截距导数和两次均匀平均。Modified optical component. |
| [有限能区比较](../input/manuscript/work/seed-finite-energy.md) | [全偶波下界](SEED-RESERVE.md)、[交叉项](SEED-ELLIPSE.md)、[背景装配](../output/Froissart/BackgroundWave.lean#L679) | 背景阈值 17，光学项阈值 19。直接在右端点 17.1 的完整椭圆上比较，免去原稿同阈值短割线的分析。Separated thresholds. |
| [正测度与角核](../input/manuscript/work/delayed-seed.md#positive-measure-for-the-trajectory) | [平方公式](SEED-SINC.md)、[高斯积分](SEED-GAUSSIAN.md)、[推前测度](SEED-LEVY.md) | 实变量移位矩给出含零频的球 Bessel 平方和。以同一径向推前比较指数轨迹的各次幂。Positive mode order without a convolution uniqueness assumption. |
| [直接扇形](../input/manuscript/work/delayed-seed.md#linear-sector-estimate) | [角对数](SEED-LOG-ANGULAR.md)、[锥比较](SEED-SECTOR.md)、[投影换序](../output/Froissart/SeedSectorWave.lean#L106) | 基点取 $8-i\pi$，把首项份额分配给带符号余项。用 $h-8$ 的正 Legendre 展开，允许它在部分角度取负。Uniform sector coefficient 100. |
| [全偏波上界](../input/manuscript/work/delayed-seed.md#uniform-partial-wave-bound) | [虚轴衰减](SEED-DAMPING.md)、[双均匀平均](SEED-AVERAGE.md)、[实轴点态界](SEED-DIRECT-BOUND.md)、[积分界](SEED-L1.md)、[全波合成](../output/Froissart/SeedHigh.lean#L91) | 以 $y=-t$ 的三个区间积分。两个方向由反射相接，端点取解析延拓值。Uniform bound for every even direct wave. |
| [种子输入与耦合](../input/manuscript/work/coupled-map.md) | [转移对数](SEED-TRANSFER-LOG.md)、[邻域](SEED-NEIGHBORHOOD.md)、[去权跳跃](TRANSFER.md)、[紧窗口](../output/Froissart/SeedWindow.lean) | 真实光学岸值给出三个正则输入，不额外假设跳跃与零波的测度表示。One set of profiles for one trace. |
| [双谱核](../input/manuscript/work/elastic-kernel-scaling.md)、[全核范数](../input/manuscript/work/full-kernel-norm.md) | [快度变量](KERNEL-PHYSICAL.md)、[参数](KERNEL-PARAMETER.md)、[双输入](KERNEL-PACKET.md)、[核存在性](../output/Froissart/KernelRealization.lean#L109) | 从物理二重积分推出有界双线性映射与真实对角式，处理端点及支撑。A bounded operator with the physical diagonal. |
| [零波](../input/manuscript/work/elastic-low-wave.md) | [标量算子](../output/Froissart/ScalarOperator.lean#L455)、[耦合压缩](../output/Froissart/ScalarCoupled.lean#L79)、[试探实部](TRIAL-REAL.md)、[试探虚部](TRIAL-IMAG.md) | 零波保留单独的非线性方程，和高波使用同一试探状态。Separate scalar equation at spin zero. |
| [滤波行](../input/manuscript/work/conformal-spectral-filter.md)、[重构](../input/manuscript/work/filtered-reconstruction.md) | [滤波与权重](RATE.md)、[全图册](../output/Froissart/RateGlobal.lean#L130)、[双割线](DISPERSION.md) | 共形速率与重区 $[18.5,20]$ 保留。由六个有序项及单谱提升给出解析函数及其岸值。Actual reconstruction and physical jump. |
| [加权正则性](../input/manuscript/work/weighted-regularity.md)、[相位](../input/manuscript/work/elastic-phase.md) | [半条带](PROFILE.md)、[试探跳跃](TRIAL-JUMP.md)、[相位](../output/Froissart/PhaseBand.lean)、[共同参数选择](TRIAL-BRIDGE.md) | 将反馈与相位界建立在整个试探区域，再构造保持正锥的解。Uniform estimates before choosing the fixed point. |
| [弹性完成](../input/manuscript/output/existence-proof.md#coupled-fixed-point) | [实 Q 乘积](PRODUCT.md)、[反演](../output/Froissart/Inversion.lean#L684)、[二次投影](../output/Froissart/Projection.lean#L281)、[低能所有偏波](../output/Froissart/Projection.lean#L595) | 高偶波由反演及乘积公式得到等式或缺陷，奇波恒零。The same corrected amplitude supplies the physical projection. |
| [高能统一性](../input/manuscript/work/high-energy-margin.md)、[中间自旋上界](../input/manuscript/work/intermediate-spin-upper.md)、[下界](../input/manuscript/work/intermediate-spin-lower.md) | [固定椭圆间距](../output/Froissart/RateFixed.lean#L56)、[谱行合成](../output/Froissart/RateFilter.lean#L512)、[点态下界](FLOOR.md) | 在固定转移 $21/20$ 使用严格幂次差，控制全部偶自旋。No spin-dependent onset or finite-grid truncation. |
| [紧能区衔接](../input/manuscript/work/finite-energy-margin.md) | [有限区间](COMPACT.md)、[同一谱族](../output/Froissart/ModelExistence.lean#L121) | 分出 $17.5<s\le22$ 与 $22$ 至统一高能起点的紧段。背景下界与重谱余量各有适用区间。No uncovered real energies. |
| [正向极限与阈值](../input/manuscript/output/existence-proof.md#forward-limit-and-threshold) | [光学系数](../output/Froissart/SeedOpticalLimit.lean)、[修正后的存在式](../output/Froissart/Projection.lean#L681)、[阈值](../output/Froissart/BoundaryWave.lean#L130) | 修正由正质量界处理。用严格正极限推出题面的共同上下界，保留 $4$ 的右极限和 $16$ 的连续性。Ordinary limit used internally. |

## 数学边界 / Mathematical scope

* **变体与原稿。** 原稿把光学项与背景的最近割线都放在 17，采用光滑概率窗、平移对数和分式平方根轨迹。当前 [Lean 构造](OPTICAL.md) 分离了两条阈值，同时改变轨迹与平均，把卷积支配变成显式高斯密度比较。原始输入逐字保留。未由这些变化判定原稿存在数学错误，也没有据此认证原始种子的每个估计。
* **增长。** 原稿提出多项式指数 $3/2$。实际工程以内域控制指数 $63/32<2$ 完成反演和修正，题面只要求存在统一的正指数。实轴的 $\log^2s$ 下界仍对每一充分大的实数成立。没有规定最优系数，也没有极大化任何有限能量观测量。
* **酉性。** 构造中的弹性等式保持到 17。题面在 $16$ 以上要求非严格的圆盘条件。这个结论不附加所有双谱密度非负、严格粒子产生、局域量子场论或全多粒子散射矩阵的存在性。
* **文献。** 新近关于有限能量平均截面的上界以及基于局域性的谱支撑限制，分别与本题的逐点增长和四点振幅假设区分，参见[来源](UPSTREAM.md#数学边界)。本工程只报告该固定陈述的形式证明与实际检查结果。

The proof keeps the domain, crossing, conjugation, bank regularity, thresholds, unitarity and high-energy quantifiers of the locked challenge. It uses a different optical component and a fixed-ellipse estimate for the large-spin step. Its global polynomial exponent is sufficient for this challenge. The manuscript's sharper exponent and the original seed's individual estimates are outside this verification. No conclusion about a complete local field theory, strict production immediately above 16 or the optimal Froissart coefficient is drawn.
