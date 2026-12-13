# 进展

## 2026-12-12 UTC

02:51 起。目标存在定理尚未证明。02:54 已用锁定工具链和共享 Mathlib 单独编译 Definition，用时 9.15 秒。初始净新增证明为零。未运行 Comparator。

## 接续

* 从单元根执行 `uv run --no-project work/check.py Froissart/<Module>.lean`。用同一入口加 `../draft/<File>.lean` 可做临时检查。所有进程共用文件锁，缓存目录不入库。依赖变更后需按拓扑序重建。
* [上游记录](UPSTREAM.md) 区分可复用定理、外部数学结果与缺口。先做物理边界、Legendre 投影、指数差和弹性方程，再接谱重构与同一耦合常数的统一估计。

## 首次积分核验

03:07 UTC。新增 [第二类函数乘积证明](PRODUCT.md)，包括 `qLeg_mul` 与 `integrableOn_qLeg_landau`。这一批净新增 Lean 源码 389 行（含注释、空行与适配），另有 Heine 的 TauCeti 裁剪 300 行。锁定环境已逐文件构建 Definition、Heine、HeineReal、Product、Landau、Neumann。经独立导入执行 `#print axioms`，所列声明只有 `propext`、`Classical.choice`、`Quot.sound`。已编译的乘积公式无振幅或偏波前提。整题仍待证明，尚无可交 Comparator 的 Solution。

## 复用与 S 波

03:12 UTC。已对照 TauCeti 固定提交导入 27 个与 lean-102 共用的模块，另编译 Schläfli–Laplace 积分和对称区间引理。已编过 [标量方程、Hölder 空间与实际速度权](SCALAR.md) 四个模块，净新增 456 行和 732 行复用裁剪，15 个声明单独公理核验通过。仍需确定紧支撑实部算子、输入及双谱反馈。03:09 起本机工作队列在本地文件锁内对每次编译单独申请共享 `analysis.lock`，无需重复加锁。编译日志此后为包含等待的墙钟时间。

## 边值、椭圆与速率

03:21 UTC。已构建闭边界与三通道模块、奇偏波、实复低次正交、椭圆投影以及固定能量割线切片。本批 1,903 行含两个 lean-DLMF 改编模块，净新增另按复用文件分列。对原有两变量边值条件直接推出两个阈值条件、所有奇波为零及切片全纯性。编译范围含 `EllipseKernel` 的预备估计。固定高度 $\tau=21/20$ 可和 $b'=83/20$ 比较，`Rate.uniform_fixed` 只在所列上下界成立时推出统一二次余量。相应真实上下界仍待连接。详见 [恢复说明](../output/README.md)。

## 实轴核与复椭圆衔接

03:39 UTC。累计 39 个 `Froissart/` 模块逐项编过，6,789 行。保守扣除含裁剪或上游代码改编的整个文件 Heine、ScalarSeminorm、ScalarSum、BoundaryParametric、CauchyExtension、Ellipse、EllipseProjection 和 RatePositive 共 1,919 行，净新增 4,870 行，含注释、空行及题面适配。另存 29 份 TauCeti 模块共 7,880 行和原题 Definition，均不计入净新增。本批已验证编译，单独打印公理及汇总导入另外记录。

* [Resolvent](../output/Froissart/Resolvent.lean) 的 `Froissart.qLeg_eq_integral` 将实轴正核与原题 Neumann 投影对齐。`partialWave_le_integrated` 对 $s\ge16$、$1\le\tau<4$ 和任意自旋给出带 $2\log(s)/s$ 因子的椭圆上界。
* `BoundaryPair` 处理两变量闭象限和六项交叉组合。`CauchyBank` 的可积 Banach 值 Hölder 密度给出同半平面内任意逼近及定量边值。`RateClosure` 及 `RateFactor` 给出正多项式闭包与精确滤波核分解。上述模块不预设整题的振幅存在。
* 高阶缺陷合成、紧支撑抬升、真实密度、同一耦合常数下的全题合成均在推进。等待编译的模块尚不计入已验证范围。共享队列中有一次耗时约 688 秒的等待及检查，该用时不能当作 Lean 本身耗时。

## 实际滤波行与倒能量坐标

03:51 UTC。已编模块增加 1,582 行，累计 43 个模块 8,371 行。按之前的整文件扣除口径，净新增 6,452 行。项目入口扩充后尚待独立导入核验。

* [CauchyJump](../output/Froissart/CauchyJump.lean) 的 `Cauchy.Regular.bank_jump` 证明 Banach 值密度在每个实点的上下边值之差。假设含密度可积与全局 Hölder 控制。实值情形另给出 `bank_im`。
* [BoundaryDensity](../output/Froissart/BoundaryDensity.lean) 的 `Reconstruction.Rows.reconstruct` 将满足逐行解析、边值匹配、归一化 Hölder 及混合差分估计的倒能量密度变为六项重构的 `AnalyticBlock (2 - μ)`。交叉置换另证，具体行满足这些条件还须证明。
* [RateMoment](../output/Froissart/RateMoment.lean) 与 [RateFilter](../output/Froissart/RateFilter.lean) 中的 `Rate.partialWave_im_lower` 对任意偶自旋、连续非负轻密度及相邻次数混合成立。要求给出轻区间下界、次数界、实轴行表示和明确的混合 Legendre 核界。上述三组尚待独立打印传递公理。早先八个边界模块的 [44 条独立检查](../draft/BoundaryAudit.log) 已留档。
* 03:50 UTC 收到 Owner 调整。撤回未启动的四项旧排位，没有中止运行中的编译。子代理不再排队。当前 [检查入口](check.py) 在本端锁内仅申请 `research-task/.state/lock/lean.lock`，用 `nice -n 12`、单线程。只安排交付所需的短检查，暂缓大构建和整套重放。常规阶段交付与恢复点只报 t147，整题突破及需决策事项直报 t13y。

## 同一振幅和核下界

04:02 UTC。[Wave](../output/Froissart/Wave.lean) 独立编译成功，单项耗时含队列 635.23 秒。累计 44 个模块 8,773 行，净新增 6,854 行。锁定的原稿 `24a73e0` 尚未发现已确认的数学勘误。未完成的解析连接不构成反例或独立验证。

* `Amplitude.admissible` 由解析块和两种交叉对称推到题面条件，仍以同一振幅的全部非负偶自旋满足分段标量关系为前提。奇自旋、阈值、酉性圆盘蕴含的虚部上界已推出。
* `resolvent_pair` 给出精确等式 $\tfrac12\int_{-1}^1P_k P_l/(y-z)\,dz=P_{\min(k,l)}(y)Q_{\max(k,l)}(y)$，要求 $y>1$。`light_resolvent_lower` 由此保证 RateFilter 需要的核界，代价为把 $4.1$ 换到 $4.15$ 并乘 $\operatorname{arcosh}(201/200)$。该步骤未假设振幅或高能近似。
* `forward_limit_of_mass` 用同一条固定高度椭圆控制前向修正。要给出修正项的椭圆积分估计、解析性与边值以及种子正极限。它不证明具体滤波行满足该估计。
* 本阶段的传递公理汇总待核。整题条件组装、Froissart–Gribov 反演、具体种子、混合余量估计、耦合谱固定点及相位控制还不能作为已核定理引用。

## 归一化投影与条件合成

04:11 UTC，`Projection` 通过。04:14 UTC，[独立导入](verification/README.md) 通过。45 个本地模块共 9,475 行，扣除 8 个有裁剪或改编的完整文件后净增 7,556 行。[源码检查](source.py) 可逐字核对题面与第三方依赖，输出导入闭包和行数。已补 [传递依赖许可](../output/vendor/README.md)。

* [条件定理对照表](ASSEMBLY.md) 及 [Lean 原始类型](verification/Core.log#L999) 列出全部前提。经文本核对，`exists_of_estimates` 的存在结论逐字等于锁定题面，证明中使用同一个耦合常数、内部函数和全套边值。输入仍需构造，原题未证，未运行 Comparator。
* `weightQ_mul`、`weightQ_exchange`、`quadratic_projection`、`integrable_transferJump`、`higher_defect` 已通过核验。只有把偏波认作真实跳跃的积分投影时才需要 `Inversion`。二次核的精确归一化、换序与下端支撑均有独立证明。
* 184 次 `#print axioms` 覆盖 177 个不同声明，全部仅含 `propext`、`Classical.choice`、`Quot.sound`。此次导入与本阶段入口相同的模块列表。伞模块本身和 `Ellipse` 第 237 行去除冗余的 `<;>` 后的版本待单项检查。

## 闭上半平面的反演

04:24 UTC。[Inversion](../output/Froissart/Inversion.lean) 746 行，零警告通过。累计 46 个模块 10,221 行，按上述口径净新增 8,302 行。最后一次单项检查用时 122.71 秒，含共享锁等待。现已证明 [双割线反演](DISPERSION.md)。`Amplitude.inversion` 只要求 `Amplitude p A B`、$0\le p<2$、$s>4$、偶数 $n\ge2$。`LowInput.of_defect` 对总振幅和修正项分别调用该定理，故后续只需给出标量缺陷、低能双谱等式及其上方的主要化。尚未从具体种子及固定点构造出整题见证。独立导入的传递公理审计另记。

## 点态下界与高能合成

04:31 UTC，[Floor](../output/Froissart/Floor.lean) 零警告编译通过。04:32 UTC，[独立导入审计](verification/Transfer.log) 35 个声明均仅依赖标准三公理，含反演和 `LowInput.of_defect`。当前 47 个模块共 10,716 行，净新增 8,797 行。

* `light_floor`、`compact_floor` 从两个不同的矩形区域及双谱关系导出逐点密度下界。通过连续性消去 Fubini 例外集。见 [推导及量词](FLOOR.md)。
* `exists_of_filtered` 给出同一振幅、全能区、全部偏波的原始存在结论。它仍要求种子、耦合修正族、物理滤波行、相位与前向比较、紧能区和椭圆质量估计。未给出全部输入的见证。后续核验按单项排队，整题 Comparator 仍不适用。

## 固定紧区间与重谱控制

04:33–04:39 UTC。`EllipseIntegrated`、`RateCompact`、`Compact` 和 `Signed` 已逐个无警告编译。51 个模块 12,024 行，保守净新增 10,105 行。详见 [紧能区说明](COMPACT.md)。`compact_of_bands` 与 `exists_of_bands` 在显式早期和晚期输入下成立。`signed_transfer_bound` 另将高阶有符号误差降到跳跃的轻区非负性和重区幂界。这些证明不假设有限自旋截断。全题缺具体实例。新四模块的独立公理审计待运行。

## 实际重构的跳跃、延迟背景和标量算子

04:41–04:45 UTC。`BoundaryEnergy`、`BoundarySeed`、`ScalarOperator` 逐项编过。54 个模块 13,421 行，净新增 11,166 行。新增 `BoundarySeed` 中三条引理移植自 TauCeti，保守按整文件扣除，9 个含移植或改编的文件共 2,255 行。

* [原始能量积分与双谱](BOUNDARY.md) 中 `Family.feedback`、`Family.light_double_jump` 等已接上真实六项重构。`Family` 的行正则与谱支撑仍须由实际滤波行给出。
* [标量算子](SCALAR.md) 已证 `Window.T_norm`。其 [Cauchy 估计](CAUCHY.md) 覆盖实轴端点。背景平方根只构成延迟种子的一部分。
* [独立导入记录](verification/Compact.log) 111 条公理查询通过。三份主审计共覆盖 304 个不同声明，均只用标准三公理。该次检查包含上批紧能区证明。尚未运行整题 Comparator。

04:46 UTC。[Ellipse](../output/Froissart/Ellipse.lean) 的第 237 行清理版已重新编译，零警告返回 0。当前 54 个已纳入模块的源码均有对应逐件成功记录。

## 零偏波投影、半条带与移动奇异核

04:47–04:59 UTC。五个新模块独立通过，累计 59 个本地模块 14,988 行，保守净新增 12,733 行。受共享调度约束，仅按单项增量检查。`ScalarCoupled` 第 68 行使用了已弃用的名称，`KernelTail` 第 64 行在 `field_simp` 已完成证明后有未运行的策略。这两个版本仍按原样收录，保留成功编译的源码。

* [零偏波](SCALAR.md) 的真实单谱修正、二阶减除后的双谱投影和抽象耦合不动点已证明。投影假定行表示、正则性及可积幂界。不动点假定有界双线性映射及闭锥保持性。
* [半条带](PROFILE.md) 在两个方向使用不同的指数，已证明相应空间完备、支撑正性锥闭和行差的插值界。奇异包络满足精确平移等式。还需核对两重快度积分及其余参数。
* [核验输出](verification/Scalar.log) 新增 90 条类型和传递公理检查。四组主审计合计 394 个不同声明，全部仅用标准三公理。[证明稿](../draft/README.md) 另存推广、反馈和模型合成。未验部分不进入上述数字。整题尚未证明，Comparator 不适用。

## 双快度积分和滤波行

05:02–05:10 UTC。核的五个模块和滤波行的五个模块逐项通过，累计 69 个 17,046 行，按整份改编文件扣除后净增 14,791 行。[双积分推导](PROFILE.md) 和 [滤波行](RATE.md) 记录量词与前提。KernelVariation 第 35 行有一次 `Real.exp_nat_mul` 旧名警告，仍保留已编源码。[独立导入](verification/Rapidity.log) 增加 154 条传递公理记录，五组审计累计 548 个不同声明且均只有标准三公理。尚未从物理核实例化抽象双线性映射。需要继续核验谱行的全图册估计和固定延拓、延迟种子、标量输入与模型合成。

## 双线性物理核与真实反馈状态

05:10–05:24 UTC。已编 86 个本地模块，20,659 行，按上述口径净新增 18,404 行。新 17 个模块中 `RateGlobalModes`、`RateExtend`、`Rebuild`、`KernelPhysical`、`KernelPacket`、`KernelParameter` 有旧名或策略简化警告。本次 [实际类型及传递公理](verification/Kernel.log) 新增 248 项，六次主检查累计 796 个不同声明，均只含标准三公理。

* `Kernel.exists_realization` 无前提构造 [具有物理对角值的有界双线性算子](PROFILE.md)。新证明使用 [双快度 Jacobian](KERNEL-PHYSICAL.md)、[参数控制](KERNEL-PARAMETER.md)、[两个复输入的归一化](KERNEL-PACKET.md) 和先前的精确平移界。包括 $x=4$ 的阈值、所有 $4<x\le35/2$、$y\ge4$ 的物理积分和全正象限绝对可积性。
* `Rate.Spatial.family` 已在给定去权数据的有界性和 Hölder 前提下得到完整重构。`Profile.Realizes.maps`、`Profile.Realizes.fixed` 仍需真实转移跳跃和相位锥的条件。`Model.Input.coupled` 将双谱及标量方程送入先前的酉性证明。
* [试探数据合成稿](TRIAL-BRIDGE.md) 已改为调用无条件的核存在定理。该归约稿待验。延迟种子、其正则性及剩余反馈和椭圆合成仍是实质工作，不是原题验收。未运行整题 Comparator。

## 正锥、去权反馈与零波数据

05:26–05:40 UTC。新增 20 份已编证明，累计 106 个本地模块 25,035 行，保守净新增 22,780 行。[统一类型与公理记录](verification/Feedback.log) 新增 296 项，七份主审计合计 1,092 个不同声明，均只用标准三公理。第 137 行的 `RateFeedbackMode` 和 `TrialImag`、`TrialReal` 有旧名或简写警告。`RatePhaseCore` 有一次策略建议，退出码均为零。

* [光谱行](RATE.md) 现已逐项得到相位扇区、实际高能和低能反馈、同一缓冲下的差分。紧转移的实际跳跃经 [TrialJump](TRIAL-JUMP.md) 进入半条带，包含 $x=4$、$y=4$ 两个边界。高能部分不代替重区 $[18.5,20]$ 的边值差。
* [ScalarInput](SCALAR-INPUT.md) 实现固定线性映射 $U$，与试探跳跃相加时还原实物。零波的 [实部](TRIAL-REAL.md) 和 [虚部](TRIAL-IMAG.md) 分别由角平均和二次减除核给出，固定指数 $1/8$。保留阈值处函数值。与未缩放种子合成的 `TrialRealModel` 属后续模块。
* [Reserve](../output/Froissart/Reserve.lean) 对同一能量核的两项进行物理区间与正转移比较。当前还须核实椭圆、相位和整组小参数合成，并构造实际种子。未运行原题 Comparator。

## 单种子归约

05:41–05:48 UTC。12 个新增模块均独立编译通过。[入口](../output/Froissart.lean) 于 05:47:58 UTC 编译通过。118 个本地模块 28,046 行，现扣除 10 份含改编的整个文件 2,961 行，保守净增 25,085 行。新扣除项为复用 lean-DLMF 第 14 章的 `EllipseContinuation`。四个椭圆文件有局部未用参数、命名空间、策略或旧名提示。新增独立核验共 149 条，八个主记录累计 1,240 个不同声明，所有传递公理只有标准三项。

* [从单个正则种子到 Atlas 61](REDUCTION.md) 已在 Lean 中证明。[完整类型](verification/SeedReduction.log#L1236) 除两个种子输入外没有关于修正族、谱方程、闭锥保持性、有界核或酉性结论的前提。存在结论与锁定 Challenge 逐字相同。当前没有 `exists_froissart_amplitude` 证明。Comparator 应等无条件证明后运行。
* [原稿与种子变体](SEED.md) 为下一步。需要同时得到单个种子的全能区定量估计和真实去权输入。低能延拓、紧区比较、相位和小参数选择的核验入口分别见 [椭圆](ELLIPSE.md)、[紧能区](COMPACT.md)、[反馈](RATE.md)、[试探族](TRIAL-BRIDGE.md)。

## 单一光学分量与交叉项

05:50–06:02 UTC。新增 17 个逐项编译通过的模块，累计 135 个本地模块 31,824 行，扣除原有 10 个改编文件后净增 28,863 行。入口于 06:02:44 UTC 编译通过。局部有简写、旧名和多余策略提示。[独立导入](verification/Seed.log) 于 06:02:31 UTC 成功，共增 233 个声明，九次主记录累计 1,473 个不同声明，均只列标准三项公理。时间含等待，共享额度不归因到本单元。

* [单一分量归约](COMPONENT.md) 用延迟到 $19$ 的全纯性推出紧区间的零波正则性，补齐显式背景及其跳跃。原题结论前仍有同一光学项的六项输入。
* [椭圆投影](SEED-ELLIPSE.md) 已覆盖高能交叉项与低、中能统一比较。直接项的全波界与正性、实际光学振幅及去权跳跃仍需给出。[移位矩](SEED-MOMENT.md) 已验，球 Bessel 平方等式和正测度正在另行处理。未运行原题 Comparator。

## 显式光学振幅

06:03–06:24 UTC。新增 28 个已编模块，累计 163 个本地模块、36,030 行，扣除 12 份含上游改编的完整文件 3,305 行，保守净新增 32,725 行。总入口 06:23:51 UTC 成功。[新增 331 项核验](verification/Optical.log) 于 06:23:13 UTC 完成。十份主记录累计 1,804 个不同声明，仅标准三项公理。保留了未用策略和简写提示。新增两处直接复用为 lean-DLMF 的实互易高斯和 TauCeti 的 sinc 恒等式，见[上游记录](UPSTREAM.md#指数平方根与正投影)。

* [显式振幅](OPTICAL.md) 的全域增长、全部复岸值、交叉、延迟全纯性和同一迹的正截面普通极限已核验。实际[正测度](SEED-LEVY.md)和[角正性](SEED-LOG-ANGULAR.md)均已编。
* [SeedWitness.exists_of_direct](verification/Optical.log#L1023) 的存在结论逐字匹配锁定 Challenge。它仍假定给出高能双直接项的统一扇形和同一光学分量的真实去权跳跃。当前不具备整题 Comparator 的无条件候选。

## 原题完成

06:24–06:41 UTC。光学项两组剩余条件已消去。新增 23 个构建通过的模块，累计 186 个本地模块 39,219 行，含注释和空行。扣除 12 个含移植的文件 3,305 行，保守净新增 35,914 行。另有公共入口、逐字原定义 103 行与 TauCeti 的 29 个模块 7,880 行。复用其中 27 个同版本构建缓存。时间包含共享锁等待。账号总用量不归因到本单元。

* [SeedWitness.profile](verification/Completion.log#L348) 于 06:31:22 通过，[SeedWitness.high](verification/Completion.log#L1083) 于 06:35:04 通过。[主定理](../output/Froissart/Solution.lean#L12) 于 06:35:06 单独编译通过，06:35:22 的[独立检查](verification/Target.log)给出实际类型、证明项与三项标准传递公理。06:35:55 的[末批审计](verification/Completion.log)覆盖 254 条公理查询。十一份阶段检查与目标独立检查去重后共 2,058 个声明，全部仅用三项标准公理。公共入口 06:36:48 成功。
* [题面与解答](verification/Export.json) 独立导出。解答在原始 Challenge 单独编译之前导出。题面有原始占位警告。06:41:21 的[原始 Comparator 报告](verification/Comparator.json)判定 `accepted`。锁版目标的陈述、公理与默认内核均成功。macOS 上 `sandboxed=false`。因使用两份已有导出，报告将依赖解析、两次构建和两次导出列为 `skipped`。实际分项命令见[核验表](verification/Compare.tsv)，未全编或运行其他检查器。
* 工作目录内保留[原始输入](../input/README.md)、[源码散列](verification/Source.sha256)、[构建表](verification/Build.tsv)、导出与审计脚本。未推送或发布。本机原稿保留原版本，光学变体及新的全自旋估计不构成对原稿每个公式的复核。

## 恢复与交付复核

06:43–06:52 UTC。源码与判定已在本仓 `be6f0d33eabd18599f75b857cf39426b74192dc1` 保存。补齐[双语说明](../output/PROOF.md)、[原稿映射](MAP.md)、[跳跃证明](TRANSFER.md)、[复用清单](../output/REUSE.md)与[恢复步骤](../output/README.md)。以 `24a73e0` 的 Git 对象核对 33 份原稿材料，以 `72201c4` 的原始字节核对 6 份题面材料，均一致。见[输入散列](verification/Input.sha256)。

* [只读复核](readback.py) 计得 2,088 次传递公理查询，2,058 个不同声明。实际解答模块的本地导入闭包有 216 个文件，另加公开总入口为 217 个，覆盖全部交付的 Lean 源码。27 个直接复用的 TauCeti 缓存均有相同版本的本地源码和哈希。
* [恢复脚本](restore.py) 已在本单元的忽略缓存目录中独立生成约 2.7 MiB 的无构建产物源码树。217 个源码、原题及配置的哈希核对通过。仅把单独的 Challenge 库输入目录改到工程内，便于在 Linux 沙箱中读取。该副本未执行构建，已验收的工程及报告不变。
* 重新核对了两份本机独立导出与入口 olean 的散列，均与 [Export.json](verification/Export.json) 一致。验收后未再运行 Lean。早期阶段的“尚未完成”均指该时点或相应的条件引理。原光滑概率窗的备用稿保存在 `draft/`，不属于整题导入闭包。
