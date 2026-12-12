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
