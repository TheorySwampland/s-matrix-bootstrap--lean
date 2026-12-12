# 证明稿与检查入口

[状态记录](../work/STATE.md) 和 [验收记录](../work/verification/README.md) 是已编范围的依据。此目录不在 Lake 导入路径中。未核验稿仅供继续研究，不应当作已编结论。

* 证明稿使用计划中的模块名，例如 `Froissart.BackgroundWave`。需要继续核验时，先检查它的 `import` 行，将依赖按顺序分别放到 `output/Froissart/` 并从单元根用 `uv run --no-project work/check.py Froissart/<Module>.lean` 检查。全机低优先级锁已在脚本中，不能再嵌套。只有通过的版本进入项目公开导入列表。
* 文件名含 `Audit`、`Check` 和 `BoundaryFinal` 的是独立导入检查，放在本目录中运行就好。部分已合并到 [统一检查](../work/verification/) 中，勿凭文件名判断是否已运行。复核时以实际命令及日志为准。
* 先前的 [标量结果](ScalarCheck.out) 与 [边界结果](BoundaryAudit.log) 都是实际 Lean 输出。其余未编译的源文件没有相应的成功记录。

## 归档

[SeedSmear](SeedSmear.lean) 保留原稿平滑概率窗和 $L(1)$ 版本的备用推导，未验收且不进入任何正式模块。最终证明用[未平移的双根对数](../work/SEED-LOG.md)。[原题](../output/Froissart/Solution.lean) 已核验，无须运行这里的旧检查。正式项目可通过[复用索引](../output/REUSE.md)按模块取依赖。

## 依赖顺序

* 谱行与反馈的入口见 [速率说明](../work/RATE.md)。由 `RateAnalytic` 到 `RateReconstruction` 后可以处理 `Rebuild` 和 `Reserve`。
* 正 Legendre 级数的延拓从 `EllipseContinuation` 到 `EllipseDelayed`，轮廓质量的上界由 `EllipseDensity` 到 `EllipseFilter`，见 [椭圆说明](../work/ELLIPSE.md)。
* `CompactModel` 用真实滤波行、紧区间的阈值和有符号双谱估计。半条带支撑的推广在 `State`。汇合到 `PhaseBand`、`ModelExistence`、`ModelFixed`，这些条件由 [TrialBridge](../work/TRIAL-BRIDGE.md) 和[光学项](../work/OPTICAL.md)完成。
* `KernelTail` 从单侧奇异核的精确原函数进入移动边界问题。与 [半条带说明](../work/PROFILE.md) 对读。
