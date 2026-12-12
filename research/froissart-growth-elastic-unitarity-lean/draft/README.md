# 证明稿与检查入口

[状态记录](../work/STATE.md) 和 [验收记录](../work/verification/README.md) 是已编范围的依据。此目录不在 Lake 导入路径中。未核验稿仅供继续研究，不应当作已编结论。

* 证明稿使用计划中的模块名，例如 `Froissart.BackgroundWave`。需要继续核验时，先检查它的 `import` 行，将依赖按顺序分别放到 `output/Froissart/` 并从单元根用 `uv run --no-project work/check.py Froissart/<Module>.lean` 检查。全机低优先级锁已在脚本中，不能再嵌套。只有通过的版本进入项目公开导入列表。
* 文件名含 `Audit`、`Check` 和 `BoundaryFinal` 的是独立导入检查，放在本目录中运行就好。部分已合并到 [统一检查](../work/verification/) 中，勿凭文件名判断是否已运行。复核时以实际命令及日志为准。
* 先前的 [标量结果](ScalarCheck.out) 与 [边界结果](BoundaryAudit.log) 都是实际 Lean 输出。其余未编译的源文件没有相应的成功记录。
