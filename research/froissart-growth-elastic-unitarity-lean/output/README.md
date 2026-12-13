# Atlas 61 · Froissart growth with exact elastic unitarity

**已证明锁定原题，Comparator 判定为 `accepted`。** [主定理](Froissart/Solution.lean#L12) 没有附加假设。[独立导入记录](../work/verification/Target.log#L58) 给出实际类型、证明项与传递公理 `propext`、`Classical.choice`、`Quot.sound`。同一个振幅及其同一组岸值满足所有偏波的酉性、阈值条件和所有充分大实能量上的截面双边界。

[双语证明索引 / Proof](PROOF.md) · [原稿对照 / Crosswalk](../work/MAP.md) · [复用模块 / Library](REUSE.md) · [原始输入 / Input](../input/README.md) · [依赖与许可 / License](vendor/README.md) · [阶段记录 / Record](../work/STATE.md)

The [solution](Froissart/Solution.lean) proves `ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.exists_froissart_amplitude`. Its declaration agrees byte for byte with the [challenge](../input/atlas/Challenge.lean) at [72201c4](https://github.com/ACACIA0047/research-atlas-comparator/tree/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b). It imports only proof modules. The archived challenge is a separate comparison target outside the default build. The proof uses an altered optical seed and a uniform fixed-ellipse estimate, as detailed in the crosswalk.

## 核验 / Verification

| 项目 | 实际结果 |
| --- | --- |
| 环境 | [Lean 4.37.0-rc1](lean-toolchain) 与 [Mathlib 31ce06ea](lake-manifest.json) |
| 源码 | [217 个文件](../work/verification/Source.sha256)，包括 186 个本地证明模块、总入口、原定义及 29 个 TauCeti 模块 |
| 编译 | [逐项成功记录](../work/verification/Build.tsv)。27 个同版 TauCeti 模块复用已验证缓存，所有本地证明模块和总入口实编 |
| 定理审计 | [独立检查](../work/verification/README.md) 共 2,088 次公理查询，覆盖 2,058 个不同声明，全部只有上述标准三公理 |
| 导出 | [解答和题面分别导出](../work/verification/Export.json)，验收前重算 SHA-256。先导出完成的解答，再单独编译题面 |
| Comparator | [原始报告](../work/verification/Comparator.json) 的陈述、公理和 Lean 默认内核均为 `success` |

The [actual run](../work/verification/Compare.tsv) used two independently produced exports. Supplying them to the comparator skips its internal dependency resolution, builds and export steps. Those fields show `skipped`. The host was macOS without Linux bubblewrap, so `sandboxed` is false. The run used the built-in default kernel and the shared incremental build cache. No clean full rebuild or optional external kernels were run. The single [placeholder warning](../work/verification/Challenge.log) concerns the archived challenge. It is absent from the solution.

## 恢复 / Restore

保留整个单元的目录结构。复现只需要此单元的源码与清单指定的外部依赖，不需要其他研究仓的工作树、lean-102 的构建路径或私有缓存。若只需数学证明工程，`output/` 含定义与全部证明源码。验收原题时还需同级的 `input/atlas/`，分项脚本在 `work/`。

From the unit root, verify the recorded input and source identities, audit logs and comparator report without invoking Lean.

```sh
uv run --no-project python -B work/readback.py
uv run --no-project work/source.py --module Froissart.Solution --order
```

On the original machine, `work/readback.py --exports` additionally checks both saved exports and the two local compiled entry modules. Those large files are regenerable cache data. Their recorded hashes refer to the actual run and need not agree across build environments.

## 构建 / Build

Run from `output/` using elan. To share an existing checkout of the exact pinned version and its dependencies, set `MATHLIB_ROOT` to its root directory and run the following.

```sh
uv run --no-project ../work/share.py "$MATHLIB_ROOT"
```

On a standalone machine without shared dependencies, keep the manifest and obtain the pinned packages. Use the cache command only when necessary.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build Froissart.Solution
lake env lean ../work/verification/Target.lean
```

The public library entry is [Froissart.lean](Froissart.lean). A standalone build of that entry uses `lake build Froissart`. For a self-contained sandboxed comparison on Linux with bubblewrap, stage the source tree from the unit root. This keeps the challenge in the sandbox by changing only the source directory of its separate library. It copies the exact 217 source files, the unmodified challenge, toolchain, manifest, vendor licenses and [configuration](comparator.json) without any build products or dependency overrides. The staging and hash checks were tested locally. The commands following the change of directory describe a fresh Linux run and were not executed on the shared Mac.

```sh
project=$(uv run --no-project python -B work/restore.py)
cd "$project"
shasum -a 256 -c Source.sha256
export LEAN_NUM_THREADS=1
lake comparator --json
```

## 本机分项核验 / Local split comparison

本机由协调端安排分项增量核验。以下命令从单元根执行，每次只启动一个检查。脚本按本机约定使用 `research-task/.state/lock/lean.lock`、nice 12 与单线程。已核验的源码和依赖可复用。修改某个模块后，依 `work/source.py --order` 给出的顺序分别重建受影响的依赖和使用方。第一条命令要求其导入已经构建。

```sh
uv run --no-project work/check.py Froissart/Solution.lean
uv run --no-project work/check.py ../work/verification/Target.lean
uv run --no-project work/compare.py solution
uv run --no-project work/compare.py build-challenge
uv run --no-project work/compare.py challenge
uv run --no-project work/compare.py judge
```

[The split runner](../work/compare.py) uses the pinned Lake export roots and checks the export digests before invoking `lake comparator`. On macOS it passes `--inadvisably-no-sandbox` for these locally reviewed files only. An unsandboxed comparison does not isolate untrusted code. Local scheduling defers full replays on the shared machine.

## 复用与授权 / Attribution

[Source review](../work/UPSTREAM.md) documents the external mathematical results and the versions, edits and assumptions of the imported Lean material. [License copies](vendor/) cover the respective upstream code. No public release of the private manuscript or research unit is authorized.
