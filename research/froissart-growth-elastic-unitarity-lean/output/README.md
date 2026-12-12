# Atlas 61 · Froissart growth with exact elastic unitarity

[The full theorem](Froissart/Solution.lean#L12) is proved without additional hypotheses. Its type agrees with the [pinned statement](../input/atlas/Challenge.lean). The [independent import](../work/verification/Target.log) lists only `propext`, `Classical.choice` and `Quot.sound`. The [comparator report](../work/verification/Comparator.json) records `accepted` for statement matching, permitted axioms and the Lean default kernel. The local run used two [independent exports](../work/verification/Export.json) and no sandbox on macOS. It did not run a clean full rebuild or the optional external checkers.

## Build

Use elan with the pinned [Lean 4.37.0-rc1 toolchain](lean-toolchain) and [Mathlib 31ce06ea](lake-manifest.json). To reuse an existing checkout with all listed dependencies, run the following from this directory.

```sh
uv run --no-project ../work/share.py <mathlib-directory>
```

On a clean standalone system with no shared cache, the manifest suffices to fetch the locked sources. Run the cache command only when the artifacts are missing.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build Froissart
```

The local research machine uses the serial [incremental checker](../work/check.py) from the parent directory, with Lake overrides. To recheck one module after its imports have been built, run `uv run --no-project work/check.py Froissart/<Name>.lean` there. A fresh standalone checkout does not require this script or access to any sibling topic. The local checker submits one actual command to the shared `ising.lock` queue at nice level 12. Large builds and full replays on that machine are deferred by the coordinator.

## Verification

* The [definition](ResearchAtlas/Atlas0061FroissartGrowthElasticUnitarity/Definition.lean) is identical to the fixed input, SHA-256 `3716bf8158169aa813ed1ea9b17e4764f88d9032194f547780aaf32eac42b407`. The challenge is outside the Lean project and is never imported.
* The [conditional assembly](../work/ASSEMBLY.md), [independent import audit](../work/verification/README.md) and [state](../work/STATE.md) distinguish compiled statements and assumptions from the missing construction. The [product proof](../work/PRODUCT.md) gives the kernel normalization. [S-wave notes](../work/SCALAR.md) specify the small-data assumptions.
* [Source record](../work/UPSTREAM.md) and [third-party license files](vendor/) document the imports and adaptations. The licenses apply to the respective upstream portions. No public release of the private research inputs is authorized.
