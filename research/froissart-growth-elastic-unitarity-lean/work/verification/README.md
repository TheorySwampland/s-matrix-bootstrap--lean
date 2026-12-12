# Independent import audit

[Final theorem](#final-theorem) · [Actual type](Target.log#L62) · [Comparator](Comparator.json) · [Export hashes](Export.json) · [Build record](Build.tsv) · [Source hashes](Source.sha256)

Sections below describe successive stages. Conditions in an earlier implication are supplied in later modules. For the final discharge, see [the proof map](../../output/PROOF.md).

[Core.lean](Core.lean) imports the entry modules of the first 45-file core. [Core.log](Core.log) is the complete standard output and error stream of the Lean command. The run completed with status 0 on 2026-12-12 at 04:14:19 UTC. It used the pinned toolchain and Mathlib and existing compiled imports. The 184 invocations of `#print axioms` cover 177 distinct declarations. Each invocation returned exactly `propext`, `Classical.choice` and `Quot.sound`. This includes the original-source adaptations on the paths used by these theorems.

* [Condition types](Core.log#L512) include the choice of a single seed, all light-band conditions, the compact input, and the precise tail hypotheses.
* [Quadratic projection](Core.log#L872) is a kernel identity with explicit measurability and integrability assumptions.
* [Conditional existence](Core.log#L999) gives all real energies and angular degrees for one amplitude. Its analytic and spectral inputs remain explicit. Its existential conclusion agrees verbatim with the pinned Challenge, whose name and proof are absent from these imports.

[Build.tsv](Build.tsv) contains successful first-stage per-module commands from the local checker. Durations include queue waits after the local ticket was granted. This is an incremental build record, not a replay from empty dependencies. The 27 identical modules shared with lean-102 were reused from the pinned compilation. The other two TauCeti files were built here. The original build of Ellipse preceded a tactic-only cleanup on line 237. See the [current record](../STATE.md) for subsequent checks.

From the unit directory, after compiling the necessary imports, the checker can be invoked as follows.

```sh
uv run --no-project work/check.py ../work/verification/Core.lean
```

[Source validation](../source.py) checks the pinned definition, local import closure, and hashes of the vendored polynomial modules. It can print the build order with `--order`. It never invokes a compiler.

## Transfer

[Transfer.lean](Transfer.lean) and [Transfer.log](Transfer.log) cover the inversion and two pointwise floors. The check completed at 04:32:38 UTC with status 0. All 35 axiom queries returned exactly the same three standard axioms. See the complete types of [Amplitude.inversion](Transfer.log#L46), [LowInput.of_defect](Transfer.log#L48), and [exists_of_filtered](Transfer.log#L208). The final existential expression again matches the locked Challenge exactly. All additional hypotheses appear before that conclusion.

## Compact intervals and spectral reconstruction

[Compact.lean](Compact.lean) independently imports the compact estimates, energy reconstruction, delayed background and compact scalar operator. The [log](Compact.log) is from 04:45:35 UTC on 2026-12-12. All 111 axiom queries returned the three standard axioms. The three main logs together include 304 distinct declarations after deduplication. Relevant types include [exists_of_bands](Compact.log#L292), [signed_transfer_bound](Compact.log#L326), [Family.feedback](Compact.log#L358), [Family.light_double_jump](Compact.log#L400), [smallRoot_block](Compact.log#L455) and [Window.T_norm](Compact.log#L508). The augmentation of the audit file with the boundary and scalar checks occurred before this run.

## Scalar projection and the singular envelope

[Scalar.lean](Scalar.lean) and [Scalar.log](Scalar.log) record an independent import at 04:59:48 UTC on 2026-12-12. There were 90 axiom queries and each returned exactly the three standard axioms. The four main audits now cover 394 distinct declarations. See the types of [the row difference](Scalar.log#L44), [the scalar completion](Scalar.log#L136), [the coupled contraction](Scalar.log#L190), [the spectral projection](Scalar.log#L326) and [the translation estimate](Scalar.log#L377). The assumptions of the contraction include cone preservation and the existence of a continuous bilinear operator. The cone and the partial estimates in this audit do not instantiate all these hypotheses.

## Rapidity integral and conformal filter

[Rapidity.lean](Rapidity.lean) was run at 05:10:36 UTC on 2026-12-12. Its [log](Rapidity.log) contains 154 successful axiom queries, all with the three standard axioms. This brings the total across the five main audits to 548 distinct declarations. The [difference estimate](Rapidity.log#L159) is for a measured input with a uniform pointwise bound. The [coordinate identity](Rapidity.log#L193) identifies the output energy exactly. The [family constructor](Rapidity.log#L592) and [compact absorption](Rapidity.log#L616) require regular light rows and the chart estimates stated there.

## Realization of the bilinear kernel

[Kernel.lean](Kernel.lean) finished at 05:24:45 UTC on 2026-12-12. The [independent output](Kernel.log) contains 248 axiom queries, all with exactly the three standard axioms. The six main audits cover 796 distinct declarations. See the [reconstructed family](Kernel.log#L240), [conditional coupling](Kernel.log#L551), [conditional spectral equations](Kernel.log#L605), [transport bound](Kernel.log#L788), [two-variable substitution](Kernel.log#L885), [operator bound](Kernel.log#L1142) and [absolute integrability, existence and diagonal uniqueness](Kernel.log#L1175). The existence theorem for the operator has no analytic hypotheses. It does not assert existence of an amplitude.

## Feedback

[Feedback.lean](Feedback.lean) finished at 05:39:54 UTC on 2026-12-12. The [independent output](Feedback.log) contains 296 axiom checks, all with exactly the three standard axioms. The seven main audits cover 1,092 distinct declarations. See the [threshold comparison](Feedback.log#L51), [phase condition above the heavy interval](Feedback.log#L281), [the actual full jump](Feedback.log#L691), [the norm and difference of the deweighted feedback](Feedback.log#L874), [the scalar operator](Feedback.log#L946), [the combined jump](Feedback.log#L1005), [the imaginary trial data](Feedback.log#L1174) and [the real trial data and their difference](Feedback.log#L1370). The last two groups require the corresponding seed profiles for the background that includes the unscaled seed.

## Reduction to seed data

[SeedReduction.lean](SeedReduction.lean) finished at 05:47:47 UTC on 2026-12-12 with 149 successful axiom checks. All returned exactly the same three standard axioms. The eight main audits cover 1,240 distinct declarations. The final check repeats `Model.exists_of_seed` after printing its component structures. See [the analytic seed](SeedReduction.log#L811), [seed profiles](SeedReduction.log#L1072), [the exact type and axiom report](SeedReduction.log#L1236), and the [explanation of the assumptions](../REDUCTION.md). The existential conclusions in ModelExistence, ModelFixed and TrialBridge match the original statement text exactly. Their extra hypotheses precede those conclusions. A separate compilation of the public import module succeeded at 05:47:58 UTC.

## Optical component

[Seed.lean](Seed.lean) finished at 06:02:31 UTC. The [log](Seed.log) records 233 new axiom queries. Across nine audits 1,473 distinct declarations have only the three standard axioms. See the [fixed background profile](Seed.log#L378), [uniform reserve](Seed.log#L403), [one-component reduction](Seed.log#L517), [forward error](Seed.log#L628), [conditional optical limit](Seed.log#L655), [crossed waves](Seed.log#L1005) and [comparison criterion](Seed.log#L1017). The [assumptions](../COMPONENT.md) remain necessary inputs to this reduction. The public import module also compiled at 06:02:44 UTC.

## Explicit optical amplitude

[Optical.lean](Optical.lean) ran at 06:23:13 UTC. Its [output](Optical.log) contains 331 new axiom checks. All 1,804 distinct declarations in the ten audits use only the three standard axioms. In particular this covers the adapted reciprocal Gaussian argument and the actual sinc endpoint, the [complex Gaussian](Optical.log#L212), [positive order for powers of W](Optical.log#L333), [fixed optical component](Optical.log#L1006), [positive ordinary limit](Optical.log#L1010), and the [conditional conclusion](Optical.log#L1023). The latter has an implicit real constant, its nonnegativity, the [direct sector condition](Optical.log#L1047), an implicit profile and an identification of that profile with the fixed trace. The printed definitions after the checks tie these parameters to the same integral.

## Final theorem

[Target.lean](Target.lean) imports only `Froissart.Solution`. Its [output](Target.log) at 06:35:22 UTC on 2026-12-12 shows the complete admissibility and bank predicates, the projection and optical formulas, the two completed hypotheses, and the unqualified existence theorem. [Completion.lean](Completion.lean) then checked the final 254 queries, including the [profile](Completion.log#L348), [averaged sector](Completion.log#L784), [absolute bounds](Completion.log#L1049), [high-energy conclusion](Completion.log#L1083) and [target](Completion.log#L1093). Across all 12 import checks there are 2,058 distinct declarations, each with exactly the three standard axioms.

The [configuration](../../output/comparator.json) specifies one theorem and no definition holes. [The split runner](../compare.py) copies the exact list of export roots from the locked Lake implementation. Its steps are recorded in [Compare.tsv](Compare.tsv). Lean exported the solution before compiling the archived challenge. Only the [challenge log](Challenge.log) contains the warning about the original placeholder. The unmodified NDJSON files were hashed and supplied to the comparator. Their [digests and sizes](Export.json) are retained. The [raw verdict](Comparator.json) is `accepted`. The checker compared the statements, checked the axioms and rechecked the solution with Lean's default kernel. It skipped internal dependency resolution, both builds and both exports because the exports were supplied independently. The run was unsandboxed on macOS. It used no optional external kernels.

[Source.sha256](Source.sha256) lists all 217 files in the public project's Lean source closure relative to `output/`. It includes the root, 186 proof modules, the pinned definition and 29 TauCeti modules. The challenge lives only under `input/`.

## Static readback

Run `uv run --no-project python -B work/readback.py` from the unit root. It checks the [39 input files](Input.sha256), the [project source closure](Source.sha256), the 2,088 logged axiom queries, the exact statement, the export roots, the configuration and verdict. With `--exports` it also reads the two cached export files and entry modules to check their binary hashes. This readback launches no Lean process. The source-only [staging script](../restore.py) was tested separately, with no new full build.
