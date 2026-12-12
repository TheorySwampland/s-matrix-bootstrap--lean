# Atlas 61 · 定理与证明对应 / Theorem and proof map

[最终证明](Froissart/Solution.lean#L12) · [锁定声明](../input/atlas/Challenge.lean#L11) · [类型与公理原始输出](../work/verification/Target.log) · [原稿](../input/manuscript/output/existence-proof.md) · [上游与文献](../work/UPSTREAM.md)

## 原题 / Statement

下列声明没有隐式参数、类型类参数或额外假设。定义来自 [research-atlas-comparator 的固定版本](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0061FroissartGrowthElasticUnitarity/Definition.lean)。传递公理为 Lean 的 `propext`、`Classical.choice`、`Quot.sound`。声明的存在量词中只绑定一个函数 $A$ 和它的一组岸值 $B$。

```lean
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

@ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.exists_froissart_amplitude :
    ∃ (A : Point → ℂ) (B : Bank → Point → ℂ), Admissible A B ∧
      ∃ cLower cUpper s₀ : ℝ, 0 < cLower ∧ cLower ≤ cUpper ∧ 16 < s₀ ∧
        ∀ s ≥ s₀, cLower ≤ crossSection B s / (Real.log s) ^ 2 ∧
          crossSection B s / (Real.log s) ^ 2 ≤ cUpper
```

The declaration has no parameters or assumptions. It provides a single complex amplitude and a single family of traces indexed by the three channel signs. The same upper trace enters every partial wave and the optical theorem. The lower and upper constants are independent of energy beyond one real threshold.

## 定义 / Definition

令 $p=(s,t)\in\mathbb C^2$、$u=4-s-t$。[原域](ResearchAtlas/Atlas0061FroissartGrowthElasticUnitarity/Definition.lean#L20) 同时去掉三个坐标上的实割线 $[4,\infty)$。每个标签指定三个通道各自的上侧或下侧。对边界点 $p$，接近区域只约束通过 $p$ 的割线。函数从原域沿所有这样的联合接近取同一标签的极限。每个闭岸片的每个紧子集上满足 Hölder 不等式，所有岸片共用某个 $0<\mu\le1/2$，常数允许依紧集而变。

With $B_+(s,t)$ denoting the trace with all labels true, the [normalization](ResearchAtlas/Atlas0061FroissartGrowthElasticUnitarity/Definition.lean#L64) is

$$
a_\ell(s)=\frac{1}{2\sqrt{s(s-4)}}\int_{4-s}^{0}
 B_+(s,t)P_\ell\!\left(1+\frac{2t}{s-4}\right)\,dt,\qquad
\sigma(s)=\frac{8\pi\,\mathrm{Im}\,B_+(s,0)}{\sqrt{s(s-4)}} .
$$

| [Admissible](ResearchAtlas/Atlas0061FroissartGrowthElasticUnitarity/Definition.lean#L83) | 核查内容 | Scope |
| --- | --- | --- |
| holomorphic, hermitian, crossing | 在同一复二元域上全纯、共轭反射，满足 $s,t$ 交换和 $t,u$ 交换 | The two transpositions generate the full permutation group |
| polynomialBound | 全域由 $C(1+\lvert s\rvert+\lvert t\rvert)^n$ 控制，$C,n>0$ | One bound throughout the open domain |
| boundary | 所有岸标、交点及阈值的 [HasBankValues](ResearchAtlas/Atlas0061FroissartGrowthElasticUnitarity/Definition.lean#L56) | Limits along the specified approach sets and a common Hölder exponent on compact bank pieces |
| elastic | 所有 $\ell\in\mathbb N$，$4<s\le16$ 有 $\mathrm{Im}\,a_\ell=\lvert a_\ell\rvert^2$ | Exact equality at every energy in this interval |
| inelastic | 所有 $\ell\in\mathbb N$，$s>16$ 有 $\lvert a_\ell\rvert^2\le\mathrm{Im}\,a_\ell\le1$ | Equality remains allowed above 16 |
| threshold | 每一偏波在 $4$ 的右极限为零，在 $16$ 连续 | Both threshold conditions apply to all spins |

## 证明链 / Proof chain

1. **光学项 / Optical component.** [SeedOptical](Froissart/SeedOptical.lean) sums three orientations of one parameter integral. [SeedGrowth](Froissart/SeedGrowth.lean) proves a global bound and [SeedOpticalLimit](Froissart/SeedOpticalLimit.lean) proves a positive ordinary optical limit. [SeedWitness](Froissart/SeedWitness.lean) fixes the actual probability law. 该项的强度尚未按小参数缩放。双层根的分支、零转移可去值和全部闭岸条件见[显式构造](../work/OPTICAL.md)。
2. **直接项 / Direct pair.** The [real square identity](Froissart/SeedSinc.lean) gives nonnegative projections at every real frequency. The [Lévy transform](Froissart/SeedLevy.lean) gives a positive order between the modes for successive powers. [SeedSectorWave](Froissart/SeedSectorWave.lean) integrates the sector inequalities on the physical interval. [SeedDirectBound](Froissart/SeedDirectBound.lean) and [SeedL1](Froissart/SeedL1.lean) give the uniform bound. [SeedWitness.high](Froissart/SeedHigh.lean#L91) 同时得到非负吸收、跨能量和自旋的一致上界与绝对实部至多为虚部的 100 倍。条件 $s>e^{16}+100$ 只用于该步骤。
3. **真实跳跃 / Actual transfer jump.** [SeedTransfer](Froissart/SeedTransfer.lean) proves that one weighted profile is exactly the jump of those same bank values. The proof includes the unbounded transfer direction. 输入在 $[4,35/2]\times[0,\infty)$ 上有界且双向为 $1/8$ 阶 Hölder。见[半条带估计](../work/TRANSFER.md)。
4. **正背景 / Positive background.** [SeedEllipseOptical](Froissart/SeedEllipseOptical.lean) controls the remaining crossed term and [SeedReserve](Froissart/SeedReserve.lean) supplies a lower bound for the fixed background. [SeedWindow](Froissart/SeedWindow.lean#L177) selects one background coefficient and provides the scalar profiles. [单一光学项归约](../work/COMPONENT.md) 的全部条件由前三步及本步满足。
5. **耦合修正 / Coupled correction.** [KernelRealization](Froissart/KernelRealization.lean#L109) constructs the bounded bilinear operator with the physical diagonal. [TrialBridge](Froissart/TrialBridge.lean#L145), [ModelFixed](Froissart/ModelFixed.lean#L116) and [ModelExistence](Froissart/ModelExistence.lean#L121) connect the fixed point, the scalar equation and the reconstructed amplitude. 先在试探区域证明反馈和相位控制，再取一个共同的正小参数。实际修正同时进入实部、虚部和两重谱投影。
6. **全能区 / All energies.** [Projection](Froissart/Projection.lean#L595) combines the scalar equation with the higher-wave kernel identity. [Compact](Froissart/Compact.lean#L220) and [Floor](Froissart/Floor.lean#L474) cover the finite energy bands and give a uniform route to the tail. [Odd](Froissart/Odd.lean) eliminates every odd wave. [BoundaryWave](Froissart/BoundaryWave.lean#L130) supplies both threshold conditions. 低能段的弹性等式延续至 17，与 $16<s\le17$ 上允许取等号的条件相容。
7. **逐点增长 / Pointwise tail.** [exists_of_estimates](Froissart/Projection.lean#L681) uses the mass estimate on the actual correction to obtain a positive ordinary limit for the chosen scaled and corrected amplitude. [tail_of_limit](Froissart/Wave.lean) converts it to one pair of bounds valid for every sufficiently large real energy. 最终声明准确保留题面要求的两个常数和一个共同起点。

[SeedWitness.exists_of_direct](Froissart/SeedWitness.lean) is the conditional reduction. [Solution](Froissart/Solution.lean) supplies its two inputs through [high](Froissart/SeedHigh.lean#L91) and [profile](Froissart/SeedTransfer.lean#L61). The independent [target log](../work/verification/Target.log#L58) prints these proofs, the exact final type and the transitive axiom list.

## 文献与原稿 / Scope

该形式化证明锁定的振幅存在命题。它未构造全多粒子散射矩阵，也未从局域量子场论重建该振幅。原稿较强的 $3/2$ 次全域上界未作为本工程的定理。光学分量、角锥与高能估计有实质变动，参见[原稿映射](../work/MAP.md)。这不能逐行认证原稿所用的另一条轨迹与正割计算。

The formal theorem concerns the precise amplitude class in the locked definition. The proof changes the optical seed and parts of the asymptotic argument. A comparison with an averaged finite-energy bound and the distinction from a full multiparticle theory are recorded in the [source review](../work/UPSTREAM.md). No priority claim is made.
