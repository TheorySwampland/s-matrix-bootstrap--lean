# 单一光学分量归约

[SeedWindow.exists_of_component](../output/Froissart/SeedWindow.lean) 的[完整 Lean 类型](verification/Seed.log#L517)已核验。存在结论与 [Atlas 0061](../input/atlas/Challenge.lean) 逐字相同。该归约的前提现已在[显式构造](OPTICAL.md)与[跳跃估计](TRANSFER.md)中给出。记 $B$ 为同一个 $A$ 的岸值，$a_n$ 为 $B$ 的第 $n$ 个物理偏波，$g_n$ 为固定背景 $G$ 的对应偏波。

| 输入 | 量词与意义 |
| --- | --- |
| $A : \mathbb C^2\to\mathbb C$，$B$，实数 $K,D,E,c$ | 均为隐式参数。$B$ 在每个通道分别选择布尔岸标 |
| `Amplitude Model.order A B` | 原域上的全纯性、Hermitian 反射、两种交换、全域 $2-1/32$ 次增长界和锁定的全部岸值条件 |
| `DifferentiableOn ℂ A (delayedDomain 19)` | 同一个 $A$ 在三条割线均后移至 $19$ 后的域上全纯 |
| [Background.Comparison](../output/Froissart/BackgroundWave.lean#L583) | $K,D,E\ge0$。所有偶数 $n$ 上，$4<s\le17$ 有 $\Im a_n=0$，$s>17$ 有 $\Im a_n\ge-K\Im g_n$，$s>35/2$ 有 $\lvert a_n\rvert^2\le D(\Im a_n+K\Im g_n)+E\Im g_n$ |
| $0<c$ 和普通极限 | $\sigma_B(s)/\log^2s\to c$，对所有充分大的实能量 |
| 隐式 $F$ 与 [Profile.Identifies](../output/Froissart/State.lean#L97) | 一个有界 $1/8$-Hölder 的去权输入，在 $4<x\le35/2$、$y>4$ 还原 $B$ 的真实转移跳跃。用 [SeedWeight.identifies](../output/Froissart/SeedWeight.lean#L204) 时可改证除以固定 $y^{2001/2000}$ 的输入 |

## 已从输入推出的结论

* 紧实物理窗口上所有通道实部都小于 $19$。给此窗口取紧加厚，应用复 Banach 空间球上的 Schwarz 引理，得到与角度无关的 Lipschitz 常数。这给出未缩放光学项的零波输入，包含阈值 $s=4$。
* 正背景的[标量输入](SEED-BACKGROUND.md)、[去权跳跃](verification/Seed.log#L378)和[全偶波吸收下界](SEED-RESERVE.md)已单独证明。取同一个 $\kappa>K$ 使阈值实部严格正，$\kappa G+B$ 即可应用[单种子归约](REDUCTION.md)。耦合修正后给出最终同一振幅和岸值。
* [SeedEllipse.comparison_of_crossed](verification/Seed.log#L1017) 给出比较条件的一组充分条件。允许任意 $Y\ge19$。[SeedWitness](../output/Froissart/SeedWitness.lean) 给出同一高能迹在整个物理角区间的分解和参数约束。[SeedHigh](../output/Froissart/SeedHigh.lean) 给出直接项偶波的统一上界和扇形不等式。参见[交叉投影](SEED-ELLIPSE.md)。

## English statement for use in the manuscript

The checked reduction constructs an admissible amplitude with pointwise two-sided Froissart growth from a single optical component. That component must have the bank values and crossing symmetries in the locked problem, growth of order at most $2-1/32$, a holomorphic continuation to the domain with all cuts beginning at 19, a comparison with the fixed positive background at every even angular momentum, a positive ordinary optical limit, and one weighted Hölder transfer profile. The comparison constants are uniform in energy and angular momentum. The reduction supplies the low-energy scalar profiles, the positive background, the coupled correction and its unitarity estimates. The explicit component is constructed in [SeedOptical](../output/Froissart/SeedOptical.lean).
