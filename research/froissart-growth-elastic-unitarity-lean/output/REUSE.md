# 可复用模块 / Reusable results

模块统一使用 `Froissart.*`，下表入口可以单独导入。定理全名通常以 `Froissart.` 开头，表中行号指向实际声明或类型日志。导入这些模块无需解答目标或题面占位文件。用到 Atlas 归一化的模块在本工程中直接导入[原定义](ResearchAtlas/Atlas0061FroissartGrowthElasticUnitarity/Definition.lean)。[构建表](../work/verification/Build.tsv)记录了各文件成功编译的版本与时间。

| Import | Theorem and checked type | 适用范围 |
| --- | --- | --- |
| [Froissart.Landau](Froissart/Landau.lean#L71) | [qLeg_mul](../work/verification/Core.log#L105), integrableOn_qLeg_landau | 整数阶第二类 Legendre 函数乘积。实参数均严格大于 1，保留上支点和无穷远的可积性 |
| [Froissart.EllipseProjection](Froissart/EllipseProjection.lean#L97) | [ellipseProjection](../work/verification/Core.log#L168) | 传递椭圆参数大于 1，函数在闭椭圆的邻域解析。轮廓积分等于实投影乘 πi |
| [Froissart.Inversion](Froissart/Inversion.lean#L684) | [Amplitude.inversion](../work/verification/Transfer.log#L46) | 题面岸值与交叉，增长阶至少为 0 且小于 2。适用所有大于 4 的能量、至少为 2 的偶数自旋 |
| [Froissart.SeedSincClosure](Froissart/SeedSincClosure.lean#L42) | [SeedSinc.pair_offdiag, pair_diag](../work/verification/Optical.log#L55), [uniform](../work/verification/Optical.log#L72) | 实 Legendre 半积分正交，平方系数一致展开，包括频率零和角端点 |
| [Froissart.SeedMixture](Froissart/SeedMixture.lean#L204) | [SeedMixture.pair_eq, pair_mono, posLimit_sub_of_le](../work/verification/Optical.log#L132) | 半轴正测度的一阶矩可积，允许原子。序关系针对投影和正 Legendre 锥 |
| [Froissart.SeedGaussian](Froissart/SeedGaussian.lean#L136) | [SeedGaussian.integral](../work/verification/Optical.log#L212) | 实频率严格正，复参数实部严格正。复平方根用主支 |
| [Froissart.SeedLevy](Froissart/SeedLevy.lean) | [SeedLevy.laplace](../work/verification/Optical.log#L292), [posLimit_sub](../work/verification/Optical.log#L333) | 指数平方根函数的正整数幂与正测度，各幂的径向密度可在同一变量上比较 |
| [Froissart.SeedEntireBound](Froissart/SeedEntireBound.lean) | [SeedEntire.expDiv_eq_div](../work/verification/Optical.log#L568), [norm_expDiv_of_re](../work/verification/Optical.log#L634) | 对称指数差商在两根重合时仍有解析取值，模界不损失根间距 |
| [Froissart.BoundaryParametric](Froissart/BoundaryParametric.lean#L229) | Complex.differentiableOn_integral_of_locally_dominated | 有限维复参数，局部可积主控、可测性和几乎处处全纯。改编 lean-DLMF |
| [Froissart.ScalarCoupled](Froissart/ScalarCoupled.lean#L79) | [Scalar.Coupled.exists_unique_coupled](../work/verification/Scalar.log#L190) | 在给定闭集、条件估计和保持条件下求耦合不动点。唯一性限于指定区域 |
| [Froissart.KernelRealization](Froissart/KernelRealization.lean#L109) | [Kernel.exists_realization](../work/verification/Kernel.log#L1187) | 无外加假设。构造有界双线性算子，物理对角满足 Mandelstam 积分 |
| [Froissart.SeedL1](Froissart/SeedL1.lean#L133) | [SeedL1.Bounds.wave_le](../work/verification/Completion.log#L976) | 物理段连续性和三段点态上界足以控制任意自然数阶投影 |

The most portable results concern the external real Q product, elliptic contour projection, uniform angular sinc expansion and positive measure comparison. For the exact assumptions, including implicit and type-class parameters, follow the type links. The sign convention, factor of one half in the angular pairing and coefficient multiplicities are fixed throughout the library.

```lean
import Froissart.Landau
import Froissart.SeedSincClosure

#check @Froissart.qLeg_mul
#print axioms Froissart.qLeg_mul
#check @Froissart.SeedSinc.pair_diag
#print axioms Froissart.SeedSinc.pair_diag
```

## 最小导入 / Import closure

在单元根可以只读列出所选模块需要的本地源码。多次指定 `--module` 时合并依赖并去重，输出顺序先依赖后使用方。Mathlib 等外部包仍按项目清单解析。

```sh
uv run --no-project work/source.py --module Froissart.Landau --order
uv run --no-project work/source.py --module Froissart.SeedSincClosure --order
uv run --no-project work/source.py --module Froissart.SeedGaussian --hash
```

本版 `Froissart.Landau` 的本地依赖闭包含 4 份源码，`Froissart.EllipseProjection` 含 6 份，`Froissart.SeedGaussian` 含 3 份，`Froissart.SeedSincClosure` 含 44 份。以上均计入入口本身。

## 依赖与复用 / Dependency boundary

复用同版缓存时保留 [TauCeti 文件散列](vendor/TauCeti.sha256) 和[许可说明](vendor/README.md)。已复制、裁剪或修改的上游片段与不能直接复用的理由见[来源记录](../work/UPSTREAM.md)。本单元在新机器上不依赖 lean-102 的路径、缓存或 Git 检出。后续研究若只需要某个局部定理，可以从相应模块出发，沿导入关系取依赖闭包。不要把原题推广为未核验的更强陈述。
