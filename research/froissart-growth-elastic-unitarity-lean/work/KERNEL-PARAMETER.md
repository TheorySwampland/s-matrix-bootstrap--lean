# 快度参数与外部因子的一致界

[KernelParameter](../output/Froissart/KernelParameter.lean) 已于 05:17:39 UTC 编译通过。入口为 `Froissart.Kernel.exists_parameterBound : ∃ A, ParameterBound A`。唯一的本单元直接导入是 [KernelCoordinate](../output/Froissart/KernelCoordinate.lean)。输入为 [Profile](../output/Froissart/Profile.lean) 中的 $X=[4,35/2]$ 和 $\mathrm{Time}=[0,\infty)$，保持原来的子空间距离。

## 参数范围

[原稿的快度变换](../input/manuscript/work/full-kernel-norm.md) 以 $q(x)=e^{-r_0}=(\sqrt{x}-2)/(\sqrt{x}+2)$ 参数化移动阈值。代码中的 `ratio` 在 $x=4$ 也有定义。对数位移 $-\log q$ 在 $x\downarrow4$ 时发散，单独留给移动边界的估计。这里的一致界只涉及 $q$、$p$、有界的 `offset` 和外部乘子 `outer`。

[Rate](../output/Froissart/Rate.lean) 的精确常数为 $c=77/4$、$d=3/4$、$\kappa=1/10$。因 $x\le35/2$，有 $(c-x)/d\ge7/3>1$。结合

$$
p(x)=\frac{49}{50}+\kappa
  \left(\operatorname{arcosh}(c/d)-\operatorname{arcosh}((c-x)/d)\right)
$$

与反双曲余弦的单调性，得到 $p(x)\ge p(4)$。利用已有的 `p_four`、`p_le_P₀` 和 `P₀_lt`，`parameter_power` 保留严格余量 $1001/1000<p(x)<3/2$。因此参数结构中可以统一取 $p(x)\in[1,2]$。

## 紧矩形

令 $w=\operatorname{clip}(z)=e^{-\max(0,z)}$。在紧凸矩形 $R=[4,35/2]\times[0,1]$ 上定义

$$
D(x,w)=2\left(\log(2+\sqrt{4+(x-4)w})-\log(2+\sqrt x)\right),
$$

$$
F(x,w)=\frac{2+\sqrt x}{2\pi\sqrt x}\,4^{p(x)}\exp(p(x)D(x,w)).
$$

代入 $w=\operatorname{clip}(z)$ 后，这两个函数分别是 `offset x z` 与 `outer x z`。两个平方根的被开方数都至少为 $4$，对数自变量都至少为 $4$。这包括 $w=0$ 的极限边和 $x=4$ 的阈值边。于是

$$
\Psi(x,w)=((p(x),q(x)),(F(x,w),D(x,w)))
$$

在 $R$ 上为 $C^1$。沿用 [KernelShape](../output/Froissart/KernelShape.lean) 的紧凸域估计，使用锁定 Mathlib 的 [ContDiffOn.exists_lipschitzOnWith](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Calculus/ContDiff/RCLike.lean#L163-L167)、[反双曲余弦光滑性](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Arcosh.lean#L169-L176) 和 [实幂光滑性](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Pow/Deriv.lean#L631-L634)。没有引入额外的外部包。

设 $K$ 为上述映射的 Lipschitz 常数，$M$ 为其乘积范数上界。Lean 的二元乘积距离取两坐标距离的最大值，故一对实坐标差的绝对值之和至多为该距离的两倍。对第一对坐标固定 $z=0$，得到 $2K|x-x'|$。对第二对坐标使用 `clip_diff`，

$$
d((x,w),(x',w'))\le |x-x'|+|z-z'|.
$$

因此同一个 $A=1+|M|+2K$ 同时满足 `one`、`power`、`param`、`size`、`small` 和 `change`。该论证只需 `clip` 的 Lipschitz 性，在 $z=0$ 处无需对截断函数求导。

## 核验边界

[既有快度核验记录](verification/Rapidity.log#L93) 中 `clip_diff` 和 `exists_shapeBound` 的传递公理只有 `propext`、`Classical.choice`、`Quot.sound`。[坐标恒等式记录](verification/Rapidity.log#L178) 覆盖 `ratio_mem` 与 `transfer_offset` 等既有声明。两个公开定理的类型和实际公理见 [独立导入](verification/Kernel.log)。此项只提供参数界，移动阈值积分的连续性与原始积分的坐标变换是另外的证明义务。
