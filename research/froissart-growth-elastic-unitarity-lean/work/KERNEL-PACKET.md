# 快度输入的统一估计

## 接口

[KernelPacket.lean](../output/Froissart/KernelPacket.lean) 使用 `Froissart.Kernel` 命名空间。令 $X=[4,35/2]$，$F,G$ 属于 [Profile.Input](../output/Froissart/Profile.lean)，$\mu=1/8$。`PacketBound P` 的三条字段给出 $P>0$，`packet F G x` 在 $\mathbb R^2$ 上可测，以及下列对全部 $x,x'\in X$、$u,v>0$ 成立的界。

$$
|f_x(u,v)|\le P\|F\|\|G\|,\qquad
|f_x(u,v)-f_{x'}(u,v)|\le P\|F\|\|G\|\,|x-x'|^\mu.
$$

`exists_packetBound` 给出共同常数的存在性。`size` 可供 [KernelIntegral](../output/Froissart/KernelIntegral.lean) 的 `ShapeBound.single` 调用，`change` 的减法顺序对应 [KernelOutput](../output/Froissart/KernelOutput.lean) 的 `ShapeBound.both`。`packet_add_left`、`packet_add_right`、`packet_smul_left`、`packet_smul_right` 证明在两个输入上的实双线性。`packet_diagonal` 和 `packet_transfer` 将对角实内积还原至 [Projection](../output/Froissart/Projection.lean) 的 `phasePair`。

## 构造

依据[快度换元](../input/manuscript/work/full-kernel-norm.md#exact-rapidity-coordinate)和[去权核](../input/manuscript/work/weighted-regularity.md#exact-normalized-kernel)，设 $q=(\sqrt x-2)/(\sqrt x+2)$、$a=\max(0,u)$，令

$$
s=2\big(\log(1-qe^{-a})-\log(1-q)\big),\quad
m=e^{p(x)s}\big(1+s/(1+a)\big)^{-2},\quad
L_x F(u)=m\,F(x,a+s).
$$

这里 $F(x,z)$ 表示去权后的对数坐标读数。$f_x(u,v)=\operatorname{Re}(L_x F(u)\overline{L_x G(v)})$。在紧盒 $X\times[0,1]^2$ 中取坐标 $(x,e^{-a},(1+a)^{-1})$。由于 $0\le q\le1/2$，两个对数的真数均至少为 $1/2$，而 $s\ge0$。从 [Rate.p](../output/Froissart/Rate.lean) 的精确反双曲余弦公式可知 $p$ 在整个 $X$ 上光滑。因而 $m,s$ 分别是该紧盒上 $C^1$ 函数的限制。

固定 $u$，取 $C\ge1$ 同时控制 $|m|$、$m$ 的 $\mu$ 阶 Hölder 半范数及 $s$ 的 Lipschitz 常数。比较两个 $x$ 点时，$a$ 在时刻差中相消。用输入空间的乘积距离，读数的变化至多是 $\|F\|C^\mu|x-x'|^\mu$。因此 $L_xF$ 的上确界与 $x$ 方向 Hölder 半范数均至多为 $C(1+C^\mu)\|F\|$。对两个因子分别作差，得到 $P=2[C(1+C^\mu)]^2$。这一估计不需要对输入作导数，也没有对快速平移假定一般的混合增量保持性。

[KernelCoordinate.exp_shift](../output/Froissart/KernelCoordinate.lean) 在 $x>4$、$u>0$ 给出 $y=\operatorname{transfer}(x,u)=4e^{u+s}$。`pull_transfer` 将实际权重恢复为

$$
y^{p(x)}(1+\log(y/4))^{-2} F(x,\log(y/4))
=4^{p(x)}e^{p(x)u} w(u)\,L_xF(u).
$$

$w$ 是 [KernelBound](../output/Froissart/KernelBound.lean) 中正半轴上的 $(1+u)^{-2}$，在零点取零。故上述权重还原限于正快度，$x=4$ 仅用于输入估计的连续延拓。对角相乘时保留了 $4^{2p(x)}$，后续还需结合两次换元的 Jacobian 和输出端权重。

## 复用与核验

复查本地 `screen/core.md`、`review/upstream.md` 和上游索引中的 Froissart、Mandelstam、rapidity 等入口。未检到相同模型的双输入换元及常数定理。沿用已移植的 [PaperLib 范数空间](SCALAR.md#复用来源)，紧盒估计复用 [KernelShape](../output/Froissart/KernelShape.lean) 的思路和锁定 Mathlib 的 [ContDiffOn.exists_lipschitzOnWith](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Calculus/ContDiff/RCLike.lean#L163-L167)，无需新增外部依赖。

原稿此前展示 $4<x\le16$ 的核常数。本稿输入界用 $q\le1/2$，覆盖 $4\le x\le35/2$，未沿用依赖 $q\le1/3$ 的数值。05:18:41 UTC 该模块编译通过。[核验记录](verification/Kernel.log) 包括 `pull_transfer`、`packet_transfer`、`packet_add_left`、`packet_add_right`、`packet_smul_left`、`packet_smul_right` 和 `exists_packetBound`。
