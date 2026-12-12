# 半条带与耦合方程

## 状态空间

[Profile](../output/Froissart/Profile.lean) 采用 [原稿的半条带](../input/manuscript/work/coupled-map.md) $x\in[4,35/2]$、$z=\log(y/4)\ge0$。仍在该带上逐点解方程，保留 $y(x-4)\le16x$ 处的零值约束，以及 $x\le17$ 时所有 $y$ 的正性约束。坐标 $x$ 是低能变量，在吸收积分中也是转移动量。函数取值前除以 $W(x,y)=y^{p(x)}(1+z)^{-2}$。见 [速率函数](../output/Froissart/Rate.lean)。

Lacia 在形式化中改用两个方向分别控制的范数。实值状态 `State` 的距离取 $\max(|\Delta x|^{1/8},|\Delta z|^{1/4})$，复值输入 `Input` 在两个方向均取 $1/8$。使用 [PaperLib 求和范数](SCALAR.md) 的完备性。`Bounds.pack`、`Bounds.norm` 把分别的上确界与模连续性常数 $M$ 转成不超过 $3M$ 的范数。非负性和支撑条件是连续评价下闭集的任意交，因而可以在和闭球的交上应用压缩映射。

由状态的两个模连续性界，矩形增量同时不超过 $2\|q\||\Delta x|^{1/8}$ 与 $2\|q\||\Delta z|^{1/4}$。取几何平均得

$$
|\Delta_x\Delta_z q|\le2\|q\||\Delta x|^{1/16}|\Delta z|^{1/8}.
$$

`rectangular` 和 `rowDifference_bound` 据此证明当 $|\Delta z|\le1$ 时行差的 $C^{1/16}_x$ 范数至多 $3\|q\||\Delta z|^{1/8}$。单行仍有 $1/8$ 正则性。这个区分允许对单行和行差分别应用实轴 Cauchy 估计。它本身没有证明反馈算子保持所需范数。

## Normalization

The state variable is the deweighted double spectrum. The complex input represents the transfer jump of the **same** field reconstructed from the state, its scalar lift and the delayed seed. The change of norm above retains every physical value at $x>4$, $y>4$. Neither a large-energy cutoff nor a truncation of the partial waves is involved. The estimates required by this norm are mathematical obligations for the concrete kernel and the feedback. See [the regularity calculation](../input/manuscript/work/weighted-regularity.md).

For the positive singular envelope extended by zero to $d\le0$, write

$$
k(d)=\frac{e^{-d}}{\sqrt{1-e^{-d}}},\qquad m(h)=2\sqrt{1-e^{-h}}\quad(h\ge0).
$$

On the positive half-line $m'=k$ and $m(\infty)=2$. For $h\ge0$, the gain on $(-h,0]$ and loss on $(0,\infty)$ both equal $m(h)$. This yields $\|k(\cdot+h)-k\|_1=2m(h)\le4\sqrt h$. Multiplication by $e^{-pd}$ for $1\le p\le2$ absorbs the polynomial cost $(1+\max(0,d))^2$. The intended estimate applies before the two rapidity integrations, so pointwise dependence on both integration variables is allowed.

## 接续条件

[方程组](../draft/ModelExistence.lean) 及 [试探数据](../draft/ModelFixed.lean) 是待核验的合成稿。给定种子、物理核的有界双线性实现及闭球上对每份试探数据的统一控制，先在固定的半径系数上处理缓冲延拓，再取共同的小正耦合区间。相位须先对任意满足标量方程的试探态成立，才能用核的物理等式推出闭锥保持性。该条件不同于仅在某个未知解上要求相位。具体输入的构造仍未完成。当前已编范围及独立类型与公理记录以 [进展](STATE.md) 为准。

## 移动边界核验

2026-12-12 04:59 UTC，[KernelTail](../output/Froissart/KernelTail.lean) 所列原函数、精确平移等式和带权位移控制均编译通过。后一估计给出非负可积包络 $4|k(d+h)-k(d)|+8h k(d+h)$，在 $0\le h\le1$ 时积分不超过 $32\sqrt h$。见 [实际类型](verification/Scalar.log#L377)。这处理了奇异因子，尚需和无奇异因子及实际的测度变换配合。

## 双快度积分

[KernelBound](../output/Froissart/KernelBound.lean) 用 $w(u)=(1+u)^{-2}\mathbf1_{u>0}$ 和 $c(R)=(1+\max(0,R))^2$。若实可测被积函数满足

$$
c(R-u-v)|F(u,v)|\le w(u)w(v)H(R-u-v)
$$

且 $H\ge0$ 可积，则 $F$ 在正象限上绝对可积，$c(R)|\int F|\le4\int H$。关键是 $c(R)\le 2c(R-u-v)((1+u)^2+(1+v)^2)$，分别积分两项并利用全直线平移反射不变性。允许 $R$ 为负，无需在动边界处取偏导数。

[KernelShape](../output/Froissart/KernelShape.lean) 取盒内参数 $((q e^{-u})^2,(q e^{-v})^2,e^{-\max(0,d)})$，其中 $0\le q\le1/2$。正象限上的光滑因子和原稿公式一致。紧盒上分母严格正，Mathlib 的 `ContDiffOn.exists_lipschitzOnWith` 给出共同常数 $C$。[KernelVariation](../output/Froissart/KernelVariation.lean) 先控制指数变化，再用单侧平移估计和这一致界得到同时变化的标量包络。

[KernelIntegral](../output/Froissart/KernelIntegral.lean) 以 $f(u,v)$ 表示无权输入因子，记该积分为 $J(p,q,R,f)$。要求 $|f|,|g|\le B$、$|f-g|\le D$ 和可测性，$p,p'\in[1,2]$、$0\le R'-R\le1$。已经证明

$$
\begin{aligned}
c(R)|J(p,q,R,f)|&\le32CB,\\
c(R)|J(p',q',R',g)-J(p,q,R,f)|
&\le216CB(|p'-p|+|q'-q|+\sqrt{R'-R})+32CD.
\end{aligned}
$$

[KernelCoordinate](../output/Froissart/KernelCoordinate.lean) 另给出输入与输出的反向变换。$q=(\sqrt x-2)/(\sqrt x+2)$，$r_0=-\log q$，则 $t_x(u)=(x-4)(\cosh(r_0+u)-1)/2$。对于 $z\ge0$ 有 $t_x(z+\omega)=4e^z$，其中 $\omega=2\log[(2+\sqrt{4+(x-4)e^{-z}})/(2+\sqrt x)]$。这是同一输出能量的精确坐标。仍需证明积分测度的变换、实际输入及其阈值模估计。以上结果没有假设实际核已经是有界双线性算子。
