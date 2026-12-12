# 双平方根对数与正向轮廓

2026-12-12 UTC 首稿为 [SeedLog.lean](../output/Froissart/SeedLog.lean) 318 行、[SeedLogAsymptotic.lean](../output/Froissart/SeedLogAsymptotic.lean) 152 行，命名空间 `Froissart.SeedLog`。两个模块均已编译，参见[审计记录](verification/Seed.log#L615)。[角正性](SEED-LOG-ANGULAR.md) 另记。

## 变体的范围

原始 [延迟种子](../input/manuscript/work/delayed-seed.md#parameter-and-formula) 以光滑概率密度平均对数，使用 $H_v=L(x)+L(y)-L(v+1)$。本稿按 [种子方案](SEED.md) 保留阈值 17 的背景，计划以 19 为轨迹和衰减因子的阈值。对数分支点为 20 和 21。取

$$
A_b(z)=\sqrt{21-z},\qquad B_b(z)=\sqrt{20-z},\qquad
U_b(z)=\frac{A_b(z)+B_b(z)}2,\qquad L_b(z)=2\operatorname{Log} U_b(z).
$$

根按 [BoundarySeed](../output/Froissart/BoundarySeed.lean) 的 `Background.root` 选择。布尔值 `true` 对应 $z$ 的上岸，负实根号内从下方趋近。两根相加后取主支对数。此处直接定义闭式，无须先构造概率测度。尚未形式化它与反正弦分布对数平均的积分等式。原稿的平滑密度假设及右移代入不能直接移作本变体的引理。

## 分支与正则性

* `L_off`、`L_diff`、`L_analytic` 和 `L_star_off` 使用 $\operatorname{Re}z<20$ 或 $\operatorname{Im}z\ne0$。这覆盖延迟割线的整个补集。解析函数选 `L false`，且 `L_star` 给出所有点的 $L_{\neg b}(\overline z)=\overline{L_b(z)}$。
* `logArg_ge` 给出 $|U_b|\ge1/2$。在实际半平面由 `Background.root_sum_ge` 得出，当标签与非实点的实际半平面不一致时用两图的内域相等性。再用 $\operatorname{Re}U_b\ge0$ 确认 `logArg_slit`。从主辐角落在 $[-\pi/2,\pi/2]$ 得 `L_im_le`。两侧分别满足 `L_im_upper_nonpos` 和 `L_im_lower_nonneg`。
* `L_below` 及 `L_im_below` 在实轴 $x\le20$ 上取两实平方根和实对数。`L_im_above` 及 `L_im_above_lower` 在 $x\ge21$ 上分别给出 $-\pi,+\pi$，含两个根之一为零的端点。
* `L_holder` 给定同一闭半平面的 $z,w$，有 $|L_b(z)-L_b(w)|\le8|z-w|^{1/2}$。两根的平均继承常数 1 的平方根界。按半平面选 $\tau=1$ 或 $-1$，则 $U_b$ 的像在凸集 $\operatorname{Re}u\ge0$、$\operatorname{Re}u+\tau\operatorname{Im}u\ge1/2$ 内。故弦上 $|u|\ge1/4$，主对数导数至多 4。最后乘外层系数 2。

## 增长与正向常数

由 $(A+B)(A-B)=1$ 得 $|A-B|\le1$。`logArg_sq` 给出

$$
U^2+z=\frac{41}{2}-\frac{(A-B)^2}{4}.
$$

`logArg_norm_sq` 由逆三角不等式推出 $\big||U|^2-|z|\big|\le21$。由于 $|U|^2\ge1/4$，$|U|^2$ 和 $1+|z|$ 的两个比值均不大于 100。再用 $\operatorname{Re}L=\log|U|^2$ 得 `L_re_bound` 中的误差 $\log100$。由 `L_growth`、`L_block`，任取 $\eta>0$ 可用增长系数 $\eta^{-1}+\log100+\pi$，供 `SlitBlock.limit` 和通道复用。没有假定 $L$ 有界。

`L_re_error` 同时处理两能量项。若 $\big||z|-s\big|\le D$ 且 $s\ge2(21+D)$，则

$$
|\operatorname{Re}L_b(z)-\log s|\le\frac{2(21+D)}s.
$$

`L_re_limit` 允许任意趋于无穷远的路径和随路径变化的标签。`L_re_atTop` 与 `L_re_atBot` 是实轴两端的普通极限。零转移设为

$$
H_0(s)=L_+(s)+L_-(4-s)-L_-(0).
$$

`H₀_phase` 在 $s\ge21$ 给出虚部 $-\pi$。`H₀_error` 在 $s\ge50$ 给出实部与 $2\log s-L(0)$ 之差至多 $100/s$，进而得 `H₀_limit`。`exp_neg_L_zero` 给出 $e^{-L(0)/2}=2/(\sqrt{21}+\sqrt{20})$。这为 [SeedForward](../output/Froissart/SeedForward.lean) 的一般主项 `principal_limit` 提供常数和余项。该主项还须与真实光学项的零转移可去值、另两个转移项及背景的界接合。此稿单独没有交付截面极限或完整种子。

## 复用

检索本机公开源码索引及本单元参考记录，未发现直接给出本题两根带标签对数的 Lean 定理。原有 TauCeti `e0c9948c` 的平方根材料已在 [BoundarySeed](../output/Froissart/BoundarySeed.lean) 引入，出处、原始 SHA-256 与 Apache-2.0 许可见 [BOUNDARY](BOUNDARY.md#复用与范围)。其余调用锁定的 Lean 4.37.0-rc1 和 Mathlib `31ce06ea` 的 [主支对数导数](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Complex/LogDeriv.lean#L36-L41)、[辐角边界](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean#L448-L450)、[凸集导数估计](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Calculus/MeanValue.lean#L711-L715) 和 [对数与幂的比较](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L885-L890)。无新增外部证明源码或依赖仓。

## English summary

The unshifted variant defines the logarithm by a half-sum of two signed square roots. Its principal argument never reaches zero. The square of the half-sum differs from $-z$ by at most 21, giving a uniform logarithmic growth bound and a quantitative asymptotic in every direction. At forward transfer the subtracted constant is $L(0)$, with the upper phase exactly $-\pi$ for $s\ge21$. The draft treats only this logarithmic part of the seed.
