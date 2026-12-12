# 虚轴阻尼

[SeedDamping](../output/Froissart/SeedDamping.lean) 和 [SeedDampingValue](../output/Froissart/SeedDampingValue.lean) 已编译。实际应用见[高频界](SEED-DIRECT-BOUND.md)。

## 原式与界

通用层 `Froissart.SeedDamping` 复用 `SeedLevyBase` 中的
$W_a(\xi)=\exp(-\sqrt{a-\xi})$ 和
$\gamma_{g,a}(\xi)=g(W_a(\xi)-W_a(0))$。这里取主平方根。若 $a,g\ge0$，则

$$
d_a(w)=\operatorname{Re}\sqrt{a-iw}
=\sqrt{\tfrac12(\sqrt{a^2+w^2}+a)},\qquad
G(\delta)=g(e^{-\sqrt a}-e^{-d_a(\delta)}).
$$

`re_le_gap` 对 $|w|\ge |\delta|$ 给出 $\operatorname{Re}\gamma(iw)\le -G(\delta)$。`gap_pos` 在 $g,\delta>0$ 时给出严格正间隙。`re_le` 和 `norm_le` 分别给出实部非正与 $|\gamma(iw)|\le2g$。

`exists_lower` 另需 $a,g>0$。原点由 `SeedLevy.trajectory_deriv` 得斜率 $d=ge^{-\sqrt a}/(2\sqrt a)>0$。`lower_near_zero` 在某个半径 $\delta>0$ 内给出 $|\gamma(iw)|\ge d|w|/2$，包括原点。盘外利用实部间隙。因此 $c=\min(d/2,G(\delta))>0$ 在整条实轴满足

$$
|\gamma(iw)|\ge c\min(|w|,1).
$$

`exists_product_lower` 把常数减半，统一控制 $|\gamma(\pm iw)H/2|$ 的下界。它允许 $H=0$ 或 $w=0$，没有取倒数。`product_re_le_gap` 对 $\operatorname{Re}H\ge0$、$|\operatorname{Im}H|\le\pi$ 保留额外一项 $-G(\delta)\operatorname{Re}H/2$。`product_re_le` 给无间隙版本 $\operatorname{Re}(\gamma(iw)H/2)\le g\pi$。`scaled_re_le` 和 `physical_re_le` 加入 $1\le l\le2$ 后上界为 $2g\pi$，后一条取 $H=h-i\pi$。

## 同一轨道

`SeedDampingValue` 复用 `SeedTrajectory.value_eq_sqrt`，取原有 $a=\sqrt{19}$ 和 $g=10^{-6}$。`value_eq_trajectory` 在 $q^2=z$ 与 $\operatorname{Re}q<a$ 下把两个唇的 `value` 都识别为上述同一函数。`value_product_re_le`、`param_re_le`、`param_exp_le`、`exists_value_product_lower` 适用于 $\operatorname{Re}q=0$。`exists_physical_lower` 以 $z=-y$、$q=\pm i\sqrt y$、$y\ge0$ 给出同一常数。它们供直接项的平均核估计使用。此步没有给全能区偏波不等式或整题结论。

## 查重与核验点

已对照本机上游索引及已评估源码。未见同一减常数轨道的虚轴双侧界。PaperLib 的 `NumericalAnalysis/Approximation/SqrtExpSum.lean` 处理指数和逼近。无需移植。直接引用锁定的 mathlib `v4.37.0-rc1`、`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`，Apache-2.0。主要入口是 `Analysis/SpecialFunctions/Pow/Real.lean` 的 `Complex.cpow_inv_two_re`、`Analysis/Complex/Norm.lean` 的 `Complex.norm_eq_sqrt_sq_add_sq`、`Analysis/Calculus/Deriv/Slope.lean` 的 `HasDerivAt.tendsto_slope_zero`。

[审计记录](verification/Completion.log) 列出 `exists_lower`、`product_re_le_gap`、`value_product_re_le`、`exists_physical_lower`、`param_exp_le` 的最终类型和 `#print axioms`。
