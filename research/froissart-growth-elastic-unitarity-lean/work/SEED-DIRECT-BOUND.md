# 光学种子直接项的三个点态界

2026-12-12 UTC。命名空间为 `Froissart.SeedDirect`。首稿 `SeedDirectBoundCore.lean` 177 行，`SeedDirectBound.lean` 176 行。主端已于 06:20:58 UTC 构建 [SeedDirectBoundCore](../output/Froissart/SeedDirectBoundCore.lean)，返回码 0，用时 5.00 秒。[SeedDirectBound](../output/Froissart/SeedDirectBound.lean) 于 06:34:32 UTC 通过。[两次核验](verification/README.md)分别给出核心和结论的真实类型及公理。

## 对应关系

[原稿的直接项](../input/manuscript/work/delayed-seed.md#uniform-partial-wave-bound)通过光滑参数密度的两次分部积分消除高能对数损失。本变体使用[指数轨迹](SEED-DAMPING.md)和[两次均匀平均](SEED-AVERAGE.md)。保留截距导数，采用无正割的 `SeedEllipse.plain` 核，光学阈值为 $19$，幂因子参数为 $8$。实际直接项定义为

$$
f_s(t)=\operatorname{piece}_{\nu,-}\big(t,H_s(t)\big),\qquad
H_s(t)=L_+(s)+L_-(4-s-t)-L_-(t).
$$

其中 $\nu=$ `SeedAverage.ν` 是 $1+(X+Y)/2$ 的分布，$X,Y$ 独立且在 $[0,1]$ 上均匀。`direct_real` 对齐 [SeedLog.physicalH](../output/Froissart/SeedPhysicalLog.lean#L31)，`continuousOn_direct` 以 [SeedOptical.kernel_diff](../output/Froissart/SeedOptical.lean#L71) 和 $S\ne0$ 证明物理段闭区间连续，包括 $t=0$。连续性只要求有限测度集中在 $[1,2]$。

全局输出 `exists_bounds` 的陈述为

```lean
∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, Real.exp 16 + 100 ≤ s →
  SeedL1.Bounds (direct SeedAverage.ν s) s C
```

这是具体单项关于一个固定常数的结果。与 [SeedL1](SEED-L1.md) 的 `Bounds.integral_le`、`Bounds.wave_le` 及 `Bounds.wave_pair_sector` 相接。它不假定扇形或偏波正性，也不推出这些条件。

## 同一积分的两种估计

取 $q^2=t$，$H=H_s(t)$，$h=\Re H$，$w_\pm=\operatorname{value}_{-}(t,\pm q)H/2$。记 $I$ 为 [SeedTrajectory.integral](../output/Froissart/SeedPrimitive.lean#L32)，$J(w)=\int e^{rw}d\nu(r)$。完整的 $f_s(t)$ 是 $\beta_-(t)I$。

* `integral_forward_le` 在 $\Re w_\pm\le g\pi$ 下直接估计[解析差商](SEED-ENTIRE.md)。对 $1\le r\le2$，先用 `norm_expDiv_of_re` 及 $|V|\le g$，再作概率平均，得到 $|I|\le F|H|^2 e^{h/2}$，其中 $F=2g e^{2g\pi}$。公式对 $q=0$ 仍然有效。
* `integral_difference` 对 $q\ne0$ 复用 [SeedTrajectory.integral_eq](../output/Froissart/SeedPrimitive.lean#L114)，在可积性前提下分开两个指数积分，得到
  $I=-H e^{H/2}(J(w_+)-J(w_-))/q$。
* `integral_inverse_le` 再假设 $|H|>0$ 和 $|w_\pm|\ge c\min(|q|,1)|H|$，$c>0$。由 [SeedAverage.norm_integral_le_div_sq](../output/Froissart/SeedAverage.lean#L128) 分别估计二项，得到

$$
|I|\le\frac{K e^{h/2}}{|q|\min(|q|,1)^2 |H|},\qquad
K=\frac{32 e^{2g\pi}}{c^2}.
$$

这里只消去已证非零的因子。实际取 $q=i\sqrt{-t}$，`SeedDamping.value_product_re_le` 和 `exists_value_product_lower` 对两种符号同时供应前提。`physicalH_im`、`two_le_physicalh` 和 `exp_physicalh_half_le` 给出 $\Im H=-\pi$、$|H|\ge h\ge2$、$e^{h/2}\le s$。

## 三段估计

设 $L=\log s$，$y=-t$。由 [SeedOptical.beta_real](../output/Froissart/SeedOptical.lean#L54)，$|\beta_-(t)|\le1$；在 $y>0$ 时另有 $|\beta_-(t)|\le(2\sqrt{19})^{16}/y^8$。后者是固定转移方向的实值根比较，不要求复数邻域增长假设。

| 结论 | 区间 | $|f_s(-y)|$ 的上界 | 关键额外条件 |
| --- | --- | --- | --- |
| `direct_small` | $0\le y\le s-4$ | $9F s L^2$ | $|H|\le3L$ |
| `InverseEstimate.middle` | $0<y\le1$ | $K s/(L(\sqrt y)^3)$ | $|H|\ge L$ |
| `InverseEstimate.tail_power` | $1\le y\le s-4$ | $(2\sqrt{19})^{16}K s/y^8$ | $\sqrt y\ge1$ |
| `InverseEstimate.large` | 同上 | $(2\sqrt{19})^{16}K s/y^2$ | $y^2\le y^8$ |

`totalCost` 取三个系数的最大值。`exists_inverse` 的 $K$ 独立于 $s,t$，因此 `exists_bounds` 的常数同时适用于整个高能区、所有物理角度以及后续的全部偏波投影。该结论的真实类型见 [Completion.log](verification/Completion.log#L1049)。

## 复用

主端在 06:23:13 UTC 完成 [Optical.log](verification/Optical.log#L970) 的审计。核心层 9 条定理的传递公理均为 `propext`、`Classical.choice`、`Quot.sound`，其中含 `integral_difference`、`integral_forward_le` 和 `integral_inverse_le`。同一记录的[整函数部分](verification/Optical.log#L593)覆盖 `SeedEntire` 和 `SeedEntireBound`，共 37 条。该记录不含最终 `exists_bounds`。

本机 TauCeti、lean-DLMF 和 Mathlib 的相关积分模块中未找到这一轨迹、标签与参数分布的组合定理。直接调用本单元已实现的概率变换、正则差商、物理对数及角度分段积分，未添加新外部依赖。上游摘要和锁版信息见[查重总表](UPSTREAM.md)与[许可证](../output/vendor/README.md)。[SeedHigh](../output/Froissart/SeedHigh.lean) 把同一直接项接入[扇区](SEED-SECTOR.md)和光学振幅。
