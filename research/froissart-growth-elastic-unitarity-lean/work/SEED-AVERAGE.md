# 直接项的参数平均与物理对数

2026-12-12 UTC。[SeedAverage](../output/Froissart/SeedAverage.lean) 147 行、[SeedPhysicalLog](../output/Froissart/SeedPhysicalLog.lean) 195 行，分属 `Froissart.SeedAverage` 与 `Froissart.SeedLog`。两模块均已通过编译和[公理审计](verification/Optical.log)。

## 改用两次均匀平均

[延迟种子原稿](../input/manuscript/work/delayed-seed.md#parameter-and-formula) 选用光滑概率密度，原稿高频界还要对含正割因子的振幅分部积分。本变体用 [SeedTrajectory.primitive](../output/Froissart/SeedTrajectory.lean#L102-L125) 中的 `plain` 项。需要估计的参数平均只含指数。两次独立的均匀平均就能得到二次衰减。

取 $m$ 为限制于 $[0,1]$ 的 Lebesgue 测度。`unit_probability`、`parameter`、`ν`、`probability` 构造并归一化

$$
 \lambda(x,y)=1+\frac{x+y}{2},\qquad \nu=\lambda_*(m\otimes m).
$$

`ae_mem` 保证 $\nu$ 几乎处处落在 $[1,2]$，可直接用作 `SeedTrajectory.Supported` 的实参。`integrable_of_continuousOn` 只需被积函数在此闭区间上连续。`mean_integrable`、`mean` 给出 $\bar\lambda=3/2$。本选择在实轴上的密度是两段线性的帐篷函数，不能从该构造推断任意阶光滑性。

对复数 $w$，`integrable` 给出 $a\mapsto\exp(aw)$ 的可积性。`factor` 把变换写作

$$
 J(w)=\int e^{aw}\,d\nu(a)
     =e^w\left(\int_0^1e^{wx/2}\,dx\right)^2.
$$

`integral_zero` 给出 $J(0)=1$。`integral hw` 在 $w\ne0$ 时给出 $J(w)=e^w((e^{w/2}-1)/(w/2))^2$。若 $C\ge0$ 且 $\operatorname{Re}w\le C$，则 `norm_integral_le` 逐点取绝对值，得 $|J(w)|\le e^{2C}$。对 $w\ne0$，由 $|e^{w/2}-1|\le 2 e^{C/2}$，`norm_integral_le_div_sq` 给出

$$
 |J(w)|\le\frac{16e^{2C}}{|w|^2}.
$$

该常数不要求 $\operatorname{Re}w$ 有下界。它适用于新种子两侧各自的 $w=\gamma(\pm\sqrt t)H/2$，实部上界与离开零转移后的非零性见[虚轴阻尼](SEED-DAMPING.md)。

## 物理实轴

沿用 [SeedLog.L](../output/Froissart/SeedLog.lean) 的阈值 20 和 21。令 $s\ge e^{16}+100$、$4-s\le t\le0$、$u=4-s-t$，定义

$$
 H=H(s,t)=L_+(s)+L_-(u)-L_-(t),\qquad h=\operatorname{Re}H.
$$

`physicalH` 与 `physicalh` 分别给出这两个量。`physicalH_zero` 与 [SeedLog.H₀](../output/Froissart/SeedLogAsymptotic.lean#L113) 相接。`physicalH_continuous`、`physicalH_continuousOn` 给出关于 $t$ 的连续性。`physicalH_im` 与 `physicalH_phase` 使用 $u,t\le0$ 和 $s>21$，得到 $H=h-i\pi$。

`L_re_transfer` 直接比较两个实平方根与它们的平均。对 $v\le0$ 得到 $\log(20-v)\le\operatorname{Re}L_\pm(v)\le\log(21-v)$。`L_re_energy` 复用 `logArg_norm_sq`，给出 $\log(s/2)\le\operatorname{Re}L_+(s)\le\log(2s)$。由此可得

* `two_le_physicalh`、`physicalh_nonneg` 与 `physicalh_le` 给出 $2\le h\le2\log s$。下界使用 $9(21-t)\le20(s-21)$ 和 $e^2<9$。上界使用 $\operatorname{Re}L_-(t)\ge\log4$。
* `physicalH_norm_le` 与 `exp_physicalh_half_le` 给出 $|H|\le3\log s$、$e^{h/2}\le s$。
* 当 $-t\le1$ 时，$20-u\ge s/2$ 而 $21-t\le s/4$。`log_le_physicalh` 与 `log_le_physicalH_norm` 给出 $\log s\le h\le|H|$。

`L_re_eight` 的结论是 $8\le\operatorname{Re}L_+(s)$，适用于 [angular_posLimit_of_le](SEED-LOG-ANGULAR.md#合成) 的常数项。不能把这个 8 直接作为整个物理区间上 $h$ 的下界。在 $t=4-s$ 处，$u=0$，两大实对数之差趋于零，故 $h\to\operatorname{Re}L(0)=2\log((\sqrt{21}+\sqrt{20})/2)\approx3.020276$。这个反例作数学说明，未为其另写 Lean 极限定理。

## 来源与核验

* 依[本单元查重记录](UPSTREAM.md) 核过本地 OpenAI、GDM 源码索引及 TauCeti `e0c9948c`、lean-DLMF `6f0bc494` 归档中的均匀卷积、三角分布和变换候选。未识别同时给出本仿射推前、复参数积分和上半实部界常数的专用声明。采用锁版 Lean 4.37.0-rc1 与 Mathlib `31ce06ea`，无新增外库移植。
* 平均直接引用 [单位区间体积](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean#L87)、[概率测度乘积](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Measure/Prod.lean#L329-L332)、[推前积分](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L1087-L1091)、[乘积积分分离](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Integral/Prod.lean#L538-L552) 与 [intervalIntegral 的恒等函数及复指数积分](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean#L201-L252)。物理对数直接使用已有 [两岸根号及对数](SEED-LOG.md) 和 [Real.exp_one_lt_three](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Complex/ExponentialBounds.lean#L47)。许可为 Apache-2.0。
* 数值核对采用 $\operatorname{Re}w\in\{-10,-1,0,1,2\}$、$\operatorname{Im}w\in\{-100,-8,-1,0,1,8,100\}$。1024 等分复值 Simpson 公式核对 35 组变换，最大绝对误差小于 $6\cdot10^{-10}$。另用 $s=e^j+100$，$j=16,17,20,25,30,32$，每组全区 257 点及窄区 8 点核对上下界，1590 组中最小的 $h$ 约为 3.020272。
* 首轮核验发现推前的谓词、积分中的恒等函数、实变量类型和 `physicalh` 展开需要显式指定，已向主端说明。主端修订后两模块已分别于 06:18:53、06:19:38 UTC [编译通过](verification/Build.tsv#L183-L184)。[扇区](SEED-SECTOR.md)与[偏波上界](SEED-L1.md)由 [SeedHigh](../output/Froissart/SeedHigh.lean) 接入同一振幅。
