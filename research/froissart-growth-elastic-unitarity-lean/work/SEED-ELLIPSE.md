# 光学种子的椭圆投影和背景比较

命名空间为 `Froissart.SeedEllipse`。六个模块已编译。见[构建记录](verification/Build.tsv)、[类型和传递公理](verification/Seed.log#L1005)及[状态](STATE.md)。`Slope` 同时容纳原稿带正割因子的 `secant` 和变体去掉该因子的 `plain`。以下正割计算只用于前者，两者均给出所需的复指数包络。

## 与原稿的边界

[原稿的有限能区比较](../input/manuscript/work/seed-finite-energy.md#angular-comparison-lemma)中，轨迹与背景同在 $17$ 起割，需要短割线的跳跃估计。[高能交叉项](../input/manuscript/work/delayed-seed.md#explicit-delayed-froissart-seed)第 317–367 行以背景对交叉误差作全偏波比较。

这里沿用[新种子方案](SEED.md)。背景起点仍为 $17$，光学部分的割线移至 $19$。对数改用[同标签的双平方根闭式](SEED-LOG.md)，其分支点为 $20,21$。光学部分减去 $L(v)$，幂因子取 $M=8$。[实际高能扇形](../output/Froissart/SeedHigh.lean)取 $Y=e^{16}+100$，下面的比较只需 $Y\ge19$ 和实际的扇形输入。谱行起点 $144/7$ 属于另一项构造。Atlas 的弹性终点仍为 $16$。

## 模块和接口

| 模块 | 主要内容 | 本单元直接依赖 |
| --- | --- | --- |
| `SeedEllipseCore` | `wave`、`wave_bankSlice`、`wave_le_closed`、`compact_maximum_of_block` | `EllipseIntegrated`、`BoundaryAlgebra`、`RateFixed` |
| `SeedEllipse` | `wave_le_maximum`、`wave_le_high`、`partialWave_le_compact` | 上一行、`EllipseExtension`、`Wave` |
| `SeedEllipseComparison` | 低能实性、`partialWave_split`、`comparison_of_terms` | `SeedEllipse`、`SeedReserve`、`BoundaryEnergy` |
| `SeedEllipseLog` | `crossedH_analytic`、`crossedH_norm`、`beta_norm` | `SeedEllipse`、`SeedLog` |
| `SeedEllipseSlope` | `Parameter`、`slope_integrable`、`crossed_analytic`、`exists_crossed_bound` | `SeedEllipseLog`、`SeedForward`、`BoundaryParametric` |
| `SeedEllipseOptical` | `exists_crossed_wave_bound`、`comparison_of_crossed` | `SeedEllipseSlope`、`SeedEllipseComparison` |

## 全偏波投影

设 $s\ge35/2$，$0<\tau\le171/10$，$r=e^{\alpha_s}$，其中 $\alpha_s=\operatorname{arcosh}(1+2\tau/(s-4))$。设 $T_s(z)=(s-4)(z-1)/2$，$\gamma_r$ 为余弦变量的椭圆。在 $g\circ T_s$ 于闭椭圆的邻域解析，且 $|g(T_s(\gamma_r))|\le K$ 时，`wave_le_closed` 给出

$$
\left|\frac14\sqrt{\frac{s-4}{s}}\int_{-1}^1 g(T_s(z))P_n(z)\,dz\right|
\le \frac{6Ks}{\tau}e^{-n\alpha_s}.
$$

此处 $g$ 可为单独的非对称项，$n$ 包含零。对右端点 $\tau=171/10$，`wave_le_maximum` 只要求 $\Re t,\Re(4-s-t)<19$ 中的解析性与上面的轮廓界。`wave_le_high` 把 $K/s^3$ 的轮廓界变为 $(6K/\tau)s^{-2}e^{-n\alpha_s}$。

[椭圆投影](../output/Froissart/EllipseProjection.lean)给出精确的 $\pi i$ 归一化。[Neumann 核估计](../output/Froissart/EllipseBound.lean)给出 $|Q_n|\le6\log(1+x)e^{-n\alpha_s}$，其中 $x=(s-4)/\tau\ge2/3$。原有 $\tau<4$ 的速度上界在低能端不再适用，所以保留以下两个因子。

* 对 $\log$ 在 $2$ 点取切线，$\log(1+x)\le \log 2+(x-1)/2\le4x/5$。
* $|\gamma_r'|\le(r+r^{-1})/2$ 且 $(s-4)(r+r^{-1})/2=s-4+2\tau$。由 $\sqrt{(s-4)/s}\le(s-2)/s$ 得 $\sqrt{(s-4)/s}(s-4+2\tau)\le5s/2$。最后一步在 $\tau=171/10$ 时等价于一个在 $s\ge35/2$ 上为正的二次多项式不等式。

两式与积分区间长 $2\pi$ 一起给出常数 $3(4/5)(5/2)=6$。`wave_bankSlice` 通过 [partialWave_rescale](../output/Froissart/BoundaryWave.lean#L84) 直接识别 Atlas 积分。在 $[35/2,Y]$ 上，[bank_poly_bound](../output/Froissart/EllipseBank.lean) 把全域增长界传给所有岸，配合 [norm_ellipseTransfer](../output/Froissart/EllipseIntegrated.lean#L60) 得统一 $K$。最大值本身只用 `AnalyticBlock`。[UpperExtension.analytic](../output/Froissart/EllipseExtension.lean#L322) 再给出同一个 $B$ 在扩大条带的解析性。

## 低能实性和分项

`tJump_zero_of_strip` 在交换点 $(t,s)$ 取共同路径 $(t+i\eta,s)$，$\eta\downarrow0$。第二坐标始终为实数，路径同时属于两种转移标签的原始趋近集闭包。由 `UpperExtension.closure_limit`，两条极限相等。对 $4\le s<19$ 和 $4-s\le t\le0$，该路径位于延拓的上半域。[Reconstruction.physical_tJump](../output/Froissart/BoundaryEnergy.lean#L204) 用原域上的交叉和 Hermitian 对称把这条零跳跃识别为 $2i\operatorname{Im} B_+(s,t)$。`partialWave_real` 因而覆盖所有偏波。未对延拓的域外总值施加实性。

`partialWave_split` 只在物理实段使用 $B_+(s,t)=d_s(t)+w_s(t)$。从连续的实际上岸减去解析的 $w_s$ 后得到直接项的积分恒等式，所需延拓仅作用于 $w_s$。比较不允许任意指定整条偏波序列。

## 交叉项的真实积分

记 $L_b$ 为 `SeedLog.L`，定义

$$
\begin{aligned}
H_s(t)&=L_{\mathrm{false}}(t)+L_{\mathrm{false}}(4-s-t)-L_{\mathrm{true}}(s),\\
\beta_+(s)&=\big(2\sqrt{19}\,\mathrm{chart}_{19,\mathrm{true}}(s)\big)^{16}.
\end{aligned}
$$

两个转移标签在条带中可以自由改写，能量标签始终取上岸。由 $1+|t|,1+|4-s-t|\le2s$ 及 `L_re_bound`、`L_im_le`，

$$
|\Re H_s|\le \log s+2\log2+3\log100,
\qquad |\Im H_s|\le3\pi.
$$

记 $C_H=2\log2+3\log100+3\pi$。则 $e^{2|H_s|}\le e^{2C_H}s^2$。在 $s\ge19$ 有 $|\beta_+(s)|=(2\sqrt{19})^{16}/s^8$。另有独立的 `log_decay_le`，若使用原稿形如 $Cs^{-M+g}\log s$ 的界，$M-g>3$ 即可给出 $C/(M-g-3)s^{-3}$。

以带正割因子的版本为例，令 $D(H,v)$ 为 [SeedForward.gammaSlope](../output/Froissart/SeedForward.lean#L223)，即对截距求导后的显式函数。设 $\nu$ 是实参数上的概率测度，$u,v$ 对 $\nu$ 几乎处处可测，且两者模几乎处处不超过 $1/2$。新模块中的 `crossed` 为

$$
w_s(t)=\frac{2\beta_+(s)}{\sqrt s}
\int \big[D(H_s(t),u(a))-D(H_s(t),v(a))\big]d\nu(a).
$$

`Parameter.scale` 允许 $u(a)=a\zeta$，只要 $\nu$ 集中于 $[1,2]$ 且 $|\zeta|\le1/4$。实际两条轨迹值可随 $s$ 变化。利用余弦零点的精确位置，两个正割系数在 $|v|\le1/2$ 闭圆盘上有统一界。把 $D$ 写为指数乘 $H$ 的一次多项式，再使用 $1+|H|\le e^{|H|}$，得到 $|D(H,v)|\le C e^{2|H|}$。[BoundaryParametric](../output/Froissart/BoundaryParametric.lean) 使积分对 $H$ 整解析，只要求有限测度。概率归一化随后给出统一估计

$$
\sup_{\mathrm{ellipse}} |w_s|\le K/s^6,
\qquad
|\mathcal P_{s,n}[w_s]|\le R s^{-5}e^{-n\alpha_s}.
$$

上式已舍去 $1/\sqrt{s}\le1$。符号 $K,R$ 与两条参数函数、能量和偏波无关。

## 适用范围和查重

`comparison_of_crossed` 将上式接至 [Background.Comparison.of_exponential](../output/Froissart/SeedReserve.lean#L139)。底层 [uniform_reserve](SEED-RESERVE.md) 对阈值 $17$ 的同一个背景给出 $c s^{-2}e^{-n\alpha_s}$ 的偶波吸收下界。余下输入为同一光学振幅的 `Amplitude` 与 `UpperExtension 19`、两个参数族的可测性与模界、高能物理段的加法恒等式以及直接项偶波的有界扇形。它不证明这些输入，不涉及完整振幅的非线性耦合。阶乘移位矩与实平方级数属于[直接项正性](SEED-MOMENT.md)的独立工作。

* 复用 [lean-DLMF 6f0bc494](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/Legendre/AnalyticNeumannExpansion.lean#L395) 既有移植。上游复 Legendre 系数的轮廓公式要求 $1<r<R$ 且函数在外椭圆的内部解析。本单元已有 Atlas 归一化的 `ellipseProjection` 和正向参数，故无需再移植额外的绕数库。[参数积分全纯性](../output/Froissart/BoundaryParametric.lean#L229) 也来自同一上游，适用于有限维复参数、几乎处处全纯的可测族和局部可积控制。原版为 Lean 4.36.0、Apache-2.0，见[许可](../output/vendor/DLMF.LICENSE)。
* [TauCeti e0c9948c](UPSTREAM.md) 的实外部 $Q$ 不直接给上述复椭圆估计。沿用 [EllipseBound](ELLIPSE.md) 对 Chebyshev 检验多项式的比较和其 TauCeti 正交基础。[锁版 Mathlib](../output/vendor/README.md) 直接用于 `Real.log_two_lt_d9`、`Complex.cos_eq_zero_iff`、紧集连续性和概率积分的范数界。
* 既有核验包括 [Core.log](verification/Core.log#L167) 中的岸上多项式界、轮廓公式与核界，[Compact.log](verification/Compact.log#L477) 中的物理跳跃和 [SeedReduction.log](verification/SeedReduction.log#L549) 中的上半域延拓，所列检查均只含 `propext`、`Classical.choice`、`Quot.sound`。新增模块的[独立核验](verification/Seed.log)覆盖 `wave_le_closed`、`partialWave_le_compact`、`partialWave_real`、`crossed_analytic`、`exists_crossed_bound`、`exists_crossed_wave_bound`、`comparison_of_crossed`。
