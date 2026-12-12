# 割线边值与偏波投影

以下定理使用 [锁定定义](../input/atlas/Definition.lean)，没有导入带占位的 Challenge。命名空间为 `Froissart`。**这些结论验证了边界、合成与投影步骤，尚未给出满足全部偏波酉性的振幅。**

## 核验状态

| 范围 | 实测状态 |
| --- | --- |
| 前八个模块 `BoundaryHolder`、`BoundaryWave`、`Boundary`、`BoundaryFloor`、`BoundaryAlgebra`、`BoundaryLift`、`BoundaryPair`、`BoundaryParametric` | 1,500 行。各模块已编译。2026-12-12 03:40:33 UTC [声明审计](../draft/BoundaryAudit.lean) 返回 0，所列 44 个声明的传递公理均为 `propext`、`Classical.choice`、`Quot.sound`，详见 [实际输出](../draft/BoundaryAudit.log) |
| [BoundaryDensity](../output/Froissart/BoundaryDensity.lean) | 754 行。03:51:39 UTC 同一增量队列返回 0，零警告。SHA-256 为 `67bd7148615a33aab7ffd3fd22eebc384fcdd197e826ffec356a749a17a501f5`。已在 [Core](verification/Core.log) 和 [Compact](verification/Compact.log) 中单独检查公理 |
| [BoundaryEnergy](../output/Froissart/BoundaryEnergy.lean) 与 [BoundarySeed](../output/Froissart/BoundarySeed.lean) | 592 和 336 行。分别在 04:41:39、04:43:17 UTC 通过，均无警告。真实接口及公理见 [Compact](verification/Compact.log#L358) |
| [BackgroundWave](../draft/BackgroundWave.lean) | 2026-12-12 04:23 UTC 已写 694 行**未编译证明稿**。依赖 `Froissart.BoundarySeed` 与 [Inversion](../output/Froissart/Inversion.lean)。本阶段未运行 Lean 或公理审计 |
| [SeedForward](../draft/SeedForward.lean) | 2026-12-12 04:38 UTC 已写 681 行**未编译证明稿**。本地依赖 `Wave` 与 `CauchyJump` 已构建。未排 Lean 或公理核查 |

验证链先构建 `BoundaryDensity`、`CauchyJump`，再导入能量模块。种子平方根依赖 `BoundaryPair`。04:45 UTC 的 [审计入口](verification/Compact.lean) 含 [边界声明](../draft/BoundaryFinal.lean)，结果见完整输出。对条件引理不运行整题 Comparator。

## 题面与原稿对应

| Lean 源码和声明 | 数学内容与来源 | 仍需给定的条件 |
| --- | --- | --- |
| [Boundary](../output/Froissart/Boundary.lean) 的 `common_approach_path`、`approach_neBot`、`bank_eq_of_open_lips` | 每个标签的趋近滤子非平凡。标签只需在已越过端点的割线上相同，端点异号也能共用路径。用于 [题面](../input/atlas/statement.md) 的交点和端点 | 比较边值时须来自同一振幅且满足 `HasBankValues` |
| 同文件的 `bank_map`、`bank_crossing`、`upperTrace_crossing` | 将域内连续对称性传至边值。$t,u$ 交换在所有 $s\ge4$、$t\in\mathbb R$ 上成立 | 域内交换等式和边值，不另假设边界交叉 |
| [BoundaryHolder](../output/Froissart/BoundaryHolder.lean) 与 [BoundaryWave](../output/Froissart/BoundaryWave.lean) 的 `continuousOn_upperTrace`、`partialWave_intervalIntegrable` | 共同指数及每个紧集的常数给出闭面连续性，继而保证投影可积。全上侧的实 $s$ 割面包含任意实 $t$ | `HasBankValues` |
| `partialWave_rescale`、`continuousOn_partialWave`、`partialWave_threshold` | [S 波稿](../input/manuscript/work/elastic-low-wave.md) 开头的精确系数 $\sqrt{(s-4)/s}/4$。每个偏波在 $[4,\infty)$ 连续，特别得到题面 $4$ 和 $16$ 两处的要求 | 换元只需 $s\ge4$。连续性只需 `HasBankValues` |
| [BoundaryFloor](../output/Froissart/BoundaryFloor.lean) 的 `exists_uniform_sWave_re_floor` 和 `sWave_floor_of_elastic` | [有限能稿](../input/manuscript/work/finite-energy-margin.md) 中固定高能起点后的低能储备。可在先选的区间上取 $c=A_{\mathrm{seed}}(4,0)_{\mathrm{Re}}/24$，得到 $\operatorname{Re}a_0\ge c\varepsilon\sqrt{s-4}$ | 种子阈值实部严格为正，完成振幅与种子的差在相应物理转移动量上一致为 $O(\varepsilon^2)$。得到虚部下界还用到该 S 波的弹性恒等式 |
| [BoundaryAlgebra](../output/Froissart/BoundaryAlgebra.lean) 的 `AnalyticBlock`、`bank_add`、`bank_mul` | [主稿](../input/manuscript/output/existence-proof.md) 相加时可统一 Hölder 指数，乘法用局部有界性，增长指数单独记录。每个边值仍是同一域内函数的极限 | 各分量须逐个给出全纯、Hermitian、增长与边界。单项允许无交叉对称性 |
| [BoundaryLift](../output/Froissart/BoundaryLift.lean) 的 `SlitBlock.channelSumBlock`、`channelSum_of_bounded`、`SlitBlock.channelProductBlock` | [单谱提升](../input/manuscript/work/elastic-low-wave.md) 的三通道和与 [延迟种子](../input/manuscript/work/delayed-seed.md) 中的乘积背景 $G$ | 需要一元函数及上下侧图，在割线外一致且各自有紧集 Hölder 界。给出三项的全纯、边界、增长与对称性，不会自动给出弹性恒等式 |
| [BoundaryPair](../output/Froissart/BoundaryPair.lean) 的 `PairBlock.overlap`、`PairBlock.limit`、`PairBlock.sixSumBlock` | [六项重构](../input/manuscript/work/filtered-reconstruction.md) 的有序核。四个闭半平面乘积上的界推出所有联合趋近的极限，拉回并求和后增长指数不变 | 四张图只要求在各自范围内与同一全纯核一致并满足紧集 Hölder 界，交叠相容性由共同路径推出 |
| 同文件的 `PairBlock.upperTrace_sixBanks_im`、`tJump_sixBanks`、`stJump_sixBanks`、`stJump_channelBanks` | 上侧物理虚部、反馈行、两种有序方向各计一次，且单谱提升的双跳跃恒为零 | 跳跃采用未除以 $2i$ 的差。要删去其中一个方向仍需核的谱支撑分离 |

## 逆能量积分

[BoundaryDensity](../output/Froissart/BoundaryDensity.lean) 与 [BoundaryEnergy](../output/Froissart/BoundaryEnergy.lean) 使用 `Froissart.Reconstruction`。对 [重构稿](../input/manuscript/work/filtered-reconstruction.md) 的高能行，令 $x=1/y$、$f_z(x)=x^2 E_{1/x}(z)$，在 $x\le0$ 处延零，记 $C f(w)=\int_{\mathbb R}f(x)/(x-w)\,dx$。在一个有序方向上用

$$
\int_0^\infty \frac{s^2 E_y(z)}{y^2(y-s)}\,dy
=s^2\big[C f_z(0)-C f_z(1/s)\big].
$$

取边值时 $1/s$ 交换上、下半平面，两项应用同一侧 Cauchy 图。$s=0$ 在右式中按 Lean 的总函数约定取值为零，全纯性另由积分式证明。$1/\pi$ 在有序六项求和后统一乘入。

| 声明 | 已编码的数学步骤 | 输入要求 |
| --- | --- | --- |
| `TailEstimate.density`、`TailEstimate.raised` | 邻近能标的对数 Hölder 控制推出全实轴上紧支撑的 $\mu$-Hölder 密度。若起始阶为 $1-\mu$，先乘 $y$ 后得 $2-\mu$ 阶估计 | $0<\mu<1$，低于 $4$ 延零，每个 $y>0$ 的大小界及 $y\le w\le 2y$ 的增量界 |
| `Density.bank_zero`、`Density.integral_of_offSpectrum`、`Density.norm_twiceBank_le` | 逆能量端点两个 Cauchy 极限均为普通积分。核由 $|x|^{\mu-1}/(1+|x|)$ 控制。增长界为 $C'\lVert s\rVert^{2-\mu}$，全局界不限制转移变量大小 | $f(0)=0$ 由支撑推出。增长界的常数由各转移变量共用的 Hölder 常数控制 |
| `Rows.holder`、`Rows.differentiableOn_oriented`、`Rows.reconstruct` | 四张闭图均有联合 Hölder 界。通过紧球上一致远离核极点和可积控制推出联合全纯性，含 $s=0$。三通道重构给出同一振幅的边值 | 固定转移的各行有统一密度界，固定能量的转移函数全纯且满足共轭，紧转移集的矩形差有乘积界 |
| `Family.oriented_integral`、`Family.reconstruction` | 用实轴倒数映射的 Jacobian 证明原能量积分绝对可积和精确恒等式。六项重构满足两个对换和 $0<2-\mu<2$ 的 `AnalyticBlock` | 原能量上的 `Family`，包括转移变量各侧图和局部混合界 |
| `TailEstimate.of_log_power`、`Family.ofSeparate` | 原包络 $y^P$ 与 Hölder 指数 $\alpha$ 可分开给出，取 $0<\mu\le\min(2-P,\alpha)$。只有分变量 Hölder 界时对矩形差插值，降至 $\mu/2$ | 降指数只在已给定谱数据后用于边值验证。反复应用会损失指数，不能用来代替固定指数的压缩映射估计 |

[耦合映射稿](../input/manuscript/work/coupled-map.md) 的不连续量以未除以 $2i$ 的 `tJump` 表示。`conjugate_bank` 和 `physical_tJump` 只用同一振幅的域内 Hermitian、交换等式和题面边值，证明物理区的跳跃为 $2i\operatorname{Im}A$。`Family.feedback` 把有序方向各自的能量与转移跳跃分别保留。`Family.high_feedback`、`Family.compact_feedback`、`Family.gap_feedback` 在对应的支撑条件下分别化成两项高能行、普通能量积分、零。`Family.high_absorption` 和 `Family.compact_absorption` 以同一上侧迹给出完整物理区间上的虚部。`transferJump_cauchy` 用归一化的转移 Cauchy 积分计算 $2i\eta_y(x)$，`Family.light_double_jump` 据此给出谱矩形上的 $(2i)^2\eta_v(x)$。高能支撑与转移谱间隙均为明列假设。

这些定理复用本单元的 [Cauchy 界与跳跃](CAUCHY.md)。尚须给出满足相应条件的实际滤波行和标量提升、证明定点存在、核实所有偏波余量。严格次二次增长足以支持两次减除，单凭这一界不能推出物理前向截面的主项或估计。

## 双谱与投影的接口

1. 对每个 $y>Y$，令 $\eta_y$ 为包含轻谱 $\sigma_y$ 和有符号重谱补偿的实密度，作为复数值函数输入。给出 `Cauchy.Regular` 与支撑 $J=[4,L]\cup[R_1,R_2]$，其中 $L<R_1<R_2<Y$。令 $F(y,z)=C\eta_y(z)/\pi$，$G(y,b,z)=\mathrm{bank}(\eta_y,b,z)/\pi$。在 $0<y\le Y$ 两者置零。这里 $G$ 表示转移图，和延迟种子的背景符号无关。按 `Family` 的定义另证全转移范围上的能量估计与闭图局部混合界。只给出逐行正则性还不够。
2. `transferJump_cauchy` 以 $G(y,+,x)-G(y,-,x)=2i\eta_y(x)$ 把谱行送入 `Family.feedback`。若 $4\le x\le H<L$ 且 $v>Y$，延迟支撑使反向项为零，轻区有 $\eta_v(x)=\sigma_v(x)$。`Family.light_double_jump` 所得的 `stJump` 是 $(2i)^2\sigma_v(x)$。单谱提升由已验的 `stJump_channelBanks` 消去。这里的 $\sigma$ 包含原稿在相应区间上施加的权重、截断与缓冲，只有满足原稿给出的恒等区间条件才能进一步换为定点未知量。
3. 若 $s>Y$，转移支撑要求保证每行在 $s$ 的两侧一致，可用 `Cauchy.bank_off`。于是 `Family.high_absorption` 给出物理迹虚部 $F(s,t)+F(s,4-s-t)$。若 $4\le s\le H<Y$ 且 $4-s\le t\le0$，则 $t,u<Y$。此时 `OffSpectrum.of_gap` 排除两个核极点，`Family.compact_absorption` 拟给出
   $$
   \operatorname{Im}\mathcal C(s+i0,t)=\frac1\pi\int_Y^\infty\sigma_y(s)\,[K_2(y,t)+K_2(y,4-s-t)]\,dy.
   $$
   草稿中的 `realKernel y t` 正是 $t^2/[y^2(y-t)]$，$\sigma$ 的参数顺序是先 $y$ 后 $s$。该公式只描述六项重构，种子和单谱提升的虚部需分别相加。
4. 用已验的 `partialWave_rescale`，令 $v=\sqrt{(s-4)/s}$、$\delta=s-4$。在实密度可测且 $|\sigma_y(s)|\le M y^p$、$p<2$ 的条件下，换序可用 $y^{p-3}$ 控制，$t\leftrightarrow u$ 使两项相等。每项的角平均是 $J_2(s,y)=\delta^2 y^{-3}\int_0^1\theta^2/(1+\delta\theta/y)\,d\theta$，故 $\operatorname{Im}a_0[\mathcal C]=v\pi^{-1}\int_Y^\infty \sigma_y(s)J_2(s,y)\,dy$。再除以 $v^2$ 得到原稿 $d_q$，通过 $\sqrt{s}\delta^{3/2}$ 的形式连续延至阈值零值。此换序和标量算子估计由单谱投影部分另行处理。`Family.compact_absorption` 本身没有证明投影换序或弹性恒等式。
5. 对 $\ell>0$，两次减除留下的角度无关项为 $-2/y+\delta/y^2$，利用与常数的正交性消去。奇波另由交换对称性消去。剩余偶波仍需相应的解析展开、交换积分和双谱核定理才能推出弹性关系。

## 延迟背景

[BoundarySeed](../output/Froissart/BoundarySeed.lean) 在 `Froissart.Background` 下对应 [延迟种子稿](../input/manuscript/work/delayed-seed.md) 的 $f(z)=(\sqrt{T}+\sqrt{T-z})^{-1}$ 及 $G=f(s)f(t)+f(t)f(u)+f(u)f(s)$。`block` 和 `product_block` 给出 $T\ge4$ 时的有界解析块，使用符号相反的平方根边值处理 $T-z$。`positive_below`、`positive_threshold`、`absorption`、`product_jump` 与 `product_gap` 分别计算延迟阈值下的正实性、两粒子阈值、阈值上的吸收公式、双跳跃和谱间隙。这里只处理背景 $G$，不含种子的对数与截距微分项，$G$ 本身没有原题的大能增长。`smallRoot_block` 将同一平方根论证用于 [滤波稿](../input/manuscript/work/conformal-spectral-filter.md) 的重割线 $[V,U]$。若 $4\le V$ 且 $U-V\ge1$，两根在同一闭象限，和的模至少为 $1$。差与和之比的模至多为 $1$，在每一张闭图上有常数 $4$ 的 $1/2$-Hölder 界。此处取分子为 $\sqrt{U-z}-\sqrt{V-z}$，实轴 $z<V$ 上对应滤波稿的 $r=-w$。

## 偶波吸收下界（BackgroundWave 待验）

[早期背景证明稿](../draft/BackgroundWave.lean) 对应 [种子有限能正性](../input/manuscript/work/seed-finite-energy.md) 中的背景 $G$ 和 [有限能余量](../input/manuscript/work/finite-energy-margin.md) 的前段。这里将延迟阈值固定为 $17$，取 $B_G=\operatorname{channelProductBanks}(\operatorname{chart} 17)$，$g_n(s)=\operatorname{partialWave}(B_G,n,s)$。稿中的 `Froissart.transferJump` 来自 [Projection](../output/Froissart/Projection.lean)，表示固定上侧 $s$ 时 $t$ 两侧之差除以 $2i$。前述 `Reconstruction.transferJump` 则是谱行的原始差，两者的归一化不同。

* 记 $h(x)=\sqrt{\max(x-17,0)}/x$。当 $s>17$ 且 $t>4$，$u=4-s-t<17$。`Background.product_transfer` 与 `product_transfer_im` 用三项乘积中的两项跳跃给出 $\operatorname{Abs}_t G=(f(s+i0)+f(u))h(t)$，从而 $\operatorname{Im}\operatorname{Abs}_t G=h(s)h(t)\ge0$。这里保留了整个半轴，包含 $4<t\le17$ 时的零值。
* 对偶数 $n\ge2$，`Amplitude.lower_of_transfer_strip` 复用 [反演稿](../output/Froissart/Inversion.lean) 的 `Amplitude.inversion`、[投影](../output/Froissart/Projection.lean) 的 `jump_im` 及 [Heine 积分下界](../output/Froissart/Wave.lean) 的 `scaled_qLeg_lower`。对有界转移带 $[l,r]\subset(4,\infty)$，若该带上的虚部下界为 $m\ge0$、其余处非负且 $c>1$、$c^2r\le b$，则下界为
  $$
  \frac{2(r-l)\operatorname{arcosh}(c)}{\pi\sqrt{s(s-4)}}\,m\,\exp[-(n+1)\alpha(s,b)].
  $$
  该步的前提是同一振幅的 `Amplitude p A B`、$0\le p<2$ 和 $s>4$。这里没有对背景另设 Stieltjes 表示或独立的边界反演条件。
* `Background.higherWave_lower` 取 $[l,r]=[17.01,17.02]$，$m=h(s)\sqrt{0.01}/18$，$c=1001/1000$，$b=171/10$。有 $c^2r=17.05405702<17.1$。挪出一个 $e^{-\alpha(s,17.1)}$ 后，`higherReserve s` 是与 $n$ 无关的正连续系数。这里将原稿随 $n$ 缩小的积分区间改为固定区间，换取稍弱的指数 $17.1$，没有声称得到原稿在 $17$ 处带 $(n+1)^{-2}$ 的估计。
* `Background.product_sWave_pos` 单独积分物理行 $h(s)(f(t)+f(u))$，用 $P_0=1$ 和区间非退化得到严格正性。令 $R(s)=\min(\operatorname{Im}g_0(s),\operatorname{higherReserve}(s))$。`reserve_lower` 以 $R(s)e^{-n\alpha(s,17.1)}$ 控制全部偶波，`wave_pos` 适用于每个 $s>17$。`compact_seed` 在任意非空紧集 $K\subset(17,\infty)$ 上取 $R$ 的最小值，`early_seed` 专取 $K=[35/2,22]$，可按区间包含关系接到 [Compact 稿](../output/Froissart/Compact.lean) 的早期区间。奇波沿用 `Amplitude.odd_wave`。
* 完整延迟种子还要控制三个对数项可能带来的负吸收。上述背景估计不证明这些项的比较界，也不推出二次酉性不等式。拟核验的主要声明为 `Amplitude.lower_of_transfer_strip`、`Background.product_transfer_im`、`Background.product_sWave_pos`、`Background.wave_pos`、`Background.early_seed`。

## 背景扇形与组合（BackgroundWave 待验）

[同一草稿](../draft/BackgroundWave.lean) 的 `Background.productTrace` 是 $B_G$ 的缩写。`upperTrace_norm` 用 $|f(s+i0)|\le1$ 和两个实变量的 $f(t),f(u)\le1/2$ 得到物理迹范数至多 $2$，故 `wave_norm_le_one` 在所有 $s\ge4$ 和所有次数上给出 $|g_n|\le1$，并由 `forward_zero` 得到 $G$ 的归一化截面极限为零。

当 $s\ge35/2$ 时，$|f(s+i0)|=1/\sqrt{s}\le 6h(s)$。若 $s\le2(17-x)$，则 $f(x)\le2/\sqrt{s}$。物理行中的 $t,u$ 至少一项满足此式，转移跳跃中的 $u$ 也满足此式。因此物理行的范数至多为其虚部的 $18$ 倍，转移跳跃有相同界。前者用于零波，后者经正权反演用于 $n\ge2$ 的偶波。由此 `wave_sector` 给出 $|g_n|\le18\operatorname{Im}g_n$，所以 $|g_n|^2\le18\operatorname{Im}g_n$。`Background.seedInput` 的目标为 [Projection](../output/Froissart/Projection.lean) 中的三项种子条件 `SeedInput productTrace 18`。它不要求 $G$ 有正的 Froissart 系数。

给定其他三项的同一振幅及其迹 $B$，记 $z=a_n[B]$、$g=g_n$，$K,D,E\ge0$。`Comparison` 要求 $4<s\le17$ 的偶波为实数，$s>17$ 时 $\operatorname{Im}z\ge-K\operatorname{Im}g$，且 $s>35/2$ 时
$$
|z|^2\le D(\operatorname{Im}z+K\operatorname{Im}g)+E\operatorname{Im}g.
$$

* `sector_square` 由 $0\le\operatorname{Im}d\le M$、$|\operatorname{Re}d|\le C\operatorname{Im}d$ 得 $|d|^2\le M(1+C^2)\operatorname{Im}d$。`split_sector` 将此用于直接两项之和 $d$，再加入满足 $|w|\le K\operatorname{Im}g$ 的交叉项 $w$。
* `Comparison.of_split` 对 $Y\ge35/2$ 要求在 $(17,Y]$ 给出符号比较，在 $(35/2,Y]$ 给出 $|z|^2\le E_0\operatorname{Im}g$，在 $s>Y$ 给出上述 $z=d+w$ 的分解。可取 $D=2M(1+C^2)$，$E=\max(E_0,2K^2)$。这里没有预设直接项在低能区也满足高能扇形。
* `Comparison.assemble` 使用 $\kappa>K$ 和实际迹 $\kappa B_G+B$。由 `partialWave_scale_add`，其偏波为 $\kappa g+z$，虚部下界为 $(\kappa-K)\operatorname{Im}g$。早期常数因此乘上 $\kappa-K$，高能和中段共用二次常数
  $$
  2D+\frac{2(E+18\kappa^2)}{\kappa-K}.
  $$
  同一组合振幅继承原 $B$ 的光学极限、解析块、交叉对称性及全部种子条件。此处 $B$ 必须来自满足 `Amplitude p A B` 的同一 $A$，且 $p\ge0$。三项对数项在紧能区的比较、在高能区的直接扇形与交叉误差、以及其正向增长系数仍需独立给出。

## 正向普通极限（SeedForward 待验）

[SeedForward](../draft/SeedForward.lean) 在 `Froissart.SeedForward` 下拟验证 [延迟种子稿](../input/manuscript/work/delayed-seed.md) 的正向极限步骤。这里 $d=\gamma'(0)$、$m=\bar\lambda$，$L$ 是割线起点左侧、实参数 $1$ 处的对数平滑值。对上侧能量极限，$x-z$ 从下半平面趋向负实轴，故 $H_0=h-i\pi$。用 `exp_phase`、`principal_im` 得
$$
\operatorname{Im}\big[-dm e^{H_0/2}(H_0^2+\pi^2)\big]=dm e^{h/2}h^2.
$$
若 $h(s)-2\log s\to-L$，则 $e^{h/2}/s\to e^{-L/2}$，$h/\log s\to2$，$\sqrt{s(s-4)}/s\to1$。`optical_limit` 以锁定题面的 $8\pi$ 归一化得到
$$
\lim_{s\to\infty}\frac{\operatorname{crossSection}(B,s)}{(\log s)^2}
=32\pi d m e^{-L/2}.
$$
其上侧迹误差假设是最终不超过 $s$，可由任何固定有界误差给出。

* `OnWindow μ` 只要求概率测度 $\mu$ 集中于 $[18,19]$。`realLog μ v` 是 $\int\log|x-v|\,d\mu(x)$，`smear μ z` 是 $\int\operatorname{Log}(x-z)\,d\mu(x)$。`OnWindow.realLog_one` 保证 $\log17\le L\le\log18$。当 $s\ge38$，$|x-s|$ 与 $|x-(4-s)|$ 均在 $[s-19,s+19]$ 中。对比值和倒数各用 $\log a\le a-1$，每项误差至多 $38/s$，`OnWindow.profile_error` 对和给出 $76/s$。
* `OnWindow.forwardH_upper` 对实际复对数积分的 $L(z)+L(4-z)-L(1)$ 取上侧极限。在离支撑至少 $2$ 的实点 $v$ 附近，半径 $1$ 内以 $20+|v|+\pi$ 控制复对数范数，故可用支配收敛。该步骤不要求一般谱窗内部端点正则性，也没有推出它。
* `forward_bank` 将真实振幅在 $(z,0)$ 的上半平面趋近送入锁定 `approachSet`。`OnWindow.limit_of_two` 的输入为 `HasBankValues A B`、域内正向恒等式 $A(z,0)=F_0(H_0(z))+R(z)+S(z)$ 和两个余项在足够大能量的上侧邻域各有统一常数界。无需给两个余项另行指定边值。由 `smear_density`、`realLog_density`、`limit_of_density` 可直接换回非负、归一化实密度 $\sigma$ 的 Lebesgue 积分约定。
* `beta_zero` 给出 $\beta(0)=1$，`trajectory_deriv` 由平方根恒等式微分给出 $d=g/(4a)$，$a=\sqrt{17}$。`mean_mem` 与 `selected_coefficient_pos` 处理 $g=1/2000$ 以及支撑在 $[1,2]$ 的概率分布，因 $1\le m\le2$ 而得正系数。该极限可作为 `Background.Comparison.assemble` 的光学输入。背景 $G$ 的加入保持此系数。
* `divided_limit` 先在 $w$ 变量中处理 $\Gamma(H,r+\lambda\gamma(w))-\Gamma(H,r+\lambda\gamma(-w))$ 除以 $w$ 的复极限，再代入 $w=\sqrt v$。由 $\gamma(0)=0$，在 $\cos(\pi r/2)\ne0$ 时可去值为 $2\lambda d\,\partial_r\Gamma(H,r)$。`removed` 直接使用原商的穿孔极限。`average_eq` 利用这个值对 $\lambda$ 的线性，先对概率分布积分，避免交换求导和积分。
* `gammaSlope_deriv_zero` 给出 $\partial_r^2\Gamma(H,0)=-e^{H/2}(H^2+\pi^2)/4$。`average_deriv` 与 `intercept_formula` 再乘原始因子 $2\beta(0)$，在每个固定的复参数 $H$ 上得到前文使用的 $F_0$。这一部分复用已有导入链中的 Mathlib 三角函数求导和差商极限，没有新加依赖。
* 尚缺整体种子的解析构造、在同一振幅上识别该零转移项和两个交叉项、交叉项的实际界及前节的比较条件。本节是未核稿，与那些尚缺的输入分列。

## 复用与范围

* 已核对最新 [TauCeti 的局部 Hölder 空间](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/Holder/Loc.lean) 与 [代数](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/Holder/Algebra.lean)、[PaperLib 紧区间空间](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Holder/CompactInterval.lean)、[OpenAI 的乘积](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/AncientFlat/Regularity/HolderProducts.lean)。这些分别以开集、带范数的空间、实紧区间或抛物距离为环境。这里直接使用题面的普通距离、不要求全局常数，调用 Mathlib 的紧性、实幂与连续性结论。
* 换元直接用 `intervalIntegral.smul_integral_comp_mul_sub`，连续性用 `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`。两者来自锁定 Mathlib `31ce06ea`。在 $s=4$ 处单独处理退化区间。
* [BoundaryParametric](../output/Froissart/BoundaryParametric.lean) 抽取 Bastiaan J Braams 的 [lean-DLMF 文件](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMFMathlib/Analysis/Complex/ParametricHolomorphy.lean) 第 1–12、50–127、191–331 行。原文件 SHA-256 为 `d447d7b6e38d2b8fa029db3c21344085f6690900bad217466820ac3c4bddd771`，许可为 [Apache-2.0](../output/vendor/DLMF.LICENSE)。沿用声明名和证明主体，仅修改文件说明、结束命名空间，并把旧版标量 `ContinuousLinearMap.smulRightL` 改为锁定版本的 `StrongDual.smulRightL`。作者版本是 Lean 4.36.0、Mathlib `fc4f59e5`。
* 这段积分全纯性证明只导入 Mathlib。在同一任务中还比对了 [TauCeti](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/Complex/ParametricIntegralHolomorphy.lean) 和 [PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/SeveralComplexVariables/HolomorphicIntegral.lean)。前者经 Osgood 与多圆盘 Cauchy 积分，后者允许更弱的局部 $L^1$ 条件但参数类型是 `Fin d → ℂ`。本题可直接用 DLMF 的有限维参数版与可积控制函数。
* [BoundarySeed](../output/Froissart/BoundarySeed.lean) 逐字取用 [TauCeti 复平方根](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/Complex/Sqrt.lean#L51-L54) 第 51–54 与 [135–144 行](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/Complex/Sqrt.lean#L135-L144)。原文件 SHA-256 为 `2e788b7bca472ab7d197064c0f60f72f9afcfc84e55a6bfe1f9d259f178ff130`，保留原作者、[Apache-2.0 许可](../output/vendor/TauCeti.LICENSE) 和声明名。其余平方根与解析性引理直接使用锁定 Mathlib。
* 正向极限步骤核对了本机三家查重记录、缓存公开源码及 [PaperLib 的 Sokhotski 极限](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Complex/SokhotskiLimit.lean)。该文件处理正则化 Cauchy 核与二次相位，未发现可直接导入的本题平滑对数或 $32\pi$ 极限。草稿直接用锁版 Mathlib 的 [负实轴下唇对数极限](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L222-L233)、[复指数相位](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L1243-L1249)、[支配收敛](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Integral/DominatedConvergence.lean#L67-L75) 和 [带密度积分](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean#L318-L321)。新稿没有移入外部证明源码。

## English summary

The bank geometry is verified for the pinned two-variable definition. Every approach filter is nontrivial, including at a double endpoint. Two systems of traces for the same amplitude agree whenever their signs coincide on the open lips. Consequently the physical $t,u$ exchange and both partial-wave thresholds follow without additional boundary assumptions. Independent closed half-plane charts give the full joint limit of an oriented kernel. The six-term sum preserves the prescribed exponent, and its mixed jump counts both orientations once. These are analytic and algebraic components. A proof of the coupled spectral fixed point and all-spin margins is still required.

The compiled reciprocal-energy module proves that a common logarithmic Hölder bound yields a compact density. The oriented integral in the reciprocal coordinate extends holomorphically across zero, with compatible charts and global growth of order $2-\mu$ for $0<\mu<1$. Its transitive axiom audit is pending. The unbounded-energy substitution, support-separated feedback and explicit square-root background are drafted in `BoundaryEnergy` and `BoundarySeed`. Neither draft has been compiled yet.

The uncompiled `BackgroundWave` draft uses the normalized transfer jump of the explicit product background. It restricts the nonnegative inversion integral to a fixed strip from 17.01 to 17.02 and treats spin zero directly. The resulting proposed estimate is uniform in every even spin on the closed energy interval from 17.5 to 22, using the enlarged transfer 17.1. The same draft derives a quadratic constant 18 for the product background and gives a conditional theorem for adding it to the actual remaining seed trace. Control of the logarithmic seed terms remains separate.

The uncompiled `SeedForward` draft derives the forward intercept formula from the removable divided difference, computes its imaginary part on the upper bank and reduces the coefficient to an ordinary limit. The proposed proof obtains the bank of the actual smeared logarithm from its lower complex lip and shows an error at most $76/s$ for the real profile. With a bounded remainder, the resulting optical coefficient is $32\pi\gamma'(0)\bar\lambda\exp(-L(1)/2)$. The forward identity of the remaining seed construction and the bounds on its crossed terms are still required.
