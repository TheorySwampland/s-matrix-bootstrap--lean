# S 波方程与 Hölder 代数

## 数学对应

[有限能区原稿的标量方程](../input/manuscript/work/finite-energy-margin.md#a-scalar-equation-with-a-prescribed-positive-defect) 和 [耦合原稿](../input/manuscript/work/coupled-map.md#s-wave-elimination-with-a-prescribed-positive-defect) 采用多项式更新。把 [早期稿](../input/manuscript/work/elastic-low-wave.md#local-exact-solution-including-background-absorption) 中的零储备情形记为 $e=0$。这里不依赖该稿中 Catalan 级数、解析参数依赖或相应的常数。

在任意完备实范数交换代数 $E$ 中，给定连续实线性算子 $T:E\to E$、元素 $V,b,d,e$，取 $B=b-Td$。令

$$
\max(\|B\|,\|e\|)\le\delta\le\frac1{8(1+\|V\|)(1+\|T\|)},\qquad R=8(1+\|V\|)\delta^2.
$$

[Scalar.lean](../output/Froissart/Scalar.lean) 的 `Froissart.Scalar.update_norm_le` 和 `update_contracts` 保证 $W\mapsto(B+TW)^2+V(e+W)^2$ 在半径 $R$ 的闭球内取值于半径 $R/2$ 的闭球，压缩比至多 $1/2$。`exists_unique` 与 `tendsto_solve` 由 Mathlib 的 [ContractingWith.exists_fixedPoint'](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/MetricSpace/Contracting.lean#L154-L160) 给出该球内唯一解及从零迭代的收敛。

* `solve_sub_le` 对同一个 $T,V,\delta$ 下两组输入给出 $\|\Delta W\|\le8\delta(\|\Delta B\|+\|V\|\,\|\Delta e\|)$。
* `exists_lift` 给出 $Z=W-d$ 在平移球内的唯一性和原变量方程。`lift_norm_le` 保证 $\|Z\|\le R+\|d\|$，故若 $\delta=O(\varepsilon)$ 且 $d=O(\varepsilon^2)$，则 $Z=O(\varepsilon^2)$。固定 $e$ 且 $\|\Delta b\|,\|\Delta d\|\le L D$ 时，`lift_sub_le_of_le` 保证 $\|\Delta Z\|\le 2 L D$。
* [ScalarHolder.lean](../output/Froissart/ScalarHolder.lean) 在 $[4,H]$ 上实现 $V(s)=(s-4)/s$，证明任意 $0<\mu<1$ 下的 $C^\mu$ 范数至多 2。零点无需除以 $V$。若已知 $a$ 的实部为 $v(b+TZ)$，虚部为 $v^2(e+d+Z)$，则 `lift_defect` 给出 $\operatorname{Im}a-|a|^2=v^2 e$。`solve_nonneg` 逐点证明 $W\ge0$。用 $e=0$ 或 $e\ge0$ 即可分别获得弹性等式或非负余量。
* `Froissart.BoundedHolder.mixed_increment` 对双层 Hölder 空间给出矩形增量界。这里使用全域 Hölder 半范数。原稿在对数能量变量上仅对距离不超过 1 的点对取半范数。结合两倍上确界可控制距离超过 1 的点对。

## 复用来源

Mathlib 的 [Snowflaking](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/MetricSpace/Snowflaking.lean#L398-L405) 把距离换成 $d^\mu$。以下来自 Google DeepMind [formal-papers](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) 的 PaperLib，原版 Lean 4.36.0 与 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，沿用 [Apache-2.0](../output/vendor/PaperLib.LICENSE)。保留的源段没有替换任何证明。

| 本地文件 | 原文件及范围 | 原文件 SHA-256 |
| --- | --- | --- |
| [ScalarSeminorm.lean](../output/Froissart/ScalarSeminorm.lean) | [LipschitzSeminorm.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Topology/MetricSpace/LipschitzSeminorm.lean) 的 81–130、136–143、161–176、191–224、243–253、309–318、323–333、338–361、446、568–569 行。裁去未用部分与凸性导入 | `63d9fe944f7ee6f348268a5a7d071bd386172ae93046d39e46bbee93f8d067d4` |
| [ScalarSum.lean](../output/Froissart/ScalarSum.lean) | [SumNorm.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/FunctionSpace/LipschitzSpace/SumNorm.lean#L80-L612) 的 80–612 行。改导入并公开定义，保留完备空间和代数实例 | `e4574463ec6644145fc481674a758d2a9e033b522b63bd42be1f749857cb945d` |

上游另有 [TauCeti Holder.Algebra](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/Holder/Algebra.lean)。按本机固定源码导入图，其闭包约 20 个非 Mathlib 模块。PaperLib 的两份裁剪方便复用标量或向量值空间，且能直接适配锁定环境。[OpenAI HolderAlgebra](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/AncientFlat/Regularity/HolderAlgebra.lean) 处理抛物距离的 Hölder 界，本次未移植。

## 核验范围

2026-12-12 UTC 02:58–03:05，四模块按依赖顺序在锁定 Lean 4.37.0-rc1 与 Mathlib `31ce06ea` 上编译通过。新增证明和接口 456 行，另有 732 行第三方裁剪与头部。独立导入 [ScalarCheck.lean](../draft/ScalarCheck.lean) 的 [实际输出](../draft/ScalarCheck.out) 记录完整类型及 15 项公理审计，均只含 `propext`、`Classical.choice`、`Quot.sound`。

该批已审计结果的实质条件为给定有界 $T$ 和小的正则化输入。下节记录单谱算子、具体背景估计与耦合方程的后续进展。全题与 Comparator 见 [主状态](STATE.md)。

## 二阶减除核的阈值归一化

以下为 [耦合原稿的归一化步骤](../input/manuscript/work/coupled-map.md#s-wave-elimination-with-a-prescribed-positive-defect) 的补充推导，先列实变量论证。设 $s\in[4,H]$，$a=s-4$，$y\ge Y\ge1$，$v=\sqrt{a/s}$。在物理区间 $-a\le t\le0$，记

$$
K_2(y,t)=\frac{t^2}{y^2(y-t)}=\frac1{y-t}-\frac1y-\frac t{y^2},\qquad
L(a,y)=\int_0^1\frac{\theta^2}{1+a\theta/y}\,d\theta.
$$

取 $t=-a\theta$，另一个变量 $u=-a-t$ 由 $\theta\mapsto1-\theta$ 给出同一积分。因此

$$
\int_{-a}^0(K_2(y,t)+K_2(y,u))\,dt=2a J_2(a,y),\qquad
J_2(a,y)=\frac{a^2}{y^3}L(a,y).
$$

当 $a>0$ 时，逐项积分亦得 $J_2(a,y)=a^{-1}\log(1+a/y)-1/y+a/(2y^2)$。在 $a=0$ 用上面的积分定义，值为零。全区间均有

$$
\frac{a^2}{3y^2(y+a)}\le J_2(a,y)\le\frac{a^2}{3y^3},\qquad
|L(a,y)-L(a',y)|\le\frac{|a-a'|}{4y}.
$$

最后一式来自分母相减后对 $\theta^3$ 积分。若 $\|\sigma_y\|_{C^\mu([4,H])}\le M y^p$ 且 $p<2$，令

$$
d(s)=\frac1\pi\int_Y^\infty \sigma_y(s)\,\frac{s\,v(s)(s-4)}{y^3}L(s-4,y)\,dy.
$$

假设每个点的 $y\mapsto\sigma_y(s)$ 可测。若要从投影交换积分，可用连续于 $s$ 及可测于 $y$ 推出联合可测。在这里 $K_2(y,t)\le a^2/y^3$，故 $M(H-4)^2y^{p-3}$ 是每一项的一致可积主控。由 $v^2s=a$ 得到

$$
v(s)^2 d(s)=\frac{v(s)}\pi\int_Y^\infty\sigma_y(s)J_2(s-4,y)\,dy.
$$

右端恰为含 $1/\pi$ 的双谱吸收行的 S 波。该等式在端点两边都为零，$d(4)=0$ 来自定义本身。这样可以完全避免对任意连续边值除以 $v^2$。

原稿取 $0<\mu\le1/2$。用 $|s-t|\le H|s-t|^\mu$、$|v(s)-v(t)|\le |s-t|^\mu$ 得 $P(s)=s\,v(s)(s-4)$ 的上确界至多 $H^2$、Hölder 半范数至多 $3H^2$。于是 $P(\cdot)L(\cdot-4,y)$ 的上确界至多 $H^2/3$、半范数至多 $H^2+H^3/4$。对每个 $s$ 和每个点对分别积分，使用 $\sigma_y$ 各自的上确界和半范数，即使未给出作为整个 Hölder 空间值函数的强可测性，也能得到

$$
\|d\|_{C^\mu}\le \frac{M H^2}{\pi}\left(\frac53+\frac H4\right)\frac{Y^{p-2}}{2-p}.
$$

这里用 $M y^p$ 分别界住 $\sigma_y$ 的上确界和半范数，故显式保留 $5/3$。取密度差得到同一 Lipschitz 常数。这一推导依赖真实双谱行公式、可测性和增长前提，不能为实际耦合解预设这些条件。

## 从物理输入到耦合方程

参数取自[耦合原稿](../input/manuscript/work/coupled-map.md#fixed-parameter)。`Window.standard` 取 $H=35/2,\ \mu=1/8$，单谱项截至 $r_*=H+1/4=71/4<18$。延迟阈值为 17，$Y=144/7$。记 $E=C^\mu([4,H])$，$v(s)=\sqrt{(s-4)/s}$，$V=v^2$。这里 $T$ 表示实部算子，$\lambda$ 表示 `Scalar.Coupled` 的实数参数 `L`，分别与原稿中的阈值和支撑上端分开。

* **单谱项。** [ScalarOperator.lean](../output/Froissart/ScalarOperator.lean) 置 $f_Z(r)=(2/\pi)v(r)\chi(r)Z(\operatorname{proj}_{[4,H]}r)$，$\chi$ 在 $H$ 之前为 1，此后线性降至 0，并在 $r<4$ 令密度为零。振幅 $U_Z$ 为同一个 [Cauchy 变换](CAUCHY.md) 在 $s,t,u$ 的和。令 $J(A)(s)=\frac14\int_{-1}^1 A_+(s,(s-4)(z-1)/2)\,dz$，则 $a_0[A]=vJ(A)$，$TZ=\operatorname{Re}J(U_Z)$。代码中的 $C_T=\tfrac32(\text{channelBound}+\text{channelModulus})$ 是 $\|T\|$ 的界。[ScalarCompletion.lean](../output/Froissart/ScalarCompletion.lean) 由实密度跳跃和正交性推导 $\operatorname{Im}a_0[U_Z]=v^2 Z$ 在全带成立，任意 $\ell>0$ 的吸收改变量为零。$s\ge r_*$ 不改截面，$s\ge 2r_*$ 时各波的绝对值至多 $2(1+\log s)\|f_Z\|_1/s$。这条绝对界不能直接给出相对酉性余量。
* **反馈中的线性项。** 对 $4\le s\le H,\ r\ge4$，$u=4-s-r<4$，故两岸之差除以 $2i$ 给出 $\operatorname{Abs}_r U_Z=\pi f_Z(r)$。在 $z=\log(r/4)$ 中将 $z$ 截至 $z_*=\log(r_*/4)$，记 $D_z(s)=W(s,4e^{\min(z,z_*)})^{-1}$，其中 $W$ 为[原稿权重](../input/manuscript/work/coupled-map.md#actual-banach-space)。`Scalar.Coupled` 的 $U:E\to F=C_z^\mu(E_{\mathbb C})$ 应为 $UZ(s,z)=D_z(s)\pi f_Z(4e^z)$。因 $f_Z(r_*)=0$，截断后仍是同一函数。紧矩形上 $D$ 有界且有混合一阶导数，故 $\|D\|_{C_z^\mu(E)}<\infty$。由 $\sup|\pi f_Z|\le2\|Z\|$ 和密度的 Hölder 界，$\|U\|\le(2+20\pi r_*^\mu)\|D\|_{C_z^\mu(E)}$。
* **背景。** 对种子 $B$ 和双谱项 $C(q)$，$b(q)=\operatorname{Re}J(\varepsilon B+C(q))$。若上岸在物理区间的上确界为 $M$、同角度的 $s$ 方向 Hölder 常数为 $K$，则 $\|J(A)\|\le (M+K)/2$，对差分同理。取 $v_T=v(17)>0$，$e=\varepsilon\operatorname{Im}J(B)/\max(v,v_T)$。种子在 $[4,17]$ 实值，故 $e=0$ 于该段且 $v^2 e=\varepsilon\operatorname{Im}a_0[B]$ 全带成立。倒数乘子的范数至多 $v_T^{-1}+v_T^{-2}$。双谱项取上节的 $d$。[ScalarSubtraction.lean](../output/Froissart/ScalarSubtraction.lean) 的 `im_of_row` 所需的物理行等式与 `Reconstruction.Family.compact_absorption` 对接，`RowBound.im_profile` 把逐点评价换回 $E$。给定任意 `HasBankValues` 只能得到某个共同指数，采用 $1/8$ 还须核实种子和重构在这段上的实际估计。

[ScalarCoupled.lean](../output/Froissart/ScalarCoupled.lean) 中 $X$ 是去权后满足 Landau 支撑的实闭子空间。$S\subset X$ 可取 $x\le17$ 上非负的闭锥。取连续实双线性 $Q(f,g)$ 为物理核对 $f,\bar g$ 结果的实部，输入先恢复权重，输出再去权。核对称性保证其对角等于所需实输出。`base` 为 $\varepsilon B+C(q)$ 的去权间断，故方程为 $q=Q(\mathrm{base}(q)+UZ,\mathrm{base}(q)+UZ)$。其中 $Z=W_q-d(q)$，未知 $W_q$ 与权重 $W$ 无关。

先取 $B_*\ge\max(1,\|\operatorname{Abs} B\|_F)$，再取 $R=8(1+\|Q\|)B_*^2$，据此固定缓冲项。假设在球 $\|q\|\le R\varepsilon^2$ 上有

$$
\|b(q)\|\le b_0\varepsilon+b_R\varepsilon^2,\quad
\|d(q)\|\le d_R\varepsilon^2,\quad
\|e\|\le e_0\varepsilon,\quad
\|\mathrm{base}(q)\|\le B_*\varepsilon+f_R\varepsilon^2.
$$

设 $L_b,L_d,L_f$ 分别为 $b,d,\mathrm{base}$ 对 $q$ 的 Lipschitz 常数。取 $\lambda\ge\max(1,e_0,b_0+b_R+C_T d_R,d_R,f_R,L_b,L_d,L_f)$，定义 $G=\lambda+\|U\|(24\lambda^2+\lambda)$、$L_F=(1+2\|U\|)\lambda$。由于 $\|V\|\le2$，下面的显式范围足以令 $\delta=\lambda\varepsilon$ 满足标量阈值并使反馈压缩比至多 $1/2$。

$$
0\le\varepsilon\le\min\left(1,\frac1{24(1+C_T)\lambda},
\frac{B_*}G,\frac1{8(1+\|Q\|)B_* L_F}\right).
$$

取 $S=X$ 仅给出无符号约束的方程。实际闭锥、去权核和种子输入由 [TrialBridge](TRIAL-BRIDGE.md) 合成，全能区余量见[证明映射](MAP.md)。

## 来源与验收

[ScalarOperator](../output/Froissart/ScalarOperator.lean) 在 2026-12-12 04:44 UTC 独立编译通过。初次隐参数超时已通过显式角变量、边值和坐标消除。实际算子、对应单谱振幅和范数界已列入 [独立公理审计](verification/Compact.log#L508)。`ScalarCompletion`、`ScalarCoupled` 和 `ScalarSubtraction` 的状态见 [进展](STATE.md)。04:47–04:58 UTC 三者均已逐项编译，`ScalarCoupled` 有一处 `sub_apply` 旧名警告。独立核验见 [真实类型与公理](verification/Scalar.log)。实双线性核的有界性、输入的具体正则性及闭锥保持性仍需在耦合模型中证实。具体使用的空间见 [半条带](PROFILE.md)。
