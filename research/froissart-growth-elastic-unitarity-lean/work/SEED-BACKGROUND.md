# 背景的两个标量输入与解析延拓

2026-12-12 UTC。`output/Froissart/SeedBackground.lean` 有 260 行，依赖 `Froissart.TrialReal` 和 `Froissart.BackgroundWave`。`output/Froissart/SeedBackgroundExtension.lean` 有 70 行，依赖 `Froissart.BoundarySeed` 和 `Froissart.EllipseExtension`。两者都不导入 `TrialBridge`，也不涉及转移跳跃输入 `F`。两个模块已编译，参见[审计记录](verification/Seed.log)。

## 标量接口

以下记 $G=$ `Background.productTrace`，$g_0(s)=$ `partialWave G 0 s`。在闭区间 $I=[4,35/2]$ 上令

$$
v(s)=\sqrt{(s-4)/s},\quad
t(s,z)=(s-4)(z-1)/2,\quad
J_B(s)=\frac14\int_{-1}^1 \operatorname{upperTrace}(B,s,t(s,z))\,dz .
$$

[原稿的 S 波消元](../input/manuscript/work/coupled-map.md#s-wave-elimination-with-a-prescribed-positive-defect) 使用 $v$ 乘实部数据、$v^2$ 乘虚部数据。在施加耦合系数前，本模块提供 `Scalar.Window.standard.Data` 的两个元素

$$
b_G(s)=\operatorname{Re}J_G(s),\qquad
e_G(s)=\frac{\operatorname{Im}J_G(s)}{\max(v(s),v(17))}.
$$

它们都是 $I$ 上的实值有界 $1/8$-Hölder 函数。`Background.product_b`、`Background.product_e` 可直接填入 [Model.SeedRegular](../output/Froissart/TrialBridge.lean#L29-L38) 的 `b` 和 `e` 字段。`Background.product_b_wave` 与 `Background.product_e_wave` 逐点给出

$$
\operatorname{Re}g_0(s)=v(s)b_G(s),\qquad
\operatorname{phaseSq}(s)e_G(s)=\operatorname{Im}g_0(s).
$$

两式在 $s=4$ 和 $s=17$ 都成立。`TrialReal.project` 使用原角平均。`TrialReal.imagTrace` 将检验对象乘 $-i$，因此同一实投影取出 $J_B$ 的虚部。`imagTrace_bank` 和 `AngularBound.rotate` 分别得到该辅助测试的侧值条件与相同的角向界。`imagTrace_wave` 对原偏波积分逐项抽出 $-i$，所以 `AngularBound.wave_im` 使用的仍是原偏波的虚部。没有对旋转后的函数施加厄米解析性或酉性条件。

## 正则性

`product_angular` 的常数是 $24$。对每个实参数 $x$，[chart_holder](../output/Froissart/BoundarySeed.lean#L131) 与 `denom_ge` 给出上侧 $f(x)=(\sqrt{17}+\sqrt{17-x})^{-1}$ 的半阶连续性和模长上界 $1$。距离不超过 $1$ 时直接降低指数，距离较大时使用两点的模长上界，得到一致常数 $2$。固定 $z\in[-1,1]$，三个实输入 $s,t(s,z),t(s,-z)$ 对 $s$ 都是 $1$-Lipschitz。`AngularBound.mul` 以 $2RS$ 控制常数为 $R,S$ 的两项乘积，`AngularBound.add` 按和控制。三个乘积各占 $8$。

`safeSpeed` 使用 $d(s)=\max(v(s),v(17))\ge1/2$。取最大值的操作不增加距离，由 [speed_holder](../output/Froissart/ScalarOperator.lean#L77) 得 $|d(s)-d(t)|\le |s-t|^{1/8}$。于是 $1/d$ 上界为 $2$，Hölder 常数至多 $4$。`speedInverse` 通过 [BoundedHolder.ofBounds](../output/Froissart/ScalarHolder.lean#L59) 打包，`reserveData` 以该函数乘旋转迹的实投影。

`AngularBound.reserve_wave` 对任何满足侧值、角向界和零波在 $(4,17]$ 上取实值的 $B$ 适用。它先将 $v(s)^2 e_B(s)$ 写为 $v(s)\operatorname{Im}a_0(B,s)/d(s)$。当 $s\ge17$ 时，$d(s)=v(s)>0$。在 $(4,17)$ 上利用实性。在 $s=4$ 时直接使用 $v(4)=0$ 和 `wave_im`，不除以零。背景实例的实性来自 `Background.seedInput.real`。

## 解析延拓

`Background.profile_delayed` 直接在排除 $[T,\infty)$ 的复平面证明 `profile T` 全纯，$T\ge4$。该开集上 $T-z$ 位于主平方根的解析域，分母模长至少为 $1$。`product_delayed` 把同一函数拉回三个 Mandelstam 坐标，再按原乘积定义组合。调用 [UpperExtension.of_same](../output/Froissart/EllipseExtension.lean#L76) 后，`Background.product_extension` 给出

$$
\operatorname{UpperExtension}\,17\,
  (\operatorname{channelProduct}(\operatorname{profile}\,17))\,
  (\operatorname{channelProduct}(\operatorname{profile}\,17)).
$$

对任何 $T\ge17$ 及 `g : UpperExtension T A H`，`product_extension_add hT g κ` 将原光学项及其延拓限制到共同的上半管域，得到 $\kappa G+A$ 与 $\kappa G+H$ 的 `UpperExtension 17`。这里 $G$ 写作对应的解析函数。该结论允许 [种子方案](SEED.md) 中 $T=19$ 的光学延拓，要求在原域交叠处保持同一个函数值。

## 来源与核验

* 本机查重沿用[侧值与复平方根来源](BOUNDARY.md#延迟背景)及[上游记录](UPSTREAM.md)。本稿直接调用本单元已移植的 TauCeti 复根结果、GDM PaperLib `LipschitzSum` 乘法和 [TrialReal](../output/Froissart/TrialReal.lean#L373-L464) 的实投影。没有再移植库文件。Lean 为 4.37.0-rc1，Mathlib 为 `31ce06ea`。新用的 [最大值差](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/Order/Group/MinMax.lean#L97) 与 [倒数距离](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Normed/Field/Basic.lean#L104-L107) 直接使用锁版 Mathlib，遵循 Apache-2.0。
* [既有角投影审计](verification/Feedback.log#L1429-L1434) 和 [平方根侧值审计](verification/Compact.log#L495-L500) 中的相关声明仅列出 `propext`、`Classical.choice` 和 `Quot.sound`。新增模块的实际类型和传递公理见 [Seed.log](verification/Seed.log)。
* 在 $s\in\{4,4+10^{-8},5,11,16,17-10^{-8},17,17+10^{-8},17.3,17.5\}$ 上，以同一 129 点梯形求积比较原转移积分与归一化角积分，两条标量式的最大残差小于 $3\cdot10^{-17}$。该数值核对仅检验分支符号与归一化。$s=4$ 按原题零分母约定取零。
* 光学项的标量输入现由 [SeedWindow](COMPONENT.md) 推出。同一振幅的[转移跳跃](TRANSFER.md)与[高能条件](../output/Froissart/SeedHigh.lean)已验。
