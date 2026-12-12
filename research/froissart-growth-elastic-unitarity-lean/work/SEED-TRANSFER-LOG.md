# 转移带的对数增长与一致半阶连续性

2026-12-12 UTC。命名空间 `Froissart.SeedTransfer`。[SeedTransferLogPoint](../output/Froissart/SeedTransferLogPoint.lean) 184 行、[SeedTransferLog](../output/Froissart/SeedTransferLog.lean) 148 行，合计两个定义、35 条公开定理及 3 条私有引理。仅由主端调度 Lean 实编和审计。

## 原稿位置与对象

[原稿的种子输入](../input/manuscript/work/coupled-map.md#bounded-feedback-on-the-exact-space) 需要在无界转移带中控制增长和正则性。本项处理[未平移双平方根对数](SEED-LOG.md) 的变体，使用 [Profile 的时间变量](../output/Froissart/Profile.lean#L166-L179) 与 [SeedOptical.H](../output/Froissart/SeedOptical.lean#L32-L33) 的同一对数。取

$$
 x,x'\in[4,35/2],\quad z,z'\in[0,\infty),\quad
 y=4e^z,\quad y'=4e^{z'},\quad
 p=(x,y),\quad p'=(x',y'),\quad d=|x-x'|+|z-z'|.
$$

`point x z` 表示 $p$，`delta x x' z z'` 表示 $d$。记 $c_s=x$、$c_t=y$、$c_u=4-x-y$。对任意岸标签 $b$ 和通道 $i,j,k$，

$$
 H_{ijk}(b,p)=L_{b(j)}(c_j)+L_{b(k)}(c_k)-L_{b(i)}(c_i).
$$

各估计允许通道重复，因而覆盖实际使用的三个置换。差分比较固定同一 $b$，可以跨过同一岸上的分支点。

## 坐标与增长

`energy_dist` 和 `energy_le` 使用 $|e^\eta-1|\le2|\eta|$，$|\eta|\le1$。因此 $d\le1$ 时 $|y-y'|\le 2y|z-z'|$，且 $y/3\le y'\le3y$。`coordinate_s_dist` 精确等于 $|x-x'|$，不随两个时间而变。`point_dist` 给出 $\operatorname{dist}(p,p')\le2yd$，`coordinate_dist i` 给出 $|c_i-c'_i|\le4yd$。每个坐标都有 $|c_i|\le5y$，对于 $i=t,u$ 还有 $|c_i|\ge y$。

设 $A_b(v)=(\sqrt{21-v}+\sqrt{20-v})/2$，两根在对应岸上取值。已有 `SeedLog.logArg_ge` 和 `SeedLog.logArg_norm_sq` 给出

$$
 \tfrac14\le |A_b(v)|^2,\qquad
 \big||A_b(v)|^2-|v|\big|\le21.
$$

代入 $v=c_i$，得到 $|A_b(c_i)|^2\le5y+21\le16y$。由 $\operatorname{Re}L_b(v)=\log|A_b(v)|^2$ 得 $-2\le\operatorname{Re}L_b(c_i)\le\log y+4$。`H_re_ge`、`H_re_le`、`H_im_le`、`H_norm_le_sharp` 合并为

$$
 -\log y-8\le\operatorname{Re}H\le2\log y+10,\qquad
 |\operatorname{Im}H|\le3\pi,\qquad
 |H|\le2\log y+22.
$$

`H_norm_le` 另给出 $|H|\le3\log y+24$，方便同固定幂归一化衔接。以上点态界没有 $d\le1$ 的条件。

## 两点估计

`L_dist_of_scale` 是可单独使用的复数引理。设 $v,w$ 在同一闭侧且 $\operatorname{Im}L_b(v)=\operatorname{Im}L_b(w)$，又有

$$
 |v-w|\le4yd,\qquad d\ge0,\qquad
 y\le16|A_b(v)|^2,\qquad y\le16|A_b(w)|^2.
$$

由 [logArg_holder](../output/Froissart/SeedLog.lean#L228-L232)，$|A_b(v)-A_b(w)|\le\sqrt{|v-w|}\le8\sqrt d\,|A_b(w)|$。用 $\log r\le r-1$ 于两模长之比，再颠倒两点，即得对数模长之差的绝对值至多 $8\sqrt d$。虚部相等，故 $|L_b(v)-L_b(w)|\le16\sqrt d$。

当 $y\ge100$ 且 $d\le1$ 时，$y'\ge y/3>21$。`L_im_eq` 检查三个实轴坐标。$s,u$ 坐标的虚部为零，$t$ 坐标的虚部按同一标签恒为 $-\pi$ 或 $\pi$。对 $i=t,u$，`logArg_sq_floor` 给出两端模长平方至少为 $y-21$ 和 $y'-21$，都大于等于 $y/16$。于是 `L_dist_large` 可采用上面的常数 16。

若 $y\le100$ 或 $i=s$，则 $|c_i-c'_i|\le400d$。此时允许任一端位于 20、21，或者两端分别处于不同的相位区间。直接用 [L_holder](../output/Froissart/SeedLog.lean#L234-L237) 得到常数 $8\sqrt{400}=160$。这条分支没有假设 $y'\le100$。由 `L_dist` 及三角不等式，`H_dist i j k b h` 在 `h : delta x x' z z' ≤ 1` 下给出

$$
 |H_{ijk}(b,p)-H_{ijk}(b,p')|\le480\sqrt d .
$$

`H_holder` 给出以实幂 $d^{1/2}$ 写成的同一结论，便于接入不同的正则性接口。

## 查重与核验

* 本机沿用[上游查重记录](UPSTREAM.md)。核过 OpenAI 与 GDM 索引中的对数连续模候选。TauCeti [复对数基本式](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/SpecialFunctions/Complex/Log/Basic.lean#L56) 需核对辐角分支，[复对数界](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/SpecialFunctions/Complex/Log/Bounds.lean#L174-L185) 的局部级数要求 $|z|<1$。本证法取得的相对模长误差上界 $8\sqrt d$ 可以超过 1。lean-DLMF [主平方根](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMFMathlib/Analysis/Complex/Sqrt.lean) 不能单独给出固定标签的两岸结论。这里复用本单元已移植的 TauCeti 平方根引理和 `SeedLog`，无需新增外库文件。
* 锁定 Lean 4.37.0-rc1 与 Mathlib `31ce06ea`，许可 Apache-2.0。直接调用 [实指数增量](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Complex/Exponential.lean#L560-L562)、[正实数对数上界](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean#L306-L307)、[虚部相等的复距离](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Complex/Norm.lean#L266-L267) 及本单元的 [coordinate Lipschitz 界](../output/Froissart/BoundaryLift.lean#L38-L49)。
* 独立数值检查选 $x=4,10,35/2$，$y=4,17,19,20,20.5,21,21.001,99,100,300,10^5,10^{15}$ 和 8 类局部位移。对 288 对点遍历 8 种标签及全部 27 种通道三元组。在 62208 次组合检查中，$d>0$ 的 $|\Delta H|/\sqrt d$ 最大值小于 18.674。此为分支及常数的抽样核对。
* 已核对[主端此前的光学审计](verification/Optical.log)，高斯、参数平均、物理对数的已列声明只用 `propext`、`Classical.choice`、`Quot.sound`。本次新增的两个模块分别于 06:26:06 与 06:27:52 UTC 由主端实编通过，含共享队列用时分别为 2.07 秒、8.96 秒。参见[构建记录](verification/Build.tsv)。最终类型和传递公理见 [Completion.log](verification/Completion.log)。这些引理已用于[整条跳跃的有界正则性](TRANSFER.md)。
