# 从单个正则种子到 Atlas 61

## 已验定理

2026-12-12 05:47 UTC。下列类型由 [TrialBridge](../output/Froissart/TrialBridge.lean) 成功编译并经 [独立导入检查](verification/SeedReduction.log#L1236)。这里只重排空格和换行，展开最后一个存在量词中省略的类型。位于 `Froissart.Model`，使用 [锁定 Definition](../input/atlas/Definition.lean) 的定义，`Trace` 是 `Bank → Point → ℂ`。

```lean
@Froissart.Model.exists_of_seed :
  ∀ {A H : Point → ℂ} {B : Trace} {K c b : ℝ},
    Froissart.Model.Seed A H B K c b →
    ∀ (d : Froissart.Model.SeedRegular B),
    ∃ (A : Point → ℂ) (B : Bank → Point → ℂ), Admissible A B ∧
      ∃ cLower cUpper s₀ : ℝ, 0 < cLower ∧ cLower ≤ cUpper ∧ 16 < s₀ ∧
        ∀ s ≥ s₀, cLower ≤ crossSection B s / (Real.log s) ^ 2 ∧
          crossSection B s / (Real.log s) ^ 2 ≤ cUpper
```

没有额外隐式参数或类型类参数。Lean 报告传递公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。对比 [Challenge](../input/atlas/Challenge.lean) 与源码冒号后的存在命题，从换行起到 `:= by` 之前逐字相同。此条是条件定理。工程已通过[显式光学分量](OPTICAL.md)和[真实跳跃](TRANSFER.md)提供两个输入。

## 前提

第一项为 [Seed](verification/SeedReduction.log#L811)。为避免符号复用，以下称输入为 $A_0,H_0,B_0$，输出为 $A_*,B_*$。

* $A_0$ 在原题开域上全纯、反射且交叉对称。存在 $C\ge0$ 使 $|A_0(s,t)|\le C(1+|s|+|t|)^{63/32}$。$B_0$ 满足题面的 `HasBankValues`，包括任意联合逼近和每个封闭岸片在紧集上的共同指数。$H_0$ 在 $\operatorname{Im}s>0$、$\operatorname{Re}t<17$、$\operatorname{Re}u<17$ 的开管中全纯，并在它与原题域相交处等于 $A_0$。
* $\operatorname{Re}B_{0,+}(4,0)>0$。对每个偶数 $n$，种子偏波 $a_n$ 在 $4<s\le17$ 虚部为零，在 $s>17$ 虚部严格正。在 $s>35/2$，$|a_n|^2\le K\operatorname{Im}a_n$。核验类型中的 `SeedInput` 还单列了 $s>17$ 时的非负性。
* $b>0$，在闭区间 $35/2\le s\le22$，对全部偶数 $n$ 有 $\operatorname{Im}a_n\ge b\exp[-n\operatorname{arcosh}(1+2(171/10)/(s-4))]$。
* $c>0$，种子截面除以 $(\log s)^2$ 后收敛到 $c$。这是种子的充分条件。输出仅要求题面的最终逐点双边界。

第二项为 [SeedRegular](verification/SeedReduction.log#L1072)，属于 `Type`，由同一份 $B_0$ 的三组函数及其等式组成。

* $F$ 是 $[4,35/2]\times[0,\infty)$ 上有界、两个方向均为 $1/8$ 阶 Hölder 的复值函数。对每个 $4<x\le35/2$ 和 $y>4$，$W(x,y)F(x,\log(y/4))$ 等于 $B_0$ 的真实转移跳跃除以 $2i$。$s$ 标签固定上侧，$t$ 标签取上减下，$u$ 在此为负。$W=y^{p(x)}/(1+\log(y/4))^2$，见 [参数](RATE.md)。
* $b_0,e_0$ 是 $[4,35/2]$ 上的实值有界 $1/8$ 阶 Hölder 函数。令 $v(s)=\sqrt{(s-4)/s}$，要求 $\operatorname{Re}a_0=v b_0$、$\operatorname{Im}a_0=v^2 e_0$ 在整个闭带上成立。阈值处没有除以零的约定。

## 合成

1. [双线性积分核](PROFILE.md) 的存在性、物理对角值与绝对可积性均已证明。它在任何输入下都满足 Landau 支撑条件。相位锥保证正性。
2. [试探数据](TRIAL-BRIDGE.md) 只用这三组种子数据，给出同一试探球内所有状态的修正函数和常数。先固定半径系数，再固定缓冲，最后选公共的正小耦合区间。
3. [相位控制](../output/Froissart/PhaseBand.lean) 在选解之前完成。低能用给定的零波缺陷，中间能区用紧集上严格正的前向种子余量，高能用实际去权行的相位界。由此 [不动点证明](../output/Froissart/ModelFixed.lean) 给出同一非线性谱行与标量修正。
4. [同一振幅的组装](../output/Froissart/ModelExistence.lean) 使用 [反演](DISPERSION.md)、[紧能区](COMPACT.md) 和 [逐点下界](FLOOR.md)。高能门槛在自旋全称量词之外，所有分段使用同一耦合参数。奇波由交叉消去，阈值连续性和端点包含在最终 `Admissible` 中。
5. 结论中的存在量词重新绑定 $A,B$。修正后的振幅 $A_*$ 与边值 $B_*$ 一起满足全部条件。在证明中没有把种子的截面直接当作修正后截面。

## English statement

The checked implication reduces the complete fixed Atlas statement to a single seed with the quantitative properties above and three regular profiles of its own trace. It contains no unproved hypothesis about a correction family, a spectral fixed point, a cone-preserving map or an elastic quadratic kernel. All energies and partial waves refer to one corrected amplitude. The seed itself has delayed absorption and a strictly positive optical limit. It need not satisfy exact low-energy unitarity. The [unconditional theorem](../output/Froissart/Solution.lean) supplies the required seed and its regular profiles.
