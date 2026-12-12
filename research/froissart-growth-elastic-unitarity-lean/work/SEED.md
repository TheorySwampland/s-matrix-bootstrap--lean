# 延迟种子的证明路线

## 与原稿的关系

[24a73e0 延迟稿](../input/manuscript/work/delayed-seed.md) 与 [有限能比较稿](../input/manuscript/work/seed-finite-energy.md) 共享背景阈值 17、轨迹与衰减因子阈值 17、对数平均支撑 $[18,19]$。原稿因此在有限能区处理擦过 17 的短割线。背景阈值上方的种子严格正性是这条构造的内部要求。Atlas 题面仍按 16 分隔弹性与非弹性，16 以上允许等号。

为减少接触割线时所需的额外估计，Lacia 另行研究下列具体变体。未对原始输入作改动。[主定理](../output/Froissart/Solution.lean) 采用了此变体。不能据此判定原稿需要勘误。

* 保留背景 $G$ 的阈值 17。把光学部分的最近割线推至 19，故它在 $4\le s\le35/2$ 的物理角度上取实值。对 $s\ge35/2$ 可以在同一右端点 $171/10<19$ 上使用整条椭圆。在任何紧能区上，这一分量的所有偏波都有同一指数上界，可与背景的指数下界逐项比较。
* 把 $L$ 换成 $2\log[(\sqrt{21-z}+\sqrt{20-z})/2]$，各根带相同的割线标签。该式取代原稿中光滑概率密度的对数平均。在 $x>21$ 的上岸虚部恰为 $-\pi$。选择 $H_v=L(x)+L(y)-L(v)$，无需右移一单位。在物理角变量上，$L(-q-X)-L(-q+X)$ 的偶项消去，奇项非负，$q=(s-4)/2$。相应的 Legendre 正性见[角展开](SEED-LOG-ANGULAR.md)。
* 幂因子保留原稿形式，参数改为 $T=19$、$a=\sqrt{19}$。采用[指数平方根轨迹](OPTICAL.md)和两次均匀平均，移去截距导数中的正割因子。[显式正测度](SEED-LEVY.md)给出各次幂的直接支配。[半条带估计](TRANSFER.md) 和 [速率](RATE.md) 满足所需的增长预算 $1<1+1/2000<1001/1000<p(4)$。不能由实轴高能的光学极限直接推断转移跳跃满足去权 Hölder 界。
* 先前的光学草稿保留 $[18,19]$ 概率窗和 $L(1)$ 版本。其主项计算只用 $H(0)=2\log s-c-i\pi+o(1)$，可对新 $L$ 使用相同的归一化与正系数公式。概率窗特有的支撑引理仅适用于原稿版本。

## 正性与查重

[lean-DLMF 的 Gegenbauer 加法定理](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/SphericalHarmonics/BesselAddition.lean#L440) 适用 $\operatorname{Re}\nu>0$、两个正半径和正合成半径。其复幂级数还须转换到 Atlas 的实 Legendre 归一化。更贴近本题的是 [同库 18.17.21](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/OrthogonalPolynomials/Integrals/HermiteFourier.lean#L265) 的 Bessel 平方公式。原版使用 Lean 4.36。具体接口和改用锁版实矩的原因见 [移位矩](SEED-MOMENT.md) 和 [有限卷积](SEED-SQUARE.md)。GDM [Schoenberg](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/CompletelyMonotone/Schoenberg.lean) 处理完全单调性与正定性，不能直接给出这里的系数平方公式。

## 交付界限

闭锥保持及去权核的处理针对种子满足足够条件时的耦合问题。同一[光学分量](OPTICAL.md)的双变量全纯性、联合边值、物理分解和正截面极限已经证明。高能直接项的[全波界](SEED-DIRECT-BOUND.md)、[扇区](SEED-SECTOR.md) 和[转移输入](TRANSFER.md) 已在同一分量上核验。[主定理](../output/Froissart/Solution.lean) 将这些证明接入耦合模型。分项核验见 [状态](STATE.md)。
