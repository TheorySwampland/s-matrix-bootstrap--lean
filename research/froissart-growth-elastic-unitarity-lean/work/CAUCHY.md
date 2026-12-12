# 单变量 Cauchy 变换

## 命题

设 $E$ 为复 Banach 空间，$f:\mathbb R\to E$ 关于 Lebesgue 测度 Bochner 可积，且 $\|f(x)-f(y)\|\le C|x-y|^\mu$，其中 $C\ge0$，$0<\mu<1$。记

$$
F(z)=\int_{\mathbb R}\frac{f(x)}{x-z}\,dx,
\qquad A_\mu(u)=\frac{|u|^{\mu-1}}{1+|u|},
\qquad K_\mu=16\int_{\mathbb R}A_\mu(u)\,du.
$$

没有把 $1/\pi$ 吸收到变换定义中。此系数由调用者放入密度。$A_\mu$ 在零点的取值不影响积分。

[核与导数](../output/Froissart/CauchyKernel.lean) 给出同一开半平面上两极的核差绝对可积、积分为零。对数原函数 $\log((x-z)/(x-w))$ 的自变量不穿过负实轴，在两端均趋于 1。局部正分离假设下，$F'(z)=\int_{\mathbb R}(x-z)^{-2}f(x)\,dx$。紧支撑输入在实轴的支撑之外也满足该分离条件。

[内部估计](../output/Froissart/CauchyHolder.lean) 的 `Froissart.Cauchy.transform_holder` 证明同一开半平面中的任意两点满足

$$
\|F(z)-F(w)\|\le K_\mu C|z-w|^\mu,
\qquad
\|F(z)\|\le K_\mu C/2+\|f\|_{L^1}.
$$

证明先设 $|z-w|\le 2d$ 且 $|\operatorname{Im} w|\ge d>0$。在核差中减去常值 $f(\operatorname{Re}z)$，利用 $|x-z|\ge|x-\operatorname{Re}z|$ 与 $4|x-w|\ge d+|x-\operatorname{Re}z|$，得到可积主控 $8Cd^{\mu-1}A_\mu((x-\operatorname{Re}z)/d)$。取 $d=|z-w|$，把 $z$ 向远离实轴的方向平移 $d$，从两点分别比较到该点。改取高度增量 1 得到绝对界。

[闭半平面](../output/Froissart/CauchyBank.lean) 中的 `Regular f μ C` 精确记录上面的五项前提。`Regular.limit` 给出从一侧开半平面任意逼近的极限。`Regular.bank_holder` 与 `Regular.bank_bound` 保留相同常数。非实变量及实轴支撑之外，两个图均取 $F(z)$。`Regular.bank_add`、`Regular.bank_smul` 和 `Regular.map_bank` 分别证明加法、实标量乘法与连续复线性探针的交换性。可取 $E$ 为另一变量的有界 Hölder 空间，固定点值的线性探针将给出同一图的逐点值。单变量结果还要求调用者逐一核实参数一致界及所需联合正则性。

## 源码复用与边界

* [CauchyExtension.lean](../output/Froissart/CauchyExtension.lean) 从 [TauCeti 的 Hölder 扩张引理](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Topology/MetricSpace/Holder.lean#L624-L665) 取第 186–199、504–511、624–665 行。保留相同证明，只缩减导入、局部改名及相应的调用形式。原文件 SHA-256 为 `4109bfca3508e5b1802e141d8f38c1e8ce31432ecd5c3be8b8db1c903eeada98`。[原许可](../output/vendor/TauCeti.LICENSE) 为 Apache-2.0。
* [TauCeti 的圆盘 Cauchy 积分](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/Complex/UnitDisc/CauchyIntegralHolder.lean#L349-L367) 给出闭圆盘 Hölder 扩张，曲线、核和常数须额外变换。按本机导入图约有 243 个非 Mathlib 模块。[Plemelj.lean](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/Hyperfunction/Plemelj.lean#L284-L305) 研究超函数、测试函数与分布边值。此处需要全实轴的逐点 Hölder 边值与一致定量估计。
* [PaperLib 的扰动公式](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Complex/HilbertTransform/PerturbedSokhotski.lean) 在光滑性等额外前提下控制参数扰动。[对称区间主值误差](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/FourierRestriction/SokhotskiPlemelj.lean#L915-L975) 给出固定中心的标量估计。本端给出的全半平面原指数估计、差分与 Banach 值跳跃使用 Mathlib 的 Bochner 积分、实变换元和实轴微积分基本定理，不依赖这些更专门的导入。
* [耦合原稿](../input/manuscript/work/coupled-map.md#s-wave-elimination-with-a-prescribed-positive-defect) 的 S 波提升把 $2/\pi$ 置入 $vEY$ 的密度。双变量谱反馈还需要给出真实密度的混合估计、端点消失及高能尾界，不能只凭此处的抽象变换推断。

## 跳跃公式

[上下岸之差](../output/Froissart/CauchyJump.lean) 在上述条件下适用于整个实轴。令 $P_y f(x)=\int_{\mathbb R}(1+u^2)^{-1}f(x+yu)\,du$。当 $y>0$ 时，分别对两个 Cauchy 核换元，得到

$$
F(x+iy)-F(x-iy)=2iP_y f(x),\qquad
\|P_y f(x)-\pi f(x)\|\le 2C |y|^\mu\int_{\mathbb R}A_\mu(u)\,du.
$$

第二个式子由 $|u|^\mu/(1+u^2)\le 2 A_\mu(u)$ 和 $\int_{\mathbb R}(1+u^2)^{-1}\,du=\pi$ 得到。`Regular.bank_jump` 合并 `Regular.limit` 与这两个垂直极限，得 $F_+(x)-F_-(x)=2\pi i f(x)$，包含支撑端点。若 $E=\mathbb C$ 且实轴上 $\overline{f(x)}=f(x)$，则 `transform_star`、`Regular.bank_star` 证明共轭关系，`Regular.bank_im` 给出 $\operatorname{Im}F_+(x)=\pi \operatorname{Re}f(x)$。证明不需要光滑逼近或另加主值假设。

## 核验范围

2026-12-12 UTC 五个单变量模块在锁定环境下按依赖顺序编译通过，共 892 行，包含 85 行 TauCeti 移植文件。最后一个模块于 03:44 通过。共享队列排队时间计入本地检查记录。
