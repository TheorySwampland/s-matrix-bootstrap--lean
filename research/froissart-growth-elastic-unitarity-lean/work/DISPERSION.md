# 双割线反演

## 状态

本节为 2026-12-12 的独立推导。[同一文件内的矩形积分、投影和原题切片](../output/Froissart/Inversion.lean) 已在锁定环境独立编译通过，记录见 [状态](STATE.md)。`Amplitude.inversion` 给出反演，`LowInput.of_defect` 从标量缺陷和双谱条件自动补齐两条反演。原稿使用的减除和偶偏波见 [存在性论证](../input/manuscript/output/existence-proof.md) 及 [谱重构](../input/manuscript/work/filtered-reconstruction.md)。

## 切片与角变量

固定 $s>4$，令 $d=(s-4)/2$，$a=1+4/d$。在上角半平面使用

$$
F(z)=B_{++-}(s,d(z-1)).
$$

此处 $B$ 必须是同一个内部函数 $A$ 的原题边值。对闭上半平面，$t=d(z-1)$ 落在上侧，$u=d(-z-1)$ 落在下侧，所以复合落在 $s$ 的闭面中。原始紧集 Hölder 控制蕴含连续性。对开上半平面以及实区间 $[-1,1]$，切片解析性来自 [EllipseBank](../output/Froissart/EllipseBank.lean) 的局部一致边值。假设全域上界的幂 $0\le p<2$。这是沿用构造的附加限制，Atlas 的 `Admissible.polynomialBound` 并不强制 $p<2$。

交叉 $t\leftrightarrow u$ 将 $F(-y)$ 变为 $B_{+-+}(s,d(y-1))$。当 $|y|\le a$ 时两个转移标签都无关，端点用 `bank_eq_of_open_lips`，故 $F(-y)=F(y)$。当 $y>a$ 时只有 $u$ 标签无关。写

$$
J_s(t)=\frac{B_{++-}(s,t)-B_{+--}(s,t)}{2i},\qquad
F(y)-F(-y)=2iJ_s(d(y-1)).
$$

这个跳跃通常是复值的。推导不要求在右割线上 $F(-y)$ 等于 $F(y)$ 的复共轭。

## 矩形积分

取任意 $x\in[-1,1]$。令 $D_bF$ 表示 $[F(z)-F(b)]/(z-b)$ 在 $z=b$ 用导数延拓后的函数。以一个严格位于下半平面的极点抵消剩余的一阶尾项，令

$$
H_x(z)=\tfrac12\left(D_xF(z)+D_{-x}F(z)\right)-D_0F(z)-\frac{F(0)-F(x)}{z+i}.
$$

它在闭上半平面连续、开上半平面解析。当 $z$ 离开三个减除点时有恒等式

$$
H_x(z)=\frac{x^2(F(z)-F(x))}{z(z-x)(z+x)}
       +\frac{i(F(0)-F(x))}{z(z+i)}.
$$

在 $|z|\ge 2$ 时，$|z|\,|H_x(z)|$ 至多为 $4(C+|F(x)|)|z|^{p-2}+2|F(0)-F(x)|/|z|$。对 $[-R,R]\times[0,R]$ 用闭矩形上的 Cauchy–Goursat，三个外边的总长为 $4R$，其积分随 $R\to\infty$ 消失。于是 $\int_{-R}^R H_x(t)\,dt\to0$。实轴减除点处不需要主值处方。

折叠正负实轴后，去掉有限个无关单点，

$$
H_x(t)+H_x(-t)=K(t,x)(F(t)-F(-t))+\frac{2i(F(0)-F(x))}{1+t^2},
\qquad
K(t,x)=\frac{x^2}{t(t-x)(t+x)}.
$$

第一项在 $0<t\le a$ 为零。在 $t>a$ 上令 $k=(a-1)/a>0$，则 $t\pm x\ge kt$，第一项的绝对值被 $2C k^{-2}t^{p-3}$ 一致控制。第二项的积分是 $\pi i(F(0)-F(x))$。因此

$$
\pi i(F(x)-F(0))=\int_a^\infty K(t,x)(F(t)-F(-t))\,dt.
$$

## 投影与归一化

对偶数 $n\ge2$，$|P_n(x)|\le1$ 与上述控制允许换序。由

$$
K(t,x)=\tfrac12\left(\frac1{t-x}+\frac1{t+x}\right)-\frac1t,
\qquad \int_{-1}^1 P_n(x)\,dx=0,
$$

内层积分是 $2Q_n(t)$。改回动量转移 $v=d(t-1)$，雅可比 $dt=dv/d$。原题的偏波角归一化是 $\sqrt{(s-4)/s}/4$，得到

$$
a_n(s)=\frac{2}{\pi\sqrt{s(s-4)}}\int_4^\infty
Q_n\left(1+\frac{2v}{s-4}\right)J_s(v)\,dv.
$$

$n=0$ 仍需单独求解标量方程。$s$ 可取任意大于 4 的实数，投影无例外能量集。

## English statement

For a single crossing-symmetric amplitude with the original joint boundary limits, the folded angular dispersion identity above holds if its domain growth exponent is below two. The angular signs are $(+,+,-)$. Crossing reverses the transfer signs while preserving the upper energy sign. Three removable difference quotients and one pole at $-i$ suffice to close the contour. The folded kernel is absolutely integrable against the jump with a bound uniform in the physical angle. Every even degree at least two gives the displayed Froissart–Gribov projection. The zero mode retains its subtraction and is treated separately. The status of the Lean development is recorded in [STATE.md](STATE.md).
