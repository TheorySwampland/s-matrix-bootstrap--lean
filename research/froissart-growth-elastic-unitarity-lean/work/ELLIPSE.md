# 椭圆投影与偏波上界

[原稿中间自旋估计](../input/manuscript/work/intermediate-spin-upper.md) 的关键是保留动量转移变量中的弧长积分。这里先从 [题面](../input/atlas/Definition.lean) 的场和边值建立精确公式。主公式和核估计对所有自然数阶同时有效，未使用酉性、相位锥或谱表示作为假设。

## 核验状态

截至 2026-12-12 04:46 UTC，`Ellipse`、`EllipseBank`、`EllipseProjection`、`EllipseWave`、`EllipseKernel`、`EllipseBound` 和 `EllipseIntegrated` 均已在锁定环境中逐项编译。第 237 行清理版也已重核。传递公理见 [Core](verification/Core.log) 和 [Compact](verification/Compact.log)。

[延拓](../output/Froissart/EllipseContinuation.lean)、[紧化密度](../output/Froissart/EllipseDensity.lean)、[合成修正](../output/Froissart/EllipseCorrection.lean)、[实际滤波行](../output/Froissart/EllipseFilter.lean)、[扩大域](../output/Froissart/EllipseExtension.lean)、[轻条带](../output/Froissart/EllipseDelayed.lean) 均于 05:41–05:45 UTC 编译通过，见 [独立核验](verification/SeedReduction.log)。[解析前提的例子](../draft/EllipseExample.lean) 为另一个未编译示例。`EllipseAudit` 与 `EllipseNextAudit` 为早期建议检查清单，实际运行的统一审计见 [核验记录](verification/README.md)。

## Source

* [lean-DLMF 6f0bc494](https://github.com/bjbraams/lean-DLMF/tree/6f0bc49410a9759d879c784235b5f5af2c80f52a) 的 [Joukowski](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMFMathlib/Analysis/Complex/Joukowski.lean#L160-L180) 给出焦点距离化简。其 [AnalyticNeumannExpansion](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/Legendre/AnalyticNeumannExpansion.lean#L325-L440) 提供紧矩形换序和积分系数证明。原版使用 Lean 4.36.0、Mathlib `fc4f59e5`、TauCeti `d91980bd`。本单元仅选取和适配所需片段。版权行与 [Apache-2.0 许可](../output/vendor/DLMF.LICENSE) 保留。
* [Neumann 归一](../output/Froissart/Neumann.lean) 直接用原库 [整数阶积分公式](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/Legendre/IntegerSecondKind.lean#L462-L482) 的右端作定义。原库的系数是裸积分的 $n+1/2$ 倍。这里在投影公式中移除此因子，用 Atlas 的实 $P_n$，并将参数起点平移半圈至右端点。实轴见 [Resolvent](../output/Froissart/Resolvent.lean)。
* [Ellipse](../output/Froissart/Ellipse.lean) 用 Mathlib 的圆环 Cauchy–Goursat 定理代替原库的通用绕数依赖。[EllipseKernel](../output/Froissart/EllipseKernel.lean) 用 Chebyshev 多项式和复多项式正交性给出所需的一致衰减。[TauCeti 的 Schläfli–Laplace 积分](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/SpecialFunctions/Legendre/SchlafliLaplace.lean#L136-L172) 经 [Orthogonal](../output/Froissart/Orthogonal.lean) 给出实区间界。仅实自变量的第二类函数大参数估计无法代入整条复椭圆。

## Bank

[EllipseBank](../output/Froissart/EllipseBank.lean) 在 $s\ge4$ 固定后使用 $D_s=\{t\in\mathbb C:t,4-s-t\notin[4,\infty)\}$。每个标签 $b$ 上的切片都是 $g(t)=B(b,(s,t))$，其中 $B$ 来自同一个 `HasBankValues A B`。沿 $s\pm i\eta$ 的联合极限蕴含对 $t\in D_s$ 的局部一致收敛。由于 $u$ 割线随 $\eta$ 平移，只在每点的一个邻域上要求移位振幅最终全纯。该邻域从割线闭性和定义域直接取得。因而 `analyticOnNhd_bankSlice` 的假设仅为题面的边值条件和内域全纯性。

`tendsto_bankSlice_transfer` 保留相交割线所选的侧。内点 $w$ 逼近目标 $z$ 时，若 $z$ 在 $t$ 割线上则移动 $s$、保持 $w$ 不变。否则在移动 $s$ 的同时反向移动 $w$，使 $u$ 不变。因此切向趋近和从实区间趋近端点都适用。这个论证把已给的同一振幅联合极限传给切片，并未从分离的单变量极限构造联合极限。

## Projection

Write $J(w)=(w+w^{-1})/2$, $\gamma_r(\theta)=J(r e^{i\theta})$ for $r>1$, and $T=(s-4)(\gamma_r-1)/2$. The Lipschitz function $E(z)=|z-1|+|z+1|$ satisfies $E(J(w))=|w|+|w|^{-1}$. The right transfer vertex is $\tau=(s-4)(r+r^{-1}-2)/4$. Both transfer real parts are at most $\tau$ on the filled ellipse. For $\tau<4$ the analytic slice argument applies directly.

For a regular integrand $g$, the pullback $g(J(w))J'(w)$ is holomorphic on the closed annulus between radii $1$ and $r$. The unit circle maps to the segment traversed twice with opposite orientations. The integral vanishes. For an interior pole $z$, both roots $a,b$ of $w^2-2zw+1=0$ lie inside the radius $r$. The logarithmic derivative is

$$
\frac{J'(w)}{J(w)-z}=\frac1{w-a}+\frac1{w-b}-\frac1w.
$$

The circle integrals give $2\pi i$, also at a double root. Applying the regular argument to the divided difference proves `cauchy_integral_ellipse`. Fubini on the compact contour-interval product in [EllipseProjection](../output/Froissart/EllipseProjection.lean) then gives

$$
\int_0^{2\pi} f(\gamma_r)Q_n(\gamma_r)\gamma'_r\,d\theta
=\pi i\int_{-1}^1 f(x)P_n(x)\,dx.
$$

With $b$ constantly true, [EllipseWave](../output/Froissart/EllipseWave.lean) proves `partialWave_eq_ellipseIntegral` at each $s>4$,

$$
a_n(s)=\frac1{2\pi i\sqrt{s(s-4)}}\int_0^{2\pi} B(b,(s,T)) Q_n(\gamma_r)T'\,d\theta .
$$

The upper bank in the integral is the same one as in the optical theorem. The formula does not require a distinct analytic continuation to be supplied.

## Kernel estimate

For a polynomial $p$ of degree at most $n$, the difference quotient $(p(z)-p(x))/(z-x)$ is a polynomial in $x$ of degree below $n$ or zero. Orthogonality gives

$$
p(z)Q_n(z)=\frac12\int_{-1}^1\frac{p(x)P_n(x)}{z-x}\,dx .
$$

Let $z=\gamma_r(\theta)$, $r=e^\alpha>1$ and $0<d\le \cosh\alpha-1$. The focal distances imply $|z-x|\ge d$ on the segment. With $v$ the projection of $\Re z$ onto $[-1,1]$, $|z-x|\ge |x-v|$, hence $|z-x|^{-1}\le2/(d+|x-v|)$. Applying this to $p=1$ and $p=T_n$, the Chebyshev polynomial, bounds each transform by $2\log(1+2/d)$. The multiple-angle formula implies $e^{n\alpha}\le2|T_n(z)|+1$. Thus [EllipseBound](../output/Froissart/EllipseBound.lean) proves, for every $n$ including zero,

$$
|Q_n(z)|\le6\log(1+2/d)e^{-n\alpha}.
$$

For $s\ge16$ and $1\le\tau<4$, choose $d=2\tau/(s-4)$, $\alpha=\operatorname{arcosh}(1+d)$. The integrated bound is

$$
|a_n(s)|\le\frac2s\log s\, e^{-n\alpha}
\int_0^{2\pi}|B(b,(s,T))|\,|T'|\,d\theta .
$$

It retains the full inverse-energy prefactor. The logarithmic loss is harmless for a strict power gap. This bound alone supplies neither localization of a specific reconstructed correction nor the required absorptive lower bound.

## Arclength

Put $U=4-s-T$, with $T$ as in the projection formula. The exact identities used in [EllipseIntegrated](../output/Froissart/EllipseIntegrated.lean) are

$$
|T|=\tau+(s-4)\sin^2(\theta/2),\qquad
|U|=\tau+(s-4)\cos^2(\theta/2),\qquad
(T')^2=T U.
$$

For $s\ge16$ and $0<\tau\le4$, both norms and the speed are at most $s$. On $[0,\pi]$ set $a=\sqrt{s-4}/\pi$. The chord bound for sine gives $|T|\ge(a\theta)^2$, and the speed is at most $2\pi a\sqrt{|T|}$. Consequently

$$
\frac{|T'|}{(1+|T|)^2}\le\frac{2\pi a}{1+(a\theta)^2},
\qquad
\frac{|T'|}{1+|T|}\le\frac{4\pi a}{1+a\theta}.
$$

Integrating by arctangent and logarithm, then using reflection, gives full contour bounds $2\pi^2$ and $8\pi\log s$. The shift by $\pi$ gives the identical bounds for the second endpoint. Write $W_j=(1+|T|)^{-j}+(1+|U|)^{-j}$. Suppose $p\ge0$ and the correction itself satisfies

$$
|B(b,(s,T))|\le C\varepsilon^2(\log s)^M\big(s^p W_2+W_1+s^{-1}\big).
$$

[EllipseIntegrated](../output/Froissart/EllipseIntegrated.lean) uses the preceding integrals to reach $2C(4\pi^2+18\pi)\varepsilon^2(\log s)^{M+2}s^{p-1}e^{-n\alpha}$ at every spin when $1\le\tau<4$. This sufficient condition separates the filtered double spectrum, the compact single spectrum and the remainder uniform on the contour. It applies to a correction with the prescribed analytic interior and actual joint bank limits.

## Compactified density

The two oriented terms with the same transfer must be combined before estimating their magnitude. Let $E_y(t)$ denote the row at energy $y$ and transfer $t$. Put $f_t(x)=x^2 E_{1/x}(t)$ and $g_t(x)=x E_{1/x}(t)$ for $x>0$, extended by zero elsewhere. Write $C_b h(a)$ for the Cauchy transform with kernel $(x-a)^{-1}$, with its continuous extension to the side $b$ on the real axis. For $\Im a\ne0$ the kernel identity gives

$$
C f_t(a)=\int g_t(x)\,dx + a C g_t(a).
$$

Continuous extension gives the same identity separately on either lip. The twice-subtracted transform in [BoundaryDensity](../output/Froissart/BoundaryDensity.lean) therefore reduces to

$$
F_{t,b}(z)=z^2\big(C_{-b} f_t(0)-C_{-b} f_t(1/z)\big)=-z C_{-b}g_t(1/z).
$$

The zero energy value is defined directly and equals zero. Since $g_t$ vanishes at the reciprocal endpoint, $C_{-b}g_t(0)=C g_t(0)$ on both sides. Let $0<p<1$, $\delta=1-p$, $D_t=K/(1+|t|)^3$ and assume that $g_t$ is supported on $(0,1/4]$ with Hölder seminorm $D_t$ of exponent $\delta$. The Cauchy bound with constant $H_\delta$ gives both $|C g_t(0)|\le H_\delta D_t$ and

$$
|F_{t,b}(z)+z C g_t(0)|\le H_\delta D_t |z|^p.
$$

With $s+u=4-t$ and $|u|\le s$, $s\ge1$, the two linear terms leave $-(4-t)C g_t(0)$. The sum has bound

$$
|F_{t,+}(s)+F_{t,b}(u)|
\le H_\delta D_t(2s^p+4+|t|)\le6 H_\delta K s^p(1+|t|)^{-2}.
$$

Exchange $t$ and $u$ for the second pair. In the last two terms the row is at transfer $s+i0$, so it suffices for $f_{s+i0}$ itself to have exponent $0<\mu<1$ and seminorm $K/s^3$. Its contribution at either $t$ or $u$ is then bounded by $H_\mu K s^{2-\mu}/s^3\le H_\mu K/s$. This explains the two distinct density hypotheses in [EllipseDensity](../output/Froissart/EllipseDensity.lean). The factor $\pi^{-1}$ in the six-term reconstruction is harmless.

For the stronger hypothesis on $g_t$, a sufficient input on the original energy variable is vanishing below $4$, growth at most $D_t y^p/16$, and the same bound multiplied by $(\log(w/y))^{1-p}$ for increments from $y$ to $w\in[y,2y]$. Raising the row by a factor $y$ and using the reciprocal compression estimate costs a factor $16$. The same pair of bounds also suffices on the upper lip at $s$. In this case the original energy power $p$ can be replaced by $2-(1-p)$ on $y\ge1$, and on $y<1$ both adjacent values vanish. Consequently the exponent used for crossed terms can be chosen as $1-p$ independently of the global regularity exponent of the family.

The interface `TransferEstimate f p K z` has three fields, vanishing below $4$, magnitude bounded by $K y^p/(1+|z|)^3$, and the corresponding logarithmic increment bound. In `Rows.correction_mass_of_profile` it is required only for $\Re z\le\tau$ and at $z=s+i0$. These two regions are included in the pair of half-planes used in [the filter estimate](RATE.md) once $s\ge2c-\tau$. Identifying the compactified profiles with the filter and proving the global family hypotheses remain separate tasks.

## Compact energy

For any $s>4$, $0<\tau<4$, let $K$ bound the magnitude of the same bank along the transfer ellipse. Its mass is at most $2\pi sK$. Keeping the original logarithm in the kernel estimate and applying $\log(1+v)\le v$ gives the all-spin bound

$$
|a_n(s)|\le\frac{6 K}{\tau}\sqrt{s(s-4)}\,e^{-n\alpha(s,\tau)}.
$$

The square root records the threshold suppression. At $s=4$ the projected interval itself has length zero. For $4<s\le S$ the prefactor can be replaced by $6KS/\tau$. The vertex may be chosen separately in each energy band, including $18/5$ and $399/100$.

For a family with ordinary compactified density bound $C\le K_0\varepsilon^2$ of exponent $\mu$, each of the six terms on a bounded ellipse is at most $H_\mu K_0\varepsilon^2 S^2$, directly from the twice-subtracted Hölder bound. If the scalar source norm obeys $\|Z\|\le L\varepsilon^2$, its contribution on three channels is at most $3D_{\rm ch}L\varepsilon^2$ using the operator bound of [ScalarOperator](../output/Froissart/ScalarOperator.lean). Thus [EllipseCorrection](../output/Froissart/EllipseCorrection.lean) uses the compact maximum $(6H_\mu K_0 S^2 + 3 D_{\rm ch} L)\varepsilon^2$. This part imposes no assumption on the sign of $1-p(\tau)$.

For application above every compact band one needs decay of the scalar channel in the complex variable as well. If a Hölder density with seminorm $C$ is supported on $[-R,R]$, then every side of its Cauchy transform has the bound

$$
|C_b f(z)|\le\frac{2+2R}{1+|z|}\left(\frac{H_\mu C}{2}+\int |f(x)|\,dx\right).
$$

Indeed for $|z|\le1+2R$ the uniform bound suffices. For $|z|>1+2R$ the denominator in the integral is at least $(1+|z|)/2$. The resulting three-channel envelope has precisely the form $W_1+s^{-1}$ from the arclength estimate. Combining this with the paired density estimate gives a contour mass bound of order $\varepsilon^2 (\log s)^{M+1}s^p$ whenever both source bounds have the common scale $\varepsilon^2 (\log s)^M$.

## Legendre continuation

[原稿高能下界](../input/manuscript/work/high-energy-margin.md) 用延迟阈值种子的正偏波把前向下界传到轻条带。这里用 [EllipseContinuation](../output/Froissart/EllipseContinuation.lean) 将这一环节分成一致核展开、解析角向展开和正性传递。所适配的上游证明包括 [lean-DLMF Sums 的平方根界](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/Legendre/Sums.lean#L372-L410)、[Christoffel–Darboux 及余项](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/Legendre/Sums.lean#L695-L806) 和 [AnalyticNeumannExpansion 的有限和换序与一致极限](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/Legendre/AnalyticNeumannExpansion.lean#L479-L643)。原库的 $Q$ 估计采用另一条负实轴割线约定。这里固定 $[-1,1]$ 的 Neumann 积分，在全外域直接使用上面的 Chebyshev 界。端点 $P_n(1)=1$ 引用本单元 [RateMarkov](../output/Froissart/RateMarkov.lean)。

Let $1\le r<R$, $E(w)\le r+r^{-1}$ and $E(z)\ge R+R^{-1}$. For either root $v$ of $v^2=w^2-1$, the product $(w+v)(w-v)$ is one. Choose the sign with $|w+v|\ge1$. The Schläfli–Laplace integral and the convex decomposition of $w+v\cos\theta$ between these two roots give $|P_n(w)|\le |w+v|^n\le r^n$. The exterior bound for $Q_n(z)$ is $H_R R^{-n}$ with $H_R=6\log(1+2/((R+R^{-1})/2-1))$. Both estimates include real points on either side of the segment where applicable.

The two three-term recurrences telescope, including the inhomogeneity $Q_1=zQ_0-1$. For $A_N=\sum_{n=0}^N(2n+1)P_n(w)Q_n(z)$ the result is

$$
(w-z) A_N=(N+1)(P_{N+1}(w)Q_N(z)-P_N(w)Q_{N+1}(z))-1.
$$

The focal radius is $2$-Lipschitz, so $|z-w|\ge (R+R^{-1}-r-r^{-1})/2$. The truncation error from $(z-w)^{-1}$ is bounded by

$$
\frac{2(N+1)H_R(r+1)}{R+R^{-1}-r-r^{-1}}(r/R)^N.
$$

The uniform error tends to zero even for $r=1$. Inserting the finite sum into Cauchy’s integral over an intermediate ellipse and applying the projection identity proves uniform convergence of $\sum c_nP_n$ on every smaller closed ellipse. Here $c_n=(n+1/2)\int_{-1}^1 f(x)P_n(x)\,dx$. For $x\ge1$ Bonnet’s recurrence gives $P_{n+1}(x)\ge P_n(x)\ge1$ by induction. Any continuous real-linear functional $L$ with $L(c_n)\ge0$ therefore satisfies $L(c_0)\le L(f(1))\le L(f(x))$ at right real points of the inner ellipse.

In the physical-transfer statement `absorptive_transfer`, let $T>0$ and let $g$ be analytic in $\Re t<T$, $\Re(4-s-t)<T$. Assume $L(g(t))=\Im A(s+i0,t)$ only for $4-s\le t\le0$. Apply the expansion to $f(z)=g((s-4)(z-1)/2)$. The exact coefficient identity is

$$
L(c_n)=\frac{2(2n+1)}{\sqrt{(s-4)/s}}\Im a_n(s).
$$

If all imaginary partial waves are nonnegative, this gives $\Im A(s+i0,0)\le L(g(t))$ for every $0\le t<T$. For a delayed absorptive row take $L=\Re$ and supply the analytic row separately. Taking $L=\Im$ on the original bank gives `upperTrace_im_continuation` with $T=4$ directly from the analytic slice. Applying the inelastic disk or the elastic identity gives the additional necessary lower bound $2|a_0(s)|^2/\sqrt{(s-4)/s}$ at every $s>4$. The delayed extension and its positive partial waves must still be established for the seed.

## Matched profile

[EllipseFilter](../output/Froissart/EllipseFilter.lean) 为 [RateWeight](../output/Froissart/RateWeight.lean) 与 [RateInterpolation](../output/Froissart/RateInterpolation.lean) 的假设和结论提供接口。设 $\tau=21/20$，$c=77/4$，$2c-\tau=749/20$。若 $s\ge749/20$，则 $z=s+i0$ 落在小根估计的右侧区域。椭圆上的 $t$ 和 $u$ 都落在左侧区域。对实谱采用对数能量 $1/8$-Hölder 估计，去权后大小常数为 $M\varepsilon^2$。令 $K$ 为 `transferCost (9 * M)`，则相同的 $K\varepsilon^2$ 和相同的指数 $1-p(\tau)$ 可用于三个参数位置。两次减除的全局正则性指数 $\mu$ 独立保留。

`Rows.deweighted_mass` 在给出正则族、实际图表的滤波表示和标量源界 $\|Z\|\le L\varepsilon^2$ 后，把积分质量控制为 $C\varepsilon^2\log s\,s^{p(\tau)}$。`Rows.deweighted_wave` 给出的偏波上界为

$$
2 C \varepsilon^2 (\log s)^2 s^{p(\tau)-1}e^{-n\alpha(s,\tau)}.
$$

这与 [RateFilter](../output/Froissart/RateFilter.lean) 中 `uniform_row` 的上界前提相同。这里的 $C$ 同时依赖标量窗口和两个源范数常数，独立于自旋和能量。滤波行表示只要求在左侧半平面和右侧高能实轴上成立。全局边值正则性、物理吸收行恒等式、轻条带下界等仍有独立前提，不能由该上界推出。

[RateReconstruction](../output/Froissart/RateReconstruction.lean) 的 `RegularRows.compressedRegion` 对实际的 `filteredChart` 给出上述等式，所以 `Family.filtered_mass`、`Family.filtered_wave` 和 `Family.filtered_compact` 直接作用于同一个 `filteredBanks` 与同一个标量修正。全域族估计和相应去权谱的性质分别见 [RateGlobal](../output/Froissart/RateGlobal.lean) 与 [Profile](PROFILE.md)。

## Delayed transfer strip

[EllipseExtension](../output/Froissart/EllipseExtension.lean) 单独使用已构建的 `EllipseBank` 和 `BoundaryPair` 作为局部依赖。设 $A$ 是题面内域 $D$ 上的函数，$B$ 满足原题的 `HasBankValues A B`。令 $T>16$。以下条件足以把同一上边值延拓到轻条带。

* 存在 $G$ 在 $U_T=\{(s,t):\Im s>0,\Re t<T,\Re(4-s-t)<T\}$ 上全纯。
* 在交集 $D\cap U_T$ 上 $G=A$。两函数在各自内域之外的任意取值不影响结论。

更常用的充分条件是 $A$ 本身在三个阈值都推迟至 $T$ 的 Mandelstam 域上全纯，此时可直接取 $G=A$。在 $s\ge4$ 固定后，令 $V_s=\{t:\Re t<T,\Re(4-s-t)<T\}$。证明不要求额外给出靠近原割线的局部界，也不要求把原始 $B$ 的某些标签预先设成相同。

1. 对目标 $p=(s,t)$，按标签 $b$ 取原逼近集 $S_b(p)$。其上的原联合极限可传到 $U_T\cap\overline{S_b(p)}$。先在 $p$ 的小球内用 $A$ 的联合极限获得 $\varepsilon/2$ 界，再在任意 $q\in U_T\cap\overline{S_b(p)}$ 处用 $G$ 的连续性从交集内部取极限。
2. 若 $\Im q_s>0$，则 $q$ 同时最多只有一个实坐标。若 $q$ 又在原域之外，唯一的实坐标必然在原割线上。因此凡满足 $p$ 的各个入射坐标的闭侧条件的 $q$ 都在 $\overline{S_b(p)}$。这里用的是原题非严格侧与在 $q$ 处的非空逼近滤子。
3. 对所有 $b_s=+$ 使用同一条路径。当 $\Re t\ge4$ 时取 $(s+i\eta,t)$，此时 $u$ 不可能在原割线上。否则取 $(s+i\eta,t-i\eta)$，使 $u$ 固定。两种情形都将可能处在原割线上的另一个坐标固定在实轴上，故路径在上一步所有闭包内。极限唯一性给出 $B(b,p)=B(+,+,+;p)$，包括原来的双割线交点。
4. 四种转移标签的闭包覆盖 $U_T$，所以得到 $G$ 在整个 $U_T$ 内趋向 $p$ 的联合极限。取 $\varepsilon=1$ 即得 $|G(q)|\le |B(+,+,+;p)|+1$ 的局部界。联合收敛蕴含位移切片 $G(s+i\eta,\cdot)$ 在 $V_s$ 上局部一致收敛，因而原来的 $B(+,+,+;s,\cdot)$ 在 $V_s$ 上全纯。任一紧子集亦有统一的位移界。

[EllipseDelayed](../output/Froissart/EllipseDelayed.lean) 进一步使用 Hermitian 性和 $s,t$ 交换，配合 [BoundaryEnergy](../output/Froissart/BoundaryEnergy.lean) 的 `conjugate_bank` 将上下两侧相减。对任意另外两个标签 $a,c$，在 $4\le x\le16$ 和 $s>4$ 有

$$
\frac{\operatorname{tJump}(B,a,c;(x,s))}{2i}=\Im A(s+i0,x).
$$

右端是原上边值的虚部，不依赖 $a,c$，故对应的 `stJump` 为零。由正偏波和解析延拓，上式是实数并且至少为 $\Im A(s+i0,0)$。这一步仍以种子在指定能量的所有偏波虚部非负为前提。没有假设最终振幅在更大的域中全纯。

如果只给出原 $D$ 内全纯与题面边值，则无法推出上述扩大域结论。[EllipseExample](../draft/EllipseExample.lean) 取 $f(z)=(2+\sqrt{4-z})^{-1}$ 的三个通道之和。它有界且满足 Hermitian 性、交叉与原题边值条件。在 $(s,t)=(20,5)$，两种 $t$ 标签的差为 $2i/5$，与 $T=17$ 扩大域要求的标签一致性矛盾。这只区分解析假设，该例没有展示酉性，不能充当原题的反例。
