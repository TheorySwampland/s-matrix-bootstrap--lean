# 第二类 Legendre 函数的乘积

[原稿对应位置](../input/manuscript/work/finite-energy-margin.md#exact-higher-wave-defect-at-the-spectral-fixed-point)用到无界区间上的乘积公式。下面是 [HeineReal](../output/Froissart/HeineReal.lean)、[Product](../output/Froissart/Product.lean) 与 [Landau](../output/Froissart/Landau.lean) 已编过的独立证明。

## Product formula

Let $n$ be a nonnegative integer, $x,y>1$, $b=\sqrt{x^2-1}$ and $d=\sqrt{y^2-1}$. Write $D_x(v)=x+b\cosh v$. In the standard normalization

$$
Q_n(x)=\int_0^\infty D_x(v)^{-n-1}\,dv.
$$

Set $z=xy+bd\cosh u$. Consider the scalar

$$
F(u,v)=z+(by+xd\cosh u)\cosh v+d\sinh u\sinh v.
$$

For fixed $u$ the difference of the squares of the last two coefficients is $z^2-1$. The first coefficient is positive. Therefore $F(u,v)=D_z(v+t)$ for a real $t$ depending only on $u$. Conversely, for fixed $v$,

$$
F(u,v)=yD_x(v)+d[(b+x\cosh v)\cosh u+\sinh v\sinh u].
$$

The analogous difference of squares is $D_x(v)^2$, so $F(u,v)=D_x(v)D_y(u+t')$ for a real $t'$ depending only on $v$. Both statements follow by taking the shift to be the inverse hyperbolic sine of the second coefficient divided by the positive square root of the difference. Each section requires just translation invariance of Lebesgue measure.

The second description gives the finite integral of the norm of $F^{-n-1}$ on $\mathbb R^2$. Fubini and evenness give $4Q_n(x)Q_n(y)=4\int_0^\infty Q_n(xy+bd\cosh u)\,du$. On $u>0$, the change of variable $z=xy+bd\cosh u$ has Jacobian $bd\sinh u=\sqrt{(z-z_+)(z-z_-)}$ with $z_\pm=xy\pm bd$. This proves the exact kernel identity

$$
Q_n(x)Q_n(y)=\int_{z_+}^{\infty}
\frac{Q_n(z)}{\sqrt{(z-z_+)(z-z_-)}}\,dz.
$$

The right side is strictly positive. Since Lean assigns zero to a nonintegrable Bochner integral, the identity also certifies absolute integrability. The zeros assigned to divergent integrals cannot account for this equality.

## 对应

| 声明 | 推导位置 |
| --- | --- |
| `qLeg_coe`、`qLeg_zero`、`qLeg_one`、`qLeg_recurrence` | TauCeti 的 Heine 归一化及首项 |
| `qLeg_pos`、`integral_heinePower` | 正性与全实轴因子 2 |
| `qLeg_mul_rapidity`、`integrableOn_qLeg_rapidity` | 两次平移、换序与双曲坐标下乘积 |
| `landau_integral` | 单调换元，仅用上根以上的物理支 |
| `qLeg_mul`、`integrableOn_qLeg_landau` | 原稿中的第二类 Legendre 乘积和收敛 |

该式本身不含振幅。振幅的 Froissart–Gribov 反演、双谱核与偏波的积分交换和非线性反馈还须各自验证。
