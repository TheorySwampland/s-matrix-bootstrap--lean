# Elastic kernel scaling

Date: 2026-11-15.

Status: conditional analytic estimate. This note sharpens the endpoint of the product-region estimate in [classical-construction.md](classical-construction.md). It concerns a positive input on a fixed elastic strip, not every amplitude in the research class. It supplies no no-go theorem for forward Froissart growth.

## Kernel support

Fix $x\in(4,16)$ and put $a=x-4$. In [Kupsch's source](../input/arxiv-0801.4871v3/source/main.tex), equations `el-4`–`el-5`, the physical branch of the elastic kernel is

$$
K_x(t;t_1,t_2)
=\frac{\kappa_x\,\mathbf 1_{t>t_+}}
{\sqrt{(t-t_+)(t-t_-)}},
\qquad \kappa_x=\frac{2}{\pi\sqrt{x(x-4)}},
$$

where

$$
t_\pm=t_1+t_2+\frac{2t_1t_2}{a}
\pm\frac{2}{a}\sqrt{t_1t_2(t_1+a)(t_2+a)}.
$$

Indeed these are the roots in $t$ of the quadratic under the square root in `el-5`. Both roots are nonnegative. The physical support is $t>t_+$, not the other component $t<t_-$ where the discriminant is also positive. This branch specification is consistent with the explicit theta-function formulation in [arXiv:2601.22145v1](../input/arxiv-2601.22145v1/source/2PRR.tex), source equations `eq:mandelstam-eqn` and `eq:eta-t-z1-def`.

Choose

$$
0<z_0<z_1<\frac a4
$$

and then $M>\max(4,e)$ sufficiently large that

$$
c_*:=\frac{4z_1}{a}+\frac{4z_1}{M}<1.
$$

Use the product corridor

$$
t_1=y,\qquad t_2=\frac{zt}{y},\qquad
z_0\le z\le z_1,\qquad M\le y\le\frac{zt}{M}.
$$

It is nonempty for $t>M^2/z_0$, and both integration variables are at least $M$. Since $t_1t_2=zt$ and each $t_i\le zt/M$,

$$
\frac{t_+}{t}
\le\frac{2z}{M}+\frac{2z}{a}
+\frac{2z}{a}\left(1+\frac aM\right)
=\frac{4z}{a}+\frac{4z}{M}\le c_*<1.
$$

Thus the entire corridor lies on the physical support. Moreover

$$
\frac{\kappa_x}{t}\le K_x(t;y,zt/y)
\le\frac{\kappa_x}{(1-c_*)t}.
$$

The Jacobian is $dt_1dt_2=(t/y)\,dy\,dz$. Therefore the combined kernel and measure are bounded above and below by fixed positive multiples of $dy\,dz/y$.

## Endpoint estimate

Suppose the two boundary values of the input on this fixed strip coincide with a real nonnegative function $b(v)$:

$$
B_t(x+i0,v)=B_t(x-i0,v)=b(v)\ge0,
$$

and, for $v\ge M$,

$$
c\,v^p(\log v)^q\le b(v)\le C\,v^p(\log v)^q
$$

with $p,q\in\mathbb R$ and $c,C>0$. These are additional hypotheses, not consequences of the problem statement. They apply, for example, to an appropriate real seed with no discontinuity in the elastic variable, if its fixed-strip asymptotic has the displayed sign.

Let $Q_x^{\rm cor}[b](t)$ be the elastic quadratic integral restricted to the corridor. Writing $L=\log t$, $m=\log M$, and $U=L+\log z$, the preceding bounds give

$$
Q_x^{\rm cor}[b](t)
\asymp t^p\int_{z_0}^{z_1}z^p J_q(L+\log z;m)\,dz,
$$

where

$$
J_q(U;m)=\int_m^{U-m}r^q(U-r)^q\,dr.
$$

All comparison constants are independent of $t$. The one-dimensional integral has three regimes:

$$
J_q(U;m)\sim
\begin{cases}
\mathrm B(q+1,q+1)U^{2q+1},&q>-1,\\[2mm]
2U^{-1}\log U,&q=-1,\\[2mm]
\displaystyle\frac{2m^{q+1}}{-q-1}U^q,&q<-1.
\end{cases}
$$

For $q>-1$, substitute $r=Uv$ and use integrability at $v=0,1$. At $q=-1$, the exact identity is

$$
J_{-1}(U;m)=\frac2U\log\frac{U-m}{m}.
$$

For $q<-1$, split the integral at $U/2$, use symmetry, and apply dominated convergence to

$$
U^{-q}J_q(U;m)
=2\int_m^{U/2}r^q(1-r/U)^q\,dr.
$$

The dominating function is $2^{-q}r^q$, which is integrable on $[m,\infty)$. Bounded shifts $U=L+\log z$ do not change the scaling, uniformly for $z\in[z_0,z_1]$. Consequently

$$
Q_x^{\rm cor}[b](t)\asymp
\begin{cases}
t^p(\log t)^{2q+1},&q>-1,\\[1mm]
\displaystyle t^p\frac{\log\log t}{\log t},&q=-1,\\[2mm]
t^p(\log t)^q,&q<-1.
\end{cases}
$$

For the full integral, global nonnegativity of $b$ permits the lower bound $Q_x[b]\ge Q_x^{\rm cor}[b]$. Thus the weight $t^p(\log t)^q$ cannot bound the positive quadratic map at the same power $p$ when $q\ge-1$: the ratio grows as $(\log t)^{q+1}$ for $q>-1$, and as $\log\log t$ at $q=-1$. Making $c$ arbitrarily small does not make either ratio uniformly bounded as $t\to\infty$.

For $q<-1$, only the corridor contribution has been shown to preserve the weight. An upper bound for the full kernel still requires control of its remaining region, including $z\to0$, the boundary $t=t_+$, and finite values of one integration variable. No full contraction conclusion is asserted.

If the input changes sign or has nonconstant complex phase on the elastic banks, positivity of the kernel does not imply positivity of the quadratic pairing. In that case the corridor calculation gives a contribution, not a lower bound on the full integral. It cannot be applied to the final amplitude without proving the sign hypothesis.

## Logarithmic convolution

The corridor exposes a multiplicative convolution in transfer. Writing

$$
b(t)=t^p h(\log t),
$$

the high-high portion of the map has the schematic form

$$
t^{-p}Q_x[b](t)
\approx\kappa_x\int_0^{a/4}
\frac{z^p\,(h*h)(\log t+\log z)}{\sqrt{1-4z/a}}\,dz.
$$

This formula is an asymptotic model, not a proved global replacement for the kernel. The unweighted $z$ integral is finite when $p>-1$ and equals

$$
\int_0^{a/4}\frac{z^p\,dz}{\sqrt{1-4z/a}}
=\left(\frac a4\right)^{p+1}\mathrm B\left(p+1,\frac12\right).
$$

The endpoint transition $q=-1$ is exactly the integrability transition for $h(L)=L^q$ at large logarithmic energy. A useful scalar convolution estimate is available for any nonnegative decreasing integrable $h$ with $h(L/2)\le C_hh(L)$:

$$
(h*h)(L)
=2\int_0^{L/2}h(r)h(L-r)\,dr
\le2C_h\|h\|_1h(L).
$$

Besides $h(L)=(1+L)^{-1-\epsilon}$, this permits the slower integrable decay

$$
h(L)=\frac{1}{(1+L)[\log(e+L)]^{1+\epsilon}},\qquad \epsilon>0.
$$

This gives a concrete candidate for refining a positive fixed-strip norm near the marginal case. It does not produce the target forward growth; a positive input with $h(L)=L^2$ is outside this convolution-stable class.

## Resummation diagnostic

A solvable scalar model shows why following a single fixed logarithmic power can miss the effect of repeated iterations. Consider

$$
h(L)=g+\lambda C\,(h*h)(L),\qquad g,\lambda,C>0.
$$

Taking a Laplace transform gives the branch connected to small $\lambda$,

$$
\widehat h(\omega)
=\frac{1-\sqrt{1-4\lambda Cg/\omega}}{2\lambda C}.
$$

The source pole at $\omega=0$ is accompanied by a new rightmost branch point at $\omega_*=4\lambda Cg>0$. Its square-root behavior gives an asymptotic contribution proportional to $e^{\omega_*L}L^{-3/2}$. In transfer variables this changes $t^p$ into $t^{p+\omega_*}$, with a logarithmic prefactor. This statement concerns the explicitly displayed scalar equation only.

For the real Mandelstam problem, spectral reconstruction, crossing, and phase information have been omitted from this model. The diagnostic is that a positive perturbation series can require a shifted Regge exponent, even at arbitrarily small coupling. A constructive treatment should either prove logarithmic convolution closure in an appropriate decaying class or track the moving singularity and the cancellations between elastic banks. The forward Froissart question requires the latter possibility to remain open: the problem fixes behavior at $t=0$, whereas the present estimates are at a fixed elastic crossed variable $x>4$.
