# Full elastic kernel norm

Date: 2026-11-15. Status: complete conditional size estimate; no full amplitude construction. This note extends the product-region result in [elastic-kernel-scaling.md](elastic-kernel-scaling.md) to the entire physical Mandelstam kernel. It gives a bilinear weighted norm bound, including the elastic threshold. The bound applies to complex input after taking absolute values and therefore does not require positivity of double spectral data. Dispersive reconstruction, crossing, Hölder control in the elastic variable, and physical inelastic unitarity remain separate requirements.

Continuation: [weighted-regularity.md](weighted-regularity.md) supplies the variable-exponent Hölder and mixed-increment estimate; [filtered-reconstruction.md](filtered-reconstruction.md) supplies an explicit crossing reconstruction under compatible input hypotheses. The full coupled amplitude and its inelastic margins are still unresolved.

The starting operator is [Kupsch's supplied source](../input/arxiv-0801.4871v3/source/main.tex), equations `el-4`–`el-6`. Fix $4<x\le16$, set $a=x-4$, and write

$$
Q_x[F,G](t)=\int_4^\infty\!dt_1\int_4^\infty\!dt_2\,
K_x(t;t_1,t_2)F(t_1)G(t_2),
$$

where the physical kernel has support $t>t_+(t_1,t_2)$ and

$$
K_x(t;t_1,t_2)=\frac{2}{\pi\sqrt{xa}}
\frac{\mathbf1_{t>t_+}}{\sqrt{(t-t_+)(t-t_-)}}.
$$

## Exact rapidity coordinate

Put

$$
t=\frac a2(\cosh r-1),\qquad
t_i=\frac a2(\cosh r_i-1),\qquad
r_0=\operatorname{arcosh}\left(1+\frac8a\right).
$$

The integration thresholds $t_i\ge4$ become $r_i\ge r_0$, and direct substitution gives

$$
t_\pm=\frac a2\bigl(\cosh(r_1\pm r_2)-1\bigr).
$$

Thus the full physical support is exactly $r>r_1+r_2$. There is no omitted region near the square-root singularity. The transformed kernel and measure are

$$
K_x\,dt_1dt_2
=\frac1\pi\sqrt{\frac ax}\,
\frac{\sinh r_1\sinh r_2}
{\sqrt{[\cosh r-\cosh(r_1+r_2)][\cosh r-\cosh(r_1-r_2)]}}
\,dr_1dr_2.
$$

Let $d=r-r_1-r_2\ge0$. The dimensionless ratio in this formula equals

$$
\frac{e^{-d}}2
\frac{(1-e^{-2r_1})(1-e^{-2r_2})}
{\sqrt{(1-e^{-d})(1-e^{-(r+r_1+r_2)})
(1-e^{-(r-r_1+r_2)})(1-e^{-(r+r_1-r_2)})}}.
$$

For $4<x\le16$, one has $r_0\ge\log3$. The three nonsingular denominator factors are bounded below by $1-e^{-4r_0}$, $1-e^{-2r_0}$, and $1-e^{-2r_0}$, respectively. The two numerator factors are between $1-e^{-2r_0}$ and 1. Consequently the exact ratio is bounded above and below by

$$
c_0 k(d)\le\text{ratio}\le C_0 k(d),
\qquad
k(d)=\frac{e^{-d}}{\sqrt{1-e^{-d}}},
$$

with universal constants

$$
c_0=\frac{32}{81},\qquad
C_0=\frac{81}{16\sqrt{80}}.
$$

In particular, the integrable $d^{-1/2}$ singularity is controlled on the whole support, uniformly down to $x=4$.

## Full convolution comparison

Center the input rapidities at their threshold:

$$
r_i=r_0+u_i,\qquad r=2r_0+R,\qquad
f_x(u)=F\!\left(\frac a2[\cosh(r_0+u)-1]\right),
$$

and define $g_x$ similarly. The domain is $u_1,u_2\ge0$, $u_1+u_2<R$. With convolution on $[0,\infty)$,

$$
\boxed{
|Q_x[F,G](t(2r_0+R))|
\le\frac{C_0}{\pi}\sqrt{\frac ax}\,
(k*|f_x|*|g_x|)(R).
}
$$

For real nonnegative $F,G$, the same expression with $C_0$ replaced by $c_0$ is a lower bound. This is a full-kernel comparison, not an asymptotic replacement of the kernel. Below $r=2r_0$, the output is zero.

For a power weight, put

$$
k_p(d)=e^{-pd}k(d)=\frac{e^{-(p+1)d}}{\sqrt{1-e^{-d}}}.
$$

It is integrable exactly when $p>-1$, with

$$
\int_0^\infty k_p(d)\,dd=\mathrm B(p+1,1/2).
$$

The factorization of exponentials therefore reduces the growing transfer weight $e^{pu}$ to an exponentially decaying convolution kernel.

## Weighted bilinear bound

Fix $p>-1$ and $\beta>1$. Set $h_\beta(u)=(1+u)^{-\beta}$ and

$$
N_x(F)=\sup_{u\ge0}
e^{-pu}(1+u)^\beta
\left|F\!\left(\frac a2[\cosh(r_0+u)-1]\right)\right|.
$$

The elementary convolution estimate

$$
(h_\beta*h_\beta)(R)
\le H_\beta h_\beta(R),
\qquad H_\beta=\frac{2^{\beta+1}}{\beta-1},
$$

follows by splitting at $R/2$, using symmetry and $(1+R-r)^{-\beta}\le2^\beta(1+R)^{-\beta}$ for $r\le R/2$, and integrating $(1+r)^{-\beta}$ over the half-line.

Moreover,

$$
(k_p*h_\beta)(R)\le J_{p,\beta}h_\beta(R),\qquad
J_{p,\beta}=\int_0^\infty k_p(d)(1+d)^\beta\,dd<\infty.
$$

Here $h_\beta(R-d)/h_\beta(R)\le(1+d)^\beta$ for $0\le d\le R$. Applying the full convolution comparison gives

$$
|Q_x[F,G](t(2r_0+R))|
\le\frac{C_0}{\pi}\sqrt{\frac ax}\,
H_\beta J_{p,\beta}
N_x(F)N_x(G)e^{pR}h_\beta(R).
$$

The output norm uses the input-centered variable $u=r-r_0=R+r_0$. Since

$$
\frac{h_\beta(R)}{h_\beta(R+r_0)}\le(1+r_0)^\beta,
$$

one obtains the explicit estimate

$$
\boxed{
N_x(Q_x[F,G])
\le C_{p,\beta}
\sqrt{\frac ax}\,e^{-pr_0}(1+r_0)^\beta
N_x(F)N_x(G),
\quad C_{p,\beta}=\frac{C_0H_\beta J_{p,\beta}}{\pi}.
}
$$

This is valid for arbitrary complex $F,G$ of finite norm. If the two elastic banks are treated as separate inputs, their phases need not be constrained for this size estimate.

## Threshold and transfer weight

The exact identity

$$
q_x=e^{-r_0}=\frac{\sqrt x-2}{\sqrt x+2}
=\frac a{(\sqrt x+2)^2}
$$

shows that the norm coefficient behaves as

$$
\sqrt{\frac ax}\,e^{-pr_0}(1+r_0)^\beta
\asymp a^{p+1/2}(1+|\log a|)^\beta
\quad (a\downarrow0).
$$

It therefore vanishes at threshold for every $p>-1/2$, including the growing regime $p>1$. The apparent $a^{-1/2}$ factor in the original kernel is compensated by the location of its support and the transfer weight.

These norms have a direct transfer-space interpretation. For $u\ge0$,

$$
\frac{t(r_0+u)}4
=e^u\left(\frac{1-q_xe^{-u}}{1-q_x}\right)^2,
\qquad 0<q_x\le\frac13.
$$

Hence $e^u\le t/4\le(9/4)e^u$ uniformly in $x$. The norm $N_x$ is uniformly equivalent, with constants depending only on $p,\beta$, to

$$
\sup_{t\ge4}
\frac{|F(t)|}{t^p[1+\log(t/4)]^{-\beta}}.
$$

The full elastic threshold is

$$
t_{\rm el}(x)=\frac{16x}{x-4},\qquad
\frac{t(2r_0+R)}{t_{\rm el}(x)}
=e^R\left(\frac{1-q_x^2e^{-R}}{1-q_x^2}\right)^2.
$$

This also makes the threshold suppression geometrically transparent: as $x\downarrow4$, the quadratic output begins at arbitrarily large transfer.

For $p>-1/2$, the coefficient in the boxed norm bound has a finite supremum over $4<x\le16$. Thus the space with norm $\sup_xN_x(F_x)$ is a Banach space on which the rowwise bilinear map is bounded. For $Q(F)=Q[F,F]$, bilinearity also gives the local Lipschitz estimate

$$
\|Q(F)-Q(G)\|\le C_*(\|F\|+\|G\|)\|F-G\|.
$$

Here $C_*$ is the displayed uniform coefficient. This is an estimate for the nonlinear discontinuity operator alone.

## Endpoint consequence

For a fixed $x$, positive inputs comparable to $t^p(1+\log(t/4))^q$ can now be bounded both above and below using the full convolution, for $p>-1$. The convolution $k_p$ has an exponential tail, so it preserves the large-$R$ power or logarithmic order of the convolution of the two input logarithmic factors. The full output consequently has the same three orders found previously on a restricted corridor:

$$
Q_x[F,F](t)\asymp
\begin{cases}
t^p(\log t)^{2q+1},&q>-1,\\[1mm]
t^p\log\log t/\log t,&q=-1,\\[1mm]
t^p(\log t)^q,&q<-1.
\end{cases}
$$

For the last line, bounded positive data on finite transfer intervals are understood, with the stated comparison at large transfer; the integral of the input logarithmic factor controls the constant. An exponential kernel preserves these orders by splitting its integration into $d\le R/2$ and $d>R/2$: on the first region the regularly varying factor at $R-d$ is comparable to its value at $R$, while the second is exponentially small compared with any power of $R$.

The obstruction at $q\ge-1$ thus persists for the full positive map, whereas the integrable logarithmic class $q<-1$ genuinely closes at the size-estimate level. This does not require the eventual physical forward amplitude to have a decaying logarithm: the estimate is at fixed crossed elastic variable, and its transfer exponent $p$ may be chosen strictly above a candidate input's actual exponent.

## Remaining construction problem

The estimate removes the unproved full-kernel upper bound from the earlier corridor analysis. It does not establish a Froissart amplitude. A dispersive fixed point still needs all of the following:

* A reconstruction operator mapping the double spectral output into boundary discontinuities in a compatible weighted space. For $p>1$, additional subtractions or equivalent crossing cancellations are necessary.
* Hölder estimates in $x$, including how the moving support and any $x$-dependent Regge exponent enter the norm. The size bound alone does not provide the problem's boundary regularity.
* The low partial-wave elastic identities needed to fix subtraction data; the Mandelstam equation alone only controls the appropriate higher-spin sector in a subtracted representation.
* A bound preserving the positive forward lower coefficient and the high-energy inelastic margin for every spin.

In particular, a bounded quadratic map is only one factor in the reconstruction-and-unitarity iteration. Positivity of the kernel must not be confused with positivity of the physical partial-wave margins after crossing and subtraction. The most direct next step is to test an explicit twice-subtracted reconstruction on this space, allowing signed inelastic spectral input, and determine which subtraction moments or crossed tails leave the space.
