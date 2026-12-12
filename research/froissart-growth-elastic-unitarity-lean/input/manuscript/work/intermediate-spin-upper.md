# Integrated contour bound for intermediate spins

Date: 2026-11-15. Status: conditional upper estimate for the explicit filtered reconstruction. The Legendre contour formula retains the factor $1/s$ that is lost by a supremum-only ellipse estimate. With the bounded deweighted profile and logarithmic-energy Hölder hypotheses used by the reconstruction, this gives the proposed optimized intermediate-spin rate. It does not by itself supply the absorptive lower bound, the coupled fixed point, or the full unitarity inequalities. The derivation awaits separate independent review.

## Fixed transfer cap

Use the heavy interval $[18.5,20]$, midpoint $c=19.25$, half-width $d=0.75$, and

$$
r(t)=\exp\!\left[-\operatorname{arcosh}\frac{c-t}{d}\right]
\quad(t<18.5),\qquad r_0=r(0).
$$

Its analytic continuation is the negative of the heavy-cut conformal coordinate $w(t)$ in [the filter construction](conformal-spectral-filter.md). Set

$$
q=0.98,\qquad \kappa=0.1,\qquad
p(t)=q+\kappa\log\frac{r(t)}{r_0}
\quad(t<18.5).
$$

Choose a fixed contour cap $T_c=2$. Then

$$
0.98=p(0)\le p(\tau)\le p(2)\simeq0.990979<1,
\qquad 0\le\tau\le T_c.
$$

No contour needs to approach the light threshold at 4. This is useful because the ordinary once-subtracted pieces used below converge uniformly throughout this range of exponents. The original globally defined amplitude remains the twice-subtracted crossing sum.

The filter degree can have any sufficiently large fixed baseline. For the estimates below, choose $N_0\ge6$ and use smooth interpolation between the adjacent integers in

$$
N(y)=N_0+\lfloor\kappa\log(y/S)\rfloor,
\qquad y\ge S>20.
$$

Increasing this fixed baseline changes constants, not any energy exponent or the positive-strip lower rate.

## Explicit input hypothesis

Assume the light profile, after the extension and optional buffer, is supported in $[4,L]$ with $L<18.5$ and has the matched form

$$
\sigma_y(x)=y^{p(x)}h(\log y)f_y(x),
$$

where $h$ is bounded, positive, and uniformly Hölder on bounded logarithmic increments. The zero-extended $f_y$ have a uniformly bounded $C^\mu$ norm, and

$$
\|f_y-f_{y'}\|_{C^\mu}
\le C|\log(y/y')|^\mu,
\qquad |\log(y/y')|\le\log2,
\qquad \mu>0.
$$

The mixed norm in [weighted-regularity.md](weighted-regularity.md) is designed to provide this vector-valued condition. Positivity of $f_y$ is not needed for the upper estimate; its absolute-value envelope is sufficient. A fixed positive buffer is compatible when it satisfies the same uniform profile bounds.

More generally let $M$ bound both the profile norm and the displayed energy seminorm. Every contour and coefficient upper bound below is linear in $M$. A fixed buffer or majorant of size $O(M)$ has the same property. No Lipschitz claim about a profile-dependent norm buffer in a mixed Hölder topology is needed for this estimate; the coupled-map construction must specify its buffer separately.

Let $E_y(t)$ be the resulting filtered row. All statements below concern this explicit row, not an arbitrary analytic function satisfying only a forward bound.

## Exact Legendre contour formula

Put $\delta=s-4$, and let the angular ellipse be

$$
z=\cosh(\alpha+i\theta),\qquad
\alpha=\alpha_\tau(s):=\operatorname{arcosh}\left(1+\frac{2\tau}{\delta}\right),
\qquad t=\frac\delta2(z-1),
$$

with $0<\tau\le T_c$. Its right transfer endpoint is $\tau$, and its left endpoint corresponds to $u=\tau$. The ellipse avoids both light cuts.

For the standard Legendre function $Q_\ell$, the jump across $[-1,1]$ is $Q_\ell^- -Q_\ell^+=i\pi P_\ell$. Therefore the problem's normalization gives the exact counterclockwise contour identity

$$
\boxed{
a_\ell(s)=\frac1{2\pi i\sqrt{s(s-4)}}
\oint_{\mathcal E_{s,\tau}}
A(s+i0,t)Q_\ell\!\left(1+\frac{2t}{s-4}\right)dt.
}
$$

Indeed $a_\ell=v(s)\int_{-1}^1AP_\ell dz/4$, and $dz=2dt/(s-4)$. This keeps the transfer Jacobian inside the estimate instead of replacing the entire contour by its maximum amplitude.

The useful uniform kernel bound follows from the standard-$Q$ Laplace representation

$$
Q_\ell(\cosh\eta)=e^{-(\ell+1)\eta}
\int_0^\infty
\left[1+(1-e^{-2\eta})\sinh^2(r/2)\right]^{-\ell-1}dr.
$$

For real $\eta>0$, this is the usual integral of $(\cosh\eta+\sinh\eta\cosh r)^{-\ell-1}$. It agrees with [DLMF 14.12.14](https://dlmf.nist.gov/14.12.E14) after converting Olver's normalization to the standard $Q_\ell$ by multiplying by $\ell!$.

For $\eta=\alpha+i\theta$, the real part of $1-e^{-2\eta}$ is at least $b=1-e^{-2\alpha}>0$. This both justifies continuation around the ellipse and gives, with $n=\ell+1$,

$$
\begin{aligned}
|Q_\ell(\cosh(\alpha+i\theta))|
&\le e^{-n\alpha}\int_0^\infty
[1+b\sinh^2(r/2)]^{-n}dr\\
&\le e^{-n\alpha}
\frac{\sqrt\pi\,\Gamma(n-1/2)}{\sqrt b\,\Gamma(n)}
\le\frac{Ce^{-n\alpha}}{\sqrt{n(1-e^{-2\alpha})}}.
\end{aligned}
$$

The second line uses $\sinh(r/2)\ge r/2$. Hence

$$
\boxed{
|a_\ell(s)|\le
\frac{Ce^{-(\ell+1)\alpha_\tau(s)}}
{\sqrt{s(s-4)}\sqrt{(\ell+1)(1-e^{-2\alpha_\tau(s)})}}
\oint_{\mathcal E_{s,\tau}}|A(s+i0,t)|\,|dt|.
}
$$

This estimate has no unnecessary factor of $\sqrt s$ from the length of a nonlocalized angular contour.

## Integrated filter estimate on the ellipse

The conformal function $r$ is a positive Laplace transform on $\operatorname{Re}t<18.5$. Consequently

$$
|r(t)|\le r(\operatorname{Re}t).
$$

On the ellipse,

$$
\operatorname{Re}t=\tau-(\delta+2\tau)\sin^2(\theta/2).
$$

In particular $|r(t)|\le r(\tau)<r(4)$. The exact filter remainder is a factor $r(t)^{N+1}$ times a Cauchy integral of the deweighted profile. Its denominators stay away from the light cut since $\operatorname{Re}t\le2<4$. The resulting pointwise bounds, including the bounded fractional-degree multipliers, have the form

$$
|E_y(t)|\le C y^{p(\tau)}(1+|t|)^{-m},
\qquad m>2,
$$

uniformly on all these ellipses. The same decay with a possibly smaller $m>2$ holds for $E_y-E_s$, multiplied by $s^{p(\tau)-\mu}|y-s|^\mu$ when $s/2\le y\le2s$. To see the uniformity, factor the matched energy power in the exact remainder. The inequality $|r(t)|\le r(\operatorname{Re}t)\le r(\tau)$ controls the logarithmically increasing degree, while the fixed baseline gives the remaining negative powers of transfer. Between $s/2$ and $2s$ only a bounded number of adjacent degrees occurs; smooth interpolation and the vector-valued Hölder assumption control the difference. Taking $N_0\ge6$ leaves at least three transfer-decay powers after these finite losses.

A pointwise decay estimate on the contour is not alone sufficient unless its arclength is also controlled. Write

$$
D=\delta+2\tau,\qquad v=\sqrt D\sin(\theta/2).
$$

On each half-ellipse,

$$
|t|\le C(1+v^2),\qquad
|dt|\le C\left[v+
\frac{\sqrt\tau}{\sqrt{1-v^2/D}}\right]dv,
\qquad0\le v\le\sqrt D.
$$

Also $r(\tau-v^2)\le C/(1+v^2)$. The integral of $(1+v^2)^{1-m}v$ is finite for $m>2$. For the second arclength term, split at $v=\sqrt D/2$; its endpoint part is $O(D^{3/2-m})$, and its other part is uniformly integrable. Thus

$$
\boxed{
\oint_{\mathcal E_{s,\tau}}
(1+|t|)|E_y(t)|\,|dt|\le C y^{p(\tau)},
\qquad0<\tau\le2.
}
$$

The same argument proves the contour Hölder estimate

$$
\oint_{\mathcal E_{s,\tau}}
|E_y(t)-E_s(t)|\,|dt|
\le C s^{p(\tau)-\mu}|y-s|^\mu,
\qquad s/2\le y\le2s.
$$

Constants are uniform as $\tau\downarrow0$. Reflection $t\leftrightarrow u$ gives identical bounds at the other angular endpoint.

## Crossing reconstruction on the contour

Regroup the six-term correction from [filtered-reconstruction.md](filtered-reconstruction.md) as

$$
\mathcal A=\frac1\pi\int_S^\infty
\left\{
E_y(t)[K_2(y;s)+K_2(y;u)]
+E_y(u)[K_2(y;s)+K_2(y;t)]
+E_y(s)[K_2(y;t)+K_2(y;u)]
\right\}dy.
$$

For the first direct pair use the exact identity

$$
K_2(y;s)+K_2(y;u)
=K_1(y;s)+K_1(y;u)-\frac{4-t}{y^2},
\qquad K_1(y;z)=\frac1{y-z}-\frac1y.
$$

Because $0<q\le p(\tau)\le p(2)<1$, these pieces are now separately integrable. The contour norm of the $K_1(y;s)$ Cauchy transform is $O(s^{p(\tau)})$. Split the energy integral into $y<s/2$, $s/2<y<2s$, and $y>2s$. The outer parts use the contour size bound; at the middle pole subtract $E_s$ and integrate the Hölder remainder against $|y-s|^{-1}$. Its contribution is

$$
Cs^{p(\tau)-\mu}\int_0^{s/2}h^{\mu-1}dh
=O(s^{p(\tau)}).
$$

The constant principal-value term and imaginary boundary term have the same order. The bounds are uniform in $p(\tau)$ because it stays in a compact subinterval of $(0,1)$.

On the ellipse $\operatorname{Re}u\le2$ and $|u|\le Cs$, so

$$
|K_1(y;u)|\le\frac{Cs}{y(y+s)},\qquad y\ge S>20.
$$

The contour size bound therefore gives another $O(s^{p(\tau)})$ contribution. The residual subtraction is bounded in contour norm by $C\int_S^\infty y^{p(\tau)-2}dy=O(1)$, using the weighted row bound. The reflected direct pair is identical.

For the remaining crossed term, $\operatorname{Re}t,\operatorname{Re}u\le2$ imply

$$
|K_2(y;t)+K_2(y;u)|\le\frac{Cs}{y^2}.
$$

The ellipse length is $O(s)$. For real $s$ sufficiently large, the filter coefficient bound gives $|E_y(s)|\le Cy^q s^{-N_0}$; this follows also by reflection of the conformal coordinate about $c$, followed by the negative-transfer estimate. Hence this crossed term has contour norm $O(s^{2-N_0})$. Altogether,

$$
\boxed{
\oint_{\mathcal E_{s,\tau}}
|\mathcal A(s+i0,t)|\,|dt|
\le C\left(s^{p(\tau)}+1+s^{2-N_0}\right)
\le C's^{p(\tau)}.
}
$$

The fixed cap 2 is useful, not cosmetic: splitting into the displayed $K_1$ terms at a cap with $p(\tau)\ge1$ would be invalid. The globally convergent $K_2$ pairs can be estimated directly in that case, but no such extension is needed here.

## Compact real corrections

The unsubtracted compact single-spectral lift in [elastic-low-wave.md](elastic-low-wave.md) has the form $f(s)+f(t)+f(u)$, with $f(z)=O(1/z)$ at infinity and bounded boundary values. For $\tau\le2$, its contour integral is $O(1+\log s)$: each endpoint has a bounded contribution, while the large-transfer part integrates $1/|t|$. The $f(s)$ term is also $O(1)$ after multiplication by the contour length.

For a once-subtracted version of the lift, remove its angular constant before estimating any $\ell\ge1$; that constant projects to zero. A compact unsubtracted double-spectral piece has the same or a smaller contour growth. Thus these real corrections contribute only

$$
O\!\left(\frac{\log s}{s}
\frac{e^{-(\ell+1)\alpha_\tau}}
{\sqrt{(\ell+1)\alpha_\tau}}\right),
$$

which is lower order than the filtered-tail estimate below. No high-energy absorptive lower bound is asserted for these real pieces separately.

## Optimized rate

Combining the contour integral with the kernel bound gives, for the complete filtered correction including the compact real pieces,

$$
\boxed{
|a_\ell(s)|\le
C s^{p(\tau)-1}
\frac{e^{-(\ell+1)\alpha_\tau(s)}}
{\sqrt{(\ell+1)\alpha_\tau(s)}},
\qquad0<\tau\le2,
}
$$

with harmless logarithmic factors allowed when using weaker versions of the input estimates. The constants are uniform in $\tau$ in this interval, apart from the explicitly displayed factor.

For fixed $K,c_1>0$, consider

$$
c_1\sqrt{s\log s}\le\ell\le K\sqrt s\log s,
\qquad \lambda=\frac\ell{\sqrt s\log s}.
$$

Define

$$
U_2(\lambda)=\inf_{0\le\tau\le2}
\left[p(\tau)-2\lambda\sqrt\tau\right].
$$

Choose a minimizing $\tau$, replaced by $(\log s)^{-2}$ if necessary. This replacement changes the exponent by at most $C/\log s$ uniformly for $\lambda\le K$. Also

$$
\alpha_\tau(s)=\frac{2\sqrt\tau}{\sqrt s}+O(s^{-3/2}),
$$

uniformly on $0\le\tau\le2$. The explicit $Q$ prefactor is at most a fixed power of $\log s$ throughout the displayed spin range. Therefore

$$
\boxed{
|a_\ell(s)|\le C(\log s)^C s^{U_2(\lambda)-1},
\qquad
c_1\sqrt{s\log s}\le\ell\le K\sqrt s\log s.
}
$$

This is a genuine contour estimate for the explicit reconstruction under its weighted profile hypotheses. It is not obtained by differentiating a pointwise Regge ansatz or by dropping the angular Jacobian. Pairing it with a lower coefficient rate and checking the uniform rate gap is a separate step.

## Coupling scale

Let $C=A_2+U$ be the filtered correction and the compact S-wave lift. If the deweighted spectral norm is at most $C_0\varepsilon^2$ and the compact lift has norm at most $C_1\varepsilon^2$, with fixed $C_0,C_1$ for $0<\varepsilon\le\varepsilon_0$, the same proof gives

$$
|a_\ell[C](s)|
\le C\varepsilon^2(\log s)^C
s^{U_2(\lambda)-1}
$$

with constants and an initial energy independent of $\varepsilon$. The tail profile, buffer, and compact lift must all obey these uniform size bounds. Combined with a lower absorptive bound of order $\varepsilon^2$, a strict negative rate gap would therefore yield an $O(\varepsilon^2)$ quadratic ratio, uniformly for $0<\varepsilon\le\varepsilon_0$. This is the form needed to choose a single high-energy onset before treating the remaining compact energy interval.
