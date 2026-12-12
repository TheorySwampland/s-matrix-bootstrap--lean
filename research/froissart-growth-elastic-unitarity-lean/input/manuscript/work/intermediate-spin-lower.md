# Intermediate spin lower bound for the spectral filter

Date: 2026-11-15. Status: a uniform conditional coefficient lower bound. It supplies the lower side of the intermediate-spin margin problem in [high-energy-margin.md](high-energy-margin.md), including the required $1/s$ projection factor. It does not establish the matching real-part upper estimate or the full coupled amplitude. The derivation awaits independent review.

## Statement

Let the heavy filter interval have midpoint $c$, half-width $d$, and left endpoint $R_1=c-d$. Write

$$
r(t)=\exp\!\left[-\operatorname{arcosh}\frac{c-t}{d}\right],
\qquad t<R_1,
\qquad D(t)=\sqrt{(c-t)^2-d^2}.
$$

Thus $(\log r)'(t)=1/D(t)$. Fix an interval $I=[a,b]\Subset(4,16)$ and suppose the nonnegative light row obeys

$$
\sigma_s(x)\ge c_f s^{a_f}(\log s)^m,
\qquad x\in I,
$$

at every sufficiently large $s$. The seed-forced estimate of the margin note permits $a_f=1$ and $m=5$; dropping the logarithm also permits $m=0$.

The filter is

$$
E_s(t)=\sum_{n>N(s)}b_n(s)r(t)^n,
\qquad b_n\ge0,\qquad N(s)=\kappa\log s+O(1),\quad\kappa>0.
$$

Smooth convex interpolation of neighboring integer truncations is allowed. Define

$$
H=\log s,\qquad \lambda=\frac{\ell}{\sqrt s H},
$$

and the rate

$$
\mathcal L_b(\lambda)
=a_f+\inf_{0\le\tau\le b}
\left\{\kappa\log\frac{r(\tau)}{r(b)}-2\lambda\sqrt\tau\right\}.
$$

For every fixed $K<\infty$, there are $C_K>0$ and $s_K$ such that the even absorptive waves of the symmetrized filtered row satisfy

$$
\boxed{
\operatorname{Im}a_\ell[\mathcal A](s)
\ge C_K H^{m-1}s^{\mathcal L_b(\lambda)-1},
\quad s\ge s_K,\quad
0\le\ell\le K\sqrt s\log s,\quad\ell\text{ even}.
}
$$

The constants may depend on the fixed light interval, the lower-floor constant, the filter parameters, and $K$, but not on $s$ or $\ell$. This estimate includes $\lambda\to0$; no fixed positive lower bound on the rescaled spin is required.

## Positive projection and the angular factor

Put $\delta=s-4$ and

$$
J_\ell(n;s)=\frac12\int_{-1}^1
r\!\left(\frac\delta2(z-1)\right)^nP_\ell(z)\,dz.
$$

The positive Laplace representation from the margin note is

$$
r(t)^n=n\int_0^\infty e^{-(c-t)v}I_n(dv)\frac{dv}{v}.
$$

Consequently

$$
J_\ell(n;s)=\int_0^\infty
\frac nve^{-cv}I_n(dv)e^{-k}i_\ell(k)\,dv,
\qquad k=\frac\delta2v,
$$

where $i_\ell(k)=\frac12\int_{-1}^1e^{kz}P_\ell(z)dz>0$ is the modified spherical Bessel function. Absolute integrability justifies the interchange; the resulting integrand is positive.

Rodrigues' formula and integration by parts give the exact identity

$$
2k e^{-k}i_\ell(k)
=\frac1{\ell!}\int_0^{2k}
e^{-u}u^\ell\left(1-\frac{u}{2k}\right)^\ell du.
$$

An elementary estimate retains its normalization uniformly in the regime needed here. Set

$$
A=\ell+1,\qquad B=\frac\ell{2k},\qquad
\Delta_{\ell,k}=
\frac{(1+\ell/4)(\ell+1)(\ell+2)}{k^2(1+B)^2}.
$$

Then

$$
(1+B)^{-A}(1-\Delta_{\ell,k})
\le2k e^{-k}i_\ell(k)\le(1+B)^{-A}.
$$

For the upper bound, use $\log(1-z)\le-z$ and enlarge the integral to the positive half-line. For the lower bound, restrict it to $u\le k$, use $\log(1-z)\ge-z-z^2$ for $0\le z\le1/2$, and normalize by a gamma variable $V$ of shape $A$ and rate $1+B$. The remaining factor is at least

$$
1-\Pr(V>k)-\frac\ell{4k^2}\mathbb EV^2
\ge1-\frac{(1+\ell/4)A(A+1)}{k^2(1+B)^2}.
$$

Thus whenever $(\ell+1)^3/k^2\to0$,

$$
e^{-k}i_\ell(k)
=\frac1{2k}\exp\left[-\frac{\ell(\ell+1)}{2k}
+O\!\left(\frac{(\ell+1)^3}{k^2}\right)\right].
$$

In particular, for $v=\zeta H$ with $\zeta$ in any fixed compact subset of $(0,\infty)$ and $0\le\lambda\le K$,

$$
e^{-k}i_\ell(k)
=\frac{s^{-\lambda^2/\zeta}}{\delta\zeta H}
\left[1+O_K\!\left(\frac{H}{\sqrt s}\right)\right].
$$

This also includes $\ell=0$. The factor $1/(sH)$ cannot be discarded when comparing a squared real wave with absorption.

## Laplace density lower bound

Write $n=\nu H$, where the integer $n$ is chosen later. For $\nu,\zeta$ in fixed positive compact intervals, the positive integral representation

$$
I_n(z)=\frac{(z/2)^n}{\sqrt\pi\,\Gamma(n+1/2)}
\int_{-1}^1e^{zt}(1-t^2)^{n-1/2}dt
$$

gives a uniform lower estimate

$$
I_n(d\zeta H)\ge C H^{-1/2}
\exp\{H\mathcal D(\nu,d\zeta)\},
$$

where

$$
\mathcal D(\nu,z)=\sqrt{\nu^2+z^2}
+\nu\log\frac{z}{\nu+\sqrt{\nu^2+z^2}}.
$$

The integral representation is [DLMF equation 10.32.2](https://dlmf.nist.gov/10.32.E2). The lower estimate follows directly: the exponent $d\zeta t+\nu\log(1-t^2)$ has its unique maximum at

$$
t_* =\frac{\sqrt{\nu^2+d^2\zeta^2}-\nu}{d\zeta}.
$$

This point stays uniformly away from the integration endpoints on the stated parameter compact sets. Restrict the integral to a neighborhood of width $H^{-1/2}$ and apply Stirling's bounds to $\Gamma(n+1/2)$. The variation of the exponent on that neighborhood is bounded after multiplication by $H$, giving the displayed prefactor and exponential. No cancellation or oscillatory saddle is used.

Combining the Laplace density and angular factor, the exponent in $J_\ell$ is

$$
\Phi_{\nu,\lambda}(\zeta)
=-c\zeta+\mathcal D(\nu,d\zeta)-\frac{\lambda^2}{\zeta}.
$$

Its derivative is

$$
\Phi'=-c+\sqrt{d^2+(\nu/\zeta)^2}+\frac{\lambda^2}{\zeta^2},
$$

which decreases strictly from $+\infty$ to $-c+d<0$. Hence it has a unique maximum $\zeta_*$. Uniformly for $\nu$ in a positive compact interval and $\lambda\in[0,K]$, this maximum lies in a fixed positive compact interval of $\zeta$.

Integrate over $v=H\zeta_*+O(\sqrt H)$. Stationarity and a uniform second-derivative bound show that $H\Phi$ changes by at most a constant there. The $H^{-1/2}$ prefactor of $I_n$ cancels the $\sqrt H$ integration width, while the angular factor supplies $1/(sH)$. Thus

$$
J_\ell(n;s)\ge\frac{C_K}{sH}
\exp\{H\Psi_\nu(\lambda)\},
\qquad
\Psi_\nu(\lambda)=\max_{\zeta>0}\Phi_{\nu,\lambda}(\zeta).
$$

## The transfer dual

Set $\tau=\lambda^2/\zeta_*^2$. The stationary equation gives

$$
0\le\tau<R_1,\qquad
\zeta_* =\frac\nu{D(\tau)},\qquad
\lambda=\frac{\nu\sqrt\tau}{D(\tau)}.
$$

For $\lambda=0$, these formulas mean $\tau=0$ and $\zeta_*=\nu/D(0)$. Substitution in the exponent gives the exact identity

$$
\boxed{
\Psi_\nu(\lambda)
=\inf_{0\le\tau<R_1}
\{\nu\log r(\tau)-2\lambda\sqrt\tau\}.
}
$$

Indeed the derivative of the expression in braces is $\nu/D(\tau)-\lambda/\sqrt\tau$, with the same unique minimizing point. At that point, $\mathcal D=\zeta_*(c-\tau)+\nu\log r(\tau)$ and the two remaining terms each contribute $-\lambda\sqrt\tau$.

## Selecting a degree beyond the cutoff

The coefficient formula from the conformal filter and the positive floor on $I$ imply

$$
b_n(s)\ge C s^{a_f}H^m r(b)^{-n},\qquad n\ge1.
$$

This uses $(r(x)^{-n}-r(x)^n)/(r(x)^{-1}-r(x))$ and the bounds $r(x)\le r(b)<1$ on $I$. Keeping one degree $n$ above the truncation gives a lower exponent

$$
a_f-1+\Psi_\nu(\lambda)-\nu\log r(b).
$$

Optimizing over $\nu\ge\kappa$ is essential. The derivative of the last two terms with respect to $\nu$ is $\log[r(\tau_*(\nu,\lambda))/r(b)]$. Since $\tau_*$ decreases with $\nu$, the maximum occurs at

$$
\nu_*(\lambda)=
\max\left\{\kappa,\frac{\lambda D(b)}{\sqrt b}\right\}.
$$

If $\lambda\le\kappa\sqrt b/D(b)$, use the first surviving degree and its saddle has $\tau_*\le b$. Above that spin, use a higher surviving degree with saddle exactly at $\tau_*=b$. The resulting exponent is

$$
\sup_{\nu\ge\kappa}
\{\Psi_\nu(\lambda)-\nu\log r(b)\}
=\inf_{0\le\tau\le b}
\left\{\kappa\log\frac{r(\tau)}{r(b)}-2\lambda\sqrt\tau\right\}.
$$

In the second regime this equals $-2\lambda\sqrt b$, recovering the light-cut exponential rate without subtracting a potentially comparable heavy term.

Choose an integer degree $n$ within a fixed distance of $\nu_*(\lambda)H$ and above every degree participating in the truncation interpolation. Because $N(s)=\kappa H+O(1)$, this is always possible with $n/H=\nu_*+O(H^{-1})$. On $0\le\lambda\le K$, the selected $\nu_*$ lies in a positive compact interval, and the derivative of the exponent with respect to $\nu$ is bounded. Rounding therefore changes the exponential only by a fixed multiplicative factor. The chosen term appears in both adjacent tails, so convex interpolation causes no loss of positivity or rate.

Finally the problem's normalization gives, for even $\ell$,

$$
\operatorname{Im}a_\ell[\mathcal A](s)
=\sqrt{\frac{s-4}{s}}\sum_{n>N(s)}b_n(s)J_\ell(n;s).
$$

Combining the preceding estimates proves the statement.

## Conditional comparison with a sharp real upper bound

Suppose a separate argument supplies, uniformly on $0\le\lambda\le K$,

$$
|a_\ell[\mathcal A](s)|
\le C H^M s^{\mathcal U_T(\lambda)-1},\qquad
\mathcal U_T(\lambda)=q+
\inf_{0\le\tau\le T}
\left\{\kappa\log\frac{r(\tau)}{r(0)}-2\lambda\sqrt\tau\right\},
$$

where $b/4<T<4$. No contour approaching the first light threshold is needed; for $b$ near 4 one can choose $T=2$.

Then the exponent of the squared-wave to absorption ratio is

$$
\mathcal G(\lambda)=2\mathcal U_T(\lambda)-\mathcal L_b(\lambda)-1.
$$

Before the upper minimizer reaches $T$, both minimizers coincide and $\mathcal G'=-2\sqrt{\tau_*}\le0$. After that point, $\mathcal G'=-4\sqrt T+2\sqrt{\tau_*}\le-4\sqrt T+2\sqrt b<0$. The same conclusion holds after the lower minimizer reaches $b$. Therefore

$$
\mathcal G(\lambda)\le\mathcal G(0)
=2q-a_f-1+\kappa\log\frac{r(b)}{r(0)}.
$$

The already identified floor condition $a_f-\kappa\log(r(b)/r(0))>2q-1$ makes this uniformly negative. Any fixed logarithmic prefactor is then harmless. Thus the lower-side problem and the scalar rate comparison are closed on every fixed rescaled-spin compact set. The matching upper estimate, including the real crossing contributions and the moving spectral edge, remains a separate requirement; it is not assumed to follow from an ellipse supremum bound.
