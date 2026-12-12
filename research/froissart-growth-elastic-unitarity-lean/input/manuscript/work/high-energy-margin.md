# High energy unitarity margin for the filtered correction

Date: 2026-11-15. Status: conditional low-spin and far-tail margin bounds, together with exact coefficient estimates. The intermediate spin range remains unresolved. These results apply to the proposed construction, not to an established amplitude in the target class, and await separate independent review.

Continuation: [the integrated upper bound](intermediate-spin-upper.md) and [the uniform lower bound](intermediate-spin-lower.md) close the intermediate rate gap. Their application to the coupled fixed point, including the finite-energy bridge, is in [the assembled existence proof](../output/existence-proof.md). The derivations in this note remain the low-spin and far-tail components of that proof.

The reconstruction is [the six-term twice-subtracted amplitude](filtered-reconstruction.md), with filtered rows $E_y$, positive extended light density, and signed compensator on $[R_1,R_2]$. The phase mechanism is [the positive-buffer construction](elastic-phase.md). Write

$$
\delta=s-4,\qquad v(s)=\sqrt{\frac{s-4}{s}},\qquad
\Pi_\ell f=\frac12\int_{-1}^1f\!\left(\frac\delta2(z-1)\right)P_\ell(z)dz.
$$

For high $s$, the correction has absorptive row $E_s(t)+E_s(u)$. Thus, for even $\ell$,

$$
\operatorname{Im}a_\ell[\mathcal A](s)=v(s)e_\ell(s;s),
\qquad e_\ell(y;s):=\Pi_\ell E_y\ge0.
$$

The existing reconstruction estimate gives $\sup_\ell|a_\ell[\mathcal A](s)|\le Cs^{q-1}$, with $q<1$. By itself this absolute estimate does not give a quadratic margin.

## Why an upper norm and a positive buffer do not suffice

There is a counterexample within the stated reconstruction family. Choose a smooth positive light profile

$$
\sigma_y(x)=\chi(y)y^{-1}(x-x_{\min}(y))_+^2\zeta(x),
\qquad x_{\min}(y)=4+\frac{64}{y-16},
$$

where $\chi$ is a smooth lower energy cutoff and $\zeta$ vanishes at the auxiliary upper endpoint. Apply the prescribed positive extension, homogeneous buffer, and matched filter with $N(y)\sim\kappa\log y$. This keeps the correct moving crossed-elastic onset and a positive $1/y$ floor on each fixed light interval above 4. It has no energy holes.

Put $d_*=p(4)-q>0$. The deweighted core and buffer satisfy a bound $Cy^{-1-p(4)}\log y$ in the required Hölder norm, so

$$
G(y):=\int_{-\infty}^0E_y(t)dt\le Cy^{-1-d_*}\log y,
\qquad
\operatorname{Im}a_0(s)\le Cs^{-2-d_*}\log s.
$$

The paired real kernels instead give

$$
\operatorname{Re}a_0(s)\sim-\frac{C_0}{s},\qquad
C_0=\frac1\pi\int_S^\infty dy\int_{-\infty}^0dt\,
E_y(t)\left[\frac2y+\frac{4-t}{y^2}\right]>0.
$$

To obtain this limit, use

$$
K_2(y;s)+K_2(y;u)
=-\frac2y-\frac{4-t}{y^2}+\frac1{y-s}+\frac1{y-u}.
$$

The positive row moment is integrable. The integrated Cauchy terms tend to zero, by splitting the energy integral near and away from $y=s$ and using the stated Hölder and decay bounds. The angular interval tends to $(-\infty,0]$ under dominated convergence. The remaining term containing $E_y(s)$ is smaller when the baseline degree is at least two. Angular reflection supplies the second identical direct term and the stated normalization.

Consequently $|a_0|^2/\operatorname{Im}a_0\gtrsim s^{d_*}/\log s\to\infty$. This disproves a self-margin theorem based only on upper size estimates, positivity, buffer, and singularity location. It does not disprove a margin for the actual nonlinear fixed point or for the sum with the Froissart seed. A stronger lower profile forced by the seed is essential to the following argument.

## A lower profile forced by the seed

Suppose the reconstructed elastic-bank input is in the first quadrant at every transfer and its real part is at least $\varepsilon B_t(x,y)$ at all sufficiently large transfers, where the delayed seed is real and nonnegative on this strip. For two such large input transfers,

$$
\operatorname{Re}\bigl(F_x(y_1)\overline{F_x(y_2)}\bigr)
\ge\varepsilon^2B_t(x,y_1)B_t(x,y_2).
$$

On any fixed interval $I=[a,b]\Subset(4,16)$, the seed's nonnegative absorptive partial waves and analyticity past transfer 16 give $B_t(x,y)\ge B_t(0,y)\ge cy\log^2y$ at sufficiently large $y$: the continued Legendre polynomials satisfy $P_\ell(1+2x/(y-4))\ge1$. Restrict the kernel to the product region in [the classical note](classical-construction.md#growth-generated-by-the-mandelstam-map), where both input transfers tend to infinity. The phase condition makes the omitted contributions nonnegative. This gives a lower bound of order $s\log^5s$, and in particular

$$
\sigma_s(x)\ge c\varepsilon^2s^{a_*},\qquad x\in I,
\qquad a_*=1,
$$

after weakening its additional logarithmic factor. A larger exponent $a_*>1$ could be used if a uniform nonphysical seed lower bound is separately extracted, but it is unnecessary here. This lower bound is conditional on the full phase and reconstruction hypotheses. It is stronger than the weak $1/s$ floor in the counterexample.

Let $r_0=r(0)$ and $r_b=r(b)$ in the conformal filter. Its positive series is $E_s(t)=\sum_{n>N(s)}b_n(s)r(t)^n$. The exact coefficient formula and the preceding strip lower bound give

$$
b_{N+1}(s)r_0^{N+1}\ge cs^{q_f},\qquad
q_f=a_*-\kappa\log\frac{r_b}{r_0},
\qquad N(s)=\kappa\log s+O(1).
$$

Fixed baseline shifts change only the constant. Smooth convex interpolation of adjacent degrees has the same lower exponent. The useful parameter inequality is

$$
q_f>2q-1.
$$

For the candidate heavy interval $[18.5,20]$, $q=0.98$, and $\kappa=0.1$, the limiting conservative value as $b\downarrow4$ with $a_*=1$ is $q_f\simeq0.976684$, while $2q-1=0.96$. Thus a small fixed interval above 4 retains a strict gap. The corresponding matched upper values are $p(4)\simeq1.003316$ and global heavy power $P_0\simeq1.373796<2$.

## Margin in a growing low-spin range

Define

$$
J_\ell(n;s)=\Pi_\ell[r(t)^n],\qquad
A_n=\int_{-\infty}^0r(t)^n dt
=\frac d2\left[\frac{r_0^{n-1}}{n-1}-\frac{r_0^{n+1}}{n+1}\right],\quad n>1.
$$

For $n\to\infty$, $A_n\asymp r_0^n/n$. Also

$$
\int_{-\infty}^0|t|r(t)^n dt\le\frac Cn A_n.
$$

For example, change variables from $t$ to $r$. Near $r=r_0$, $|t|\le C(r_0-r)$, yielding an extra factor $1/n$ in the elementary power integral. The remaining interval $r\le r_0/2$ is exponentially smaller; $n>2$ makes its first transfer moment finite.

The elementary bound $P_\ell(z)\ge1-\ell(\ell+1)(1-z)/2$ on $[-1,1]$ now gives

$$
J_\ell(n;s)\ge\frac{A_n}{s-4}
\left[1-\frac{C(1+\ell(\ell+1))}{n(s-4)}\right].
$$

The omitted part $t<4-s$ is bounded by the same first moment. Hence there is a fixed $c_0>0$ such that

$$
J_\ell(n;s)\ge\frac{A_n}{2(s-4)}
\qquad\text{if}\qquad \ell^2\le c_0(s-4)n
$$

for sufficiently large $s,n$. Taking the first positive term of the filtered series, with $n=N(s)+1\asymp\log s$, proves

$$
\operatorname{Im}a_\ell[\mathcal A](s)
\ge c\frac{s^{q_f-1}}{\log s},
\qquad \ell\le c_1\sqrt{s\log s},\quad\ell\text{ even}.
$$

Combining with the absolute upper bound yields

$$
\boxed{
\frac{|a_\ell[\mathcal A](s)|^2}
{\operatorname{Im}a_\ell[\mathcal A](s)}
\le C s^{2q-q_f-1}\log s\longrightarrow0
}
$$

uniformly in this growing low-spin range when $q_f>2q-1$. Compact spectral and single-spectral real corrections can be included if they obey the same absolute upper bound and introduce no negative high-energy absorption.

## Margin in the far-spin tail

Assume the same fixed strip lower bound, with $b<16$, and a heavy compensator of total variation at most $Cs^P$ supported on $[R_1,R_2]$, where $R_1>b$. Assume the full correction has the global polynomial bound with exponent $P$; this is supplied conditionally by the reconstruction. Put

$$
\alpha_x(s)=\operatorname{arccosh}\left(1+\frac{2x}{s-4}\right).
$$

The exact absorptive Froissart–Gribov integral contains the light and heavy spectral terms. At $\ell\ge K\sqrt s\log s$, the positive light term is at least $cs^{a_*-1}Q_\ell(\cosh\alpha_b)$, while the absolute heavy term is at most $Cs^{P-1}Q_\ell(\cosh\alpha_{R_1})$. In this regime, the positive integral representation of $Q_\ell$ gives

$$
\frac{Q_\ell(\cosh\alpha_{R_1})}
{Q_\ell(\cosh\alpha_b)}
\le C e^{-\ell(\alpha_{R_1}-\alpha_b)}.
$$

One may derive this from $Q_\ell(\cosh\alpha)\asymp e^{-(\ell+1)\alpha}/\sqrt{\ell\alpha}$, uniformly for bounded small $\alpha$ and $\ell\alpha\ge1$, by splitting its integral into a neighborhood of its minimum and its exponentially smaller complement. Since $\sqrt s(\alpha_{R_1}-\alpha_b)\to2(\sqrt{R_1}-\sqrt b)>0$, a sufficiently large fixed $K$ makes the heavy term less than half the light term. Other positive light and buffer contributions only help. Consequently

$$
\operatorname{Im}a_\ell[\mathcal A](s)
\ge c s^{a_*-1}(\ell+1)^{-1/2}e^{-\ell\alpha_b}.
$$

Choose $\tau$ with $b/4<\tau<4$. The full amplitude is angularly holomorphic on the ellipse with right transfer endpoint $\tau$. Its global polynomial bound and Chebyshev approximation give the conservative estimate

$$
|a_\ell[\mathcal A](s)|\le Cs^{P+1/2}e^{-\ell\alpha_\tau}.
$$

The factor $s^{1/2}$ bounds $(1-e^{-\alpha_\tau})^{-1}$. Since

$$
\sqrt s(2\alpha_\tau-\alpha_b)
\longrightarrow4\sqrt\tau-2\sqrt b>0,
$$

there is a fixed $d_0>0$ such that

$$
\frac{|a_\ell|^2}{\operatorname{Im}a_\ell}
\le C s^{2P+2-a_*}\sqrt{\ell+1}
e^{-d_0\ell/\sqrt s}
\le C s^{2P+9/4-a_*}e^{-d_0\ell/(2\sqrt s)}.
$$

Increasing $K$ therefore makes this ratio tend to zero uniformly for $\ell\ge K\sqrt s\log s$. This estimate uses a fixed positive light interval; it does not confuse the actual crossed elastic onset, $4+64/(s-16)$, with the direct curve $16s/(s-4)$. The moving onset tends to 4, and the nonlinear seed floor eventually covers every chosen fixed interval above 4.

## Exact coefficient comparison for the remaining range

The following estimates are available for refining the intermediate-spin argument. The positive Laplace representation is

$$
r(t)^n=\int_0^\infty g_n(v)e^{tv}dv,
\qquad g_n(v)=n e^{-cv}\frac{I_n(dv)}v.
$$

For every $n\ge2$, $s>4$, and $\ell\ge0$,

$$
\frac{A_{n+1}}{A_n}\le
\frac{J_\ell(n+1;s)}{J_\ell(n;s)}\le\frac{n+1}{n},
\qquad
\frac{A_{n+1}}{A_n}\ge\frac{r_0(1-r_0^2)}2=:c_r>0.
$$

For the lower bound, use the measure $g_n(v)dv/v$ and the angular tilt $v e^{-k}i_\ell(k)$, with $k=(s-4)v/2$. Both the tilt and the likelihood ratio $g_{n+1}/g_n$ increase with $v$. The former follows from

$$
k e^{-k}i_\ell(k)=\frac1{2\ell!}
\int_0^{2k}e^{-u}u^\ell\left(1-\frac u{2k}\right)^\ell du.
$$

For the latter, $I_{n+1}(z)/I_n(z)$ is the mean of $t\in[-1,1]$ under the positive tilted density proportional to $e^{zt}(1-t^2)^{n-1/2}$; its derivative is the variance. This ratio is also less than one. The covariance inequality for two increasing functions gives the displayed bounds. The formula for $A_n$ gives the last uniform constant.

The Taylor coefficients of a nonnegative light input satisfy $b_{n+1}\ge r(L)^{-1}b_n$. Thus adjacent truncations obey, at every spin,

$$
\frac{c_r}{r(L)}e_{\ell,N}\le e_{\ell,N+1}\le e_{\ell,N}.
$$

One additional degree never removes an arbitrarily large fraction of an individual absorptive wave. This also controls smooth interpolation between adjacent degrees.

There is a useful crossed-kernel bound. Since $I_n'(z)\ge nI_n(z)/z$, the logarithmic derivative of $g_n$ is at least $-c$. Therefore, for $y>c$,

$$
g_n*e^{-y\cdot}\le\frac{g_n}{y-c}.
$$

Positive angular projection and absolute values of the Legendre product coefficients imply

$$
\left|\Pi_\ell\frac{r(t)^n}{y-u}\right|
\le\Pi_\ell\frac{r(t)^n}{y-t}
\le\frac{J_\ell(n;s)}{y-c}.
$$

Also $(4-t)r^n=(4-c)r^n+(d/2)(r^{n+1}+r^{n-1})$, so the adjacent-degree inequalities give $|\Pi_\ell[(4-t)E_y]|\le C e_\ell(y;s)$ when the baseline degree is at least two. Combining the resolvent bound with $K_1(y;u)=u/[y(y-u)]$ yields

$$
|\Pi_\ell[E_y K_1(y;u)]|
\le C\frac{s}{y(y+s)}e_\ell(y;s),\qquad y\ge S>c.
$$

Thus the directly paired crossed kernels and the residual subtraction can be controlled by scalar energy integrals of positive row coefficients, without an extra power of $s$ from multiplication by transfer.

Near the energy pole, a relative profile modulus would imply

$$
|e_\ell(y;s)-e_\ell(s;s)|
\le C|\log(y/s)|^\mu e_\ell(s;s),\qquad s/2\le y\le2s.
$$

Subtracting the pole value then bounds the local principal value by $C e_\ell(s;s)$. Positivity and the adjacent-degree lemma prove this implication when the deweighted light profiles satisfy pointwise relative comparison and relative Hölder control. The current absolute Hölder norm does not imply that hypothesis: the actual light support moves with energy. A global linear sector bound is also stronger than necessary and is generally incompatible with the different nearest cuts of real and absorptive tails.

## Remaining intermediate-spin problem

Under the stated nonlinear seed-floor and reconstruction hypotheses, the quadratic margin is now controlled for

$$
\ell\le c_1\sqrt{s\log s}
\quad\text{and}\quad
\ell\ge K\sqrt s\log s.
$$

The interval between these scales remains open. An optimized complex-transfer contour estimate may bridge it: the matched exponent $p(t)=q+\kappa\log(r(t)/r_0)$ suggests a Gaussian coefficient bound at moderate spin, matching the positive Laplace lower profile of $r(t)^{N+1}$. Its transfer-integrated normalization must retain the factor $1/s$; a coarse supremum estimate on an ellipse loses too much. The exact degree and crossed-kernel estimates above provide another way to control local energy contributions, while the moving-support and far-energy terms still need a uniform comparison. No full all-spin high-energy unitarity theorem is asserted here.
