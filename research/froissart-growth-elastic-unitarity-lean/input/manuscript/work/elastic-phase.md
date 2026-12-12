# Elastic phase cone and a positive spectral buffer

Date: 2026-11-15. Status: a constructive phase mechanism for the filtered elastic row, conditional on the stated reconstruction and finite-energy positivity. This note supplies a way to keep the elastic Mandelstam map nonnegative without requiring its two bank values to remain real. It does not prove the full existence proposition. The derivation has not received a separate independent review.

Related component estimates are now explicit in [filtered-reconstruction.md](filtered-reconstruction.md), [weighted-regularity.md](weighted-regularity.md), and [seed-finite-energy.md](seed-finite-energy.md). They do not by themselves prove invariance of the full coupled cone or the quadratic inelastic inequalities.

Coupling clarification: the profile-norm buffer below is Lipschitz for a single row. Its norm-composition need not be Lipschitz in the full mixed energy Hölder space. The actual [coupled map](coupled-map.md) uses a fixed buffer sized for the entire small ball, avoiding that issue. The rowwise phase estimates remain valid.

The entry, authoritative problem, current status, [full-kernel norm](full-kernel-norm.md), and [conformal spectral filter](conformal-spectral-filter.md) were read. The kernel is the one in [Kupsch equations `el-4`–`el-6`](../input/arxiv-0801.4871v3/source/main.tex).

## Phase condition for the quadratic map

At fixed elastic $x$, let

$$
F_x(v)=A_t(x+i0,v),\qquad
\overline{F_x(v)}=A_t(x-i0,v).
$$

Symmetry and reality of the Mandelstam kernel give

$$
Q_x[F_x,\overline F_x](t)
=\int K_x(t;v_1,v_2)
\operatorname{Re}\!\left(F_x(v_1)\overline{F_x(v_2)}\right)dv_1dv_2.
$$

If, for each fixed $x$, all nonzero $F_x(v)$ have arguments in an interval of width $\theta<\pi/2$, then

$$
\boxed{
Q_x[F_x,\overline F_x](t)
\ge\cos\theta\,Q_x[|F_x|,|F_x|](t)\ge0.
}
$$

The interval's center may depend on $x$; only the variation with transfer $v$ matters. A common first-quadrant cone for all $x$ is a sufficient, stronger design condition. Size estimates for arbitrary complex inputs from the full-kernel note remain valid on this cone.

Positivity of the kernel alone is insufficient. In the exact rapidity coordinate, its support is $r_1+r_2<R$. Choose smooth positive bumps in disjoint intervals $I_1,I_2$ such that

$$
2I_1<R,\qquad I_1+I_2<R,\qquad 2I_2>R.
$$

Such intervals exist above the input threshold $r_0$ when $R$ is sufficiently large. For input $F=\phi_1-M\phi_2$, the quadratic form is

$$
Q(F,\overline F)=a-2Mb,
\qquad a>0,\quad b>0,
$$

because the second bump's self-pairing is outside the support. It is negative for large $M$. Scaling both bumps makes their weighted size arbitrarily small without changing this sign. This is a counterexample in the kernel's function space, not an analytic scattering amplitude. It explains why a phase restriction or a different positivity argument is needed in addition to a contraction norm.

## Filter boundary in a Cauchy coordinate

Use the filter's heavy interval $[R_1,R_2]$, midpoint $c$, half-width $d$, and real conformal coordinate

$$
r(x)=\exp\!\left[-\operatorname{arcosh}\frac{c-x}{d}\right]
\qquad(x<R_1).
$$

Allow the positive light profile to extend to $L$ with

$$
16<L<R_1.
$$

The extension above 16 is freely chosen multiparticle spectral input; it need not satisfy the elastic equation there. Write

$$
a=r(4),\quad z_{16}=r(16),\quad b=r(L),\quad r_0=r(0),
$$

and consider a matched row

$$
\sigma_y(x)=y^q\left(\frac{r(x)}{r_0}\right)^N f_y(x),
\qquad f_y\ge0.
$$

The exact remainder formula in the filter note becomes particularly simple under $v=r(x)$, because

$$
\frac{dx}{dv}=\frac d2\frac{1-v^2}{v^2}.
$$

Set $\phi_y(v)=d f_y(x(v))/(2v)$. For $z=r(x)$ on the upper elastic bank,

$$
E_{y,N}(x+i0)
=\frac{2y^qz^{N+1}}{\pi d r_0^N}
\left[H_N\phi_y(z)+i\pi\phi_y(z)\right],
$$

where

$$
H_N\phi(z)
=\operatorname{PV}\int_a^b\frac{\phi(v)}{v-z}\,dv
-\int_a^b\frac{\phi(v)v^{2N+1}}{1-zv}\,dv.
$$

The prefactor is positive. The second integral has a smooth real kernel on this compact interval, uniformly in the nonnegative integer $N$. In particular, the increasing filter degree does not itself rotate the phase after the matched power has been factored out.

The imaginary part reproduces the prescribed density exactly: the displayed prefactor times $\pi\phi_y(z)$ is $\sigma_y(x)$. A buffer outside $x\le16$ therefore changes the real part on the elastic interval without altering its specified double discontinuity.

## Uniform Hilbert estimate

Fix $0<\mu<1$. Extend a nonnegative profile on $[a,z_{16}]$, vanishing at $a$, to a nonnegative $C^\mu$ function on $[a,b]$ which vanishes near $b$. For example, continue its endpoint value beyond $z_{16}$ and multiply by a fixed smooth cutoff. This extension has a bounded $C^\mu$ operator norm and preserves the original profile. Extending continuously across $z_{16}$ is essential; abruptly setting a nonzero endpoint value to zero would introduce a logarithmic singularity.

For the zero extension to the real line, the Cauchy principal value can be written using symmetric differences. Its local part is bounded by

$$
\int_0^{b-a}\frac{|\phi(z+h)-\phi(z-h)|}{h}\,dh
\le \frac{2[\phi]_{C^\mu}}\mu(b-a)^\mu.
$$

The remaining part has a nonsingular kernel and is bounded by the supremum norm. The second term in $H_N$ is bounded uniformly using $1-zv\ge1-b^2$ and $v^{2N+1}\le b$. Consequently

$$
\sup_{N\ge0}\sup_{a\le z\le z_{16}}
|H_N\phi(z)|\le C_H\|\phi\|_{C^\mu}.
$$

The constants depend on the fixed intervals and on $\mu$, not on energy or degree. The same argument gives a Lipschitz bound for differences of profiles. This estimate controls the deweighted row; a separate estimate is still needed to show that nonlinear iteration preserves its $C^\mu$ norm.

## Positive buffer construction

Choose a fixed nonzero smooth bump $\psi\ge0$ supported in a compact subinterval of $(z_{16},b)$. For $z\le z_{16}$ and every $N\ge0$,

$$
\frac1{v-z}-\frac{v^{2N+1}}{1-zv}
\ge\frac1{v-z}-\frac v{1-zv}
=\frac{1-v^2}{(v-z)(1-zv)}>0.
$$

The last expression has a strictly positive lower bound on the separated compact supports. Hence

$$
H_N\psi(z)\ge m_*>0
\qquad(a\le z\le z_{16},\quad N\ge0).
$$

Let $\phi^{\rm ext}$ be the positive extension of the prescribed core profile. Add

$$
\widetilde\phi=\phi^{\rm ext}+\lambda\psi,
\qquad
\lambda=\frac{C_H C_E+D\pi}{m_*}\,\|\phi\|_{C^\mu([a,z_{16}])},
$$

where $C_E$ bounds the extension norm and $D>0$ is fixed. The buffer vanishes on the elastic core. The Hilbert estimate and the positive buffer kernel give

$$
H_N\widetilde\phi(z)\ge D\pi\|\phi\|_{C^\mu}
\ge D\pi\phi(z)\ge0.
$$

Thus the filtered upper bank satisfies

$$
\boxed{
\operatorname{Re}E_{y,N}(x+i0)
\ge D\operatorname{Im}E_{y,N}(x+i0)\ge0,
\qquad 4\le x\le16.
}
$$

All nonzero values lie in the sector $0\le\arg E\le\arctan(D^{-1})<\pi/2$, uniformly in $y$, $N$, and $x$. Choosing larger fixed $D$ narrows this sector. The extension-plus-buffer operation is positively homogeneous and Lipschitz, since the Hölder norm itself is Lipschitz as a scalar function of the profile. It adds only a constant factor to the matched norm and keeps the finite polynomial amplification cost of the filter.

The buffer also retains the filter's all-spin absorptive positivity: the extended light density is still nonnegative, so the filtered physical row remains a positive series in powers of the positive Stieltjes coordinate $r(t)$. Convex interpolation between adjacent truncation degrees preserves both this sign property and the bank cone.

If a positive profile instead ends exactly at 16, its real Cauchy part is negative near its upper endpoint, even when the profile vanishes there. This prevents a uniform first-quadrant argument of the displayed form. It does not by itself exclude a phase interval centered elsewhere for each $x$, or prove that the quadratic map is negative.

## Seed and reflected contribution

For the [delayed seed](delayed-seed.md), choose the start of the eventual positivity range to be $Y$. At $y\ge Y$, its nonnegative absorptive Legendre coefficients and transfer analyticity past $16$ imply

$$
B_t(x,y)\ge0\qquad(4\le x\le16).
$$

Indeed the Legendre series converges there and every $P_\ell(1+2x/(y-4))$ is positive. The seed has no $x$ discontinuity below $T>16$, so these values are real. The reflected filtered term $E_{y,N}(4-y-x)$ is also nonnegative and real, because its argument is negative. Adding either term preserves the narrow sector.

The seed can also be made nonnegative at all finite transfers before $Y$ without changing its asymptotic construction. For $v<T$ its $v$ discontinuity vanishes. On the compact rectangle $T<v\le Y$, $4\le x\le16$, the explicit background obeys

$$
G_t(x,v)=\operatorname{Im}f(v)\,[f(x)+f(4-x-v)]>0.
$$

The remaining seed discontinuity is $O(\sqrt{v-T})$ at $v=T$, uniformly in $x$, and is continuous elsewhere on this rectangle. Its ratio to $G_t$ is therefore bounded. Increasing the already present positive coefficient of $G$ makes $B_t(x,v)\ge0$ throughout this finite rectangle. The high-energy sector estimate and the positive Froissart coefficient survive. This ensures that the initial real seed gives a nonnegative first quadratic image. It does not control later nonlinear finite-energy corrections.

For a completed amplitude, the large-transfer cone follows if its absorptive row is precisely the sum of the seed, the buffered direct filter, and the reflected filter, with no uncontrolled angular subtraction polynomial. A nonnegative real constant subtraction contribution would also preserve the cone. Establishing this row identity is part of the separate reconstruction and low-wave problem.

## Separating the finite-transfer problem

The support geometry permits a useful choice of intervals. Choose a smooth extension cutoff $L$ with $16<L<20$ and put

$$
Y=\frac{16L}{L-4}>L.
$$

The entire elastic kernel output for $x\le L$ starts at transfer at least $Y$. Place the heavy interval so that

$$
L<R_1<R_2<Y.
$$

For example $L=18$, $[R_1,R_2]=[18.5,20]$, and $Y=144/7$ satisfy these inequalities. The positive buffer lies between 16 and $L$. Every generated row can then be filtered from its onset, while the transposed heavy rectangle remains disjoint from the high-energy rows. If the elastic equation is imposed only through 16 and the extension is added afterward, its actual onset can be higher; the displayed $Y$ is a conservative support choice.

The delayed seed can use $T=17$ and start its eventual sector at this $Y$: the direct angular-cone proof needs a positive $h_*<\log(Y-T-2)$, and here one may take $h_*=1/4$. The other estimates in the seed note hold after enlarging constants on a fixed finite initial interval. Thus no unbounded intermediate-transfer interval is forced between the seed's positivity range and the filtered rows.

For $4<v<Y$, this spectral arrangement has no double discontinuity with both variables in the low interval; the seed's transfer cut is also above 16. Its absorptive amplitude at energy $v$ is therefore real and analytic in transfer through $x\le16$. If the physical absorptive partial waves are nonnegative at these finite energies, their convergent Legendre continuation gives

$$
A_t(x,v)\ge0\qquad(4\le x\le16,\quad4<v<Y).
$$

Such low-transfer values join the high-transfer narrow sector without widening it. Under these reconstruction and finite-energy hypotheses, the boxed phase lemma therefore makes the full elastic quadratic image nonnegative at every transfer, uniformly down to the elastic threshold. The full-kernel bound supplies its size control separately.

A concrete remaining strategy is to extend the exact elastic equations through the seed threshold $T=17$ and then turn off their imposed spectral contribution smoothly before $L=18$. This is allowed by the target, which does not require strictly positive production immediately above 16. The buffer construction then uses core endpoint 17 and buffer support in $(17,18)$ without changing its proof. Away from $s=17$, on a compact interval up to $Y$, the negative correction's absorptive angular singularities can lie beyond the seed threshold: the elastic contribution begins at $16s/(s-4)$, whose minimum on this interval is still greater than 17, and the heavy compensator's opposite variable begins at $Y$. An ellipse-gap estimate can therefore compare those negative absorptive tails with the seed background. It must be applied to the absorptive defect and the square of a light real tail, not to the absolute size of that real tail. Matching the cutoff defect to the seed's $\sqrt{s-17}$ onset, and proving the low-spin inequalities, remain necessary; neither is established by the phase argument here.

## Remaining requirement

The positive buffer closes a specific phase design problem: a nonnegative Hölder core profile can be reconstructed rowwise into a uniformly narrow elastic-bank sector, while preserving its core density and physical absorptive positivity. It is not a proof that the full amplitude iteration stays in this cone. The remaining requirements are the actual crossing reconstruction and its subtraction row, a uniform deweighted Hölder estimate after the quadratic map, and physical absorptive positivity on the finite interval below $Y$. Full inequalities also require the real partial waves, beyond the sign information used here.

No positivity condition has been added to the research proposition. Positivity of the light core and the phase cone are sufficient conditions for this particular constructive route; the heavy compensator remains signed.
