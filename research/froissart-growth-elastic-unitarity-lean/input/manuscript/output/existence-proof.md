# Existence of a Froissart growing exactly elastic amplitude

**Conclusion: affirmative for the specified class $\mathcal A_K$, pending independent review.** The construction below combines the explicit seed, filtered spectral reconstruction, coupled elastic map, and uniform partial-wave estimates developed in this research unit. The proof is analytical; no finite-grid calculation is used to replace an all-energy or all-spin condition.

The authoritative statement is [Physics Atlas #61 as supplied](../input/61-froissart-growth-elastic-unitarity.md). The detailed component derivations are linked where used. They have not received a separate independent review, and no claim of a full multiparticle S-matrix or local-QFT reconstruction is made.

## Theorem

There exists a nonzero identical-scalar amplitude $A\in\mathcal A_K$ for which

$$
\lim_{s\to\infty}\frac{\sigma_A(s)}{(\log s)^2}=c_A,
\qquad 0<c_A<\infty.
$$

In particular the proposition's strictly positive liminf and finite limsup hold. The construction may be chosen with a global polynomial exponent $n=3/2$ and a positive local bank Hölder exponent below $1/4$.

It is exactly elastic through $s=17$. This satisfies the required elastic identity below 16 and the non-strict inelastic inequalities between 16 and 17. The formal class does not require a strictly positive production probability immediately above 16.

## Fixed construction data

Choose

$$
T=17,\quad H=17.5,\quad L=18,\quad
[R_1,R_2]=[18.5,20],\quad Y=\frac{144}{7},
$$

and let $S_c$ lie strictly between $Y$ and $Y_H=560/27$. Smooth energy cutoffs vanish below $S_c$ and equal one above $Y_H$. The auxiliary elastic source on $4\le x\le H$ has Landau support $y\ge16x/(x-4)\ge Y_H$, so these cutoffs do not remove any of its required values.

For the heavy-interval conformal coordinate put

$$
c=19.25,\quad d=0.75,\quad
r(t)=\exp\!\left[-\operatorname{arcosh}\frac{c-t}{d}\right],\quad r_0=r(0),
$$

using its analytic continuation off $[R_1,R_2]$. Set

$$
q_0=0.98,\qquad \kappa=0.1,\qquad
p(x)=q_0+\kappa\log\frac{r(x)}{r_0},
\qquad h(z)=(1+z)^{-2}.
$$

The useful strict inequalities are

$$
p(4)\simeq1.003316>1.001,\qquad
p(2)\simeq0.990979<1,\qquad
P_0:=q_0+\kappa\log(1/r_0)\simeq1.373796<\frac32<2.
$$

The exact radical and inverse-hyperbolic formulas define these numbers; the decimal values only display the margins. Fix $\mu=1/8$ and a filter baseline $N_0\ge6$. Smooth interpolation between adjacent integers implements the degree $N(y)=N_0+\kappa\log(y/Y)+O(1)$.

Let $B$ be the [explicit delayed seed](../work/delayed-seed.md), with $g=1/2000$, threshold $T=17$, and the enlarged positive background from [the finite-energy seed estimate](../work/seed-finite-energy.md). It has the following properties:

* It is Hermitian analytic, crossing symmetric, locally Hölder on its closed banks, and polynomially bounded with exponent below $3/2$.
* It is real in the physical region below $T$ and has nonnegative absorptive partial waves at every energy; they are strictly positive for even spin above $T$.
* Its partial waves have a uniform linear sector and magnitude bound for $s\ge Y$. Therefore a sufficiently small common scale gives arbitrarily strict quadratic slack there.
* Its forward coefficient satisfies

    $$
    c_B:=\lim_{s\to\infty}\frac{\sigma_B(s)}{\log^2s}
    =32\pi\gamma'(0)\bar\lambda e^{-L_B(1)/2}>0,
    $$

    with the functions and probability measure specified in the seed note.

Enlarge the same background coefficient once more so that $B$ is strictly positive on the compact physical region $4\le s\le T$. This preserves all the listed properties and supplies a nonzero threshold scattering length. All seed parameters are fixed before the small coupling is chosen.

## Coupled fixed point

The unknown is a real auxiliary density $q(x,y)$ on $[4,H]\times[4,\infty)$, supported on

$$
y\ge\frac{16x}{x-4},\qquad q(4,y)=0.
$$

After division by $W(x,y)=y^{p(x)}h(\log(y/4))$, use the mixed Banach norm $C^\mu_{\log y}(C^\mu_x)$. The [full-kernel estimate](../work/full-kernel-norm.md) and [mixed regularity estimate](../work/weighted-regularity.md) give a bounded bilinear Mandelstam operator in this space. The strict threshold condition $p(4)+1/2>\mu$ absorbs the moving-support translation.

On a ball $\|q\|\le R\varepsilon^2$, the actual light density equals $q$ on $[4,T]$. On $T<x\le H$, replace its deweighted profile by

$$
\widehat\sigma(x,y)
=\widehat q(T,y)+M R\varepsilon^2\chi(y)(x-T)^\mu,
\qquad M\ge1.
$$

Continue it positively to $L$, make it vanish there, and add a fixed positive buffer supported in $(H,L)$ with coefficient $\Lambda R\varepsilon^2\chi(y)$. The constants $M,\Lambda$ are fixed for the ball. In particular they are not the varying norm of an unknown row. This distinction is necessary for Lipschitz dependence in the mixed Hölder topology.

On the cone $q\ge0$ for $x\le T$, the complete light density is nonnegative, and $\sigma(x,y)\ge q(x,y)$ for $T<x\le H$. The buffer gives a uniform narrow sector for the filtered elastic bank. The [conformal filter](../work/conformal-spectral-filter.md) preserves the prescribed core density, adds a signed compensator only on $[R_1,R_2]$, and preserves all absorptive Legendre signs. Its fixed-strip regularity bound is uniform in the growing degree.

Writing the resulting row as $E_y(t)$, form

$$
\mathcal F(s,t)=\frac1\pi\int_Y^\infty
\frac{s^2}{y^2(y-s)}E_y(t)\,dy
$$

and its six-term sum $C_2$ over ordered unequal Mandelstam variables. The [reconstruction estimate](../work/filtered-reconstruction.md) proves global normal convergence, crossing, reality, a polynomial bound with exponent $P=3/2$, and Hölder bank values. The high-energy absorptive row is exactly $E_s(t)+E_s(u)$.

The remaining S wave is solved inside the map, rather than after it. For $D=\varepsilon B+C_2$, write

$$
a_0[D]=v b+i v^2(e+d_0),\qquad
v=\sqrt{(s-4)/s},\qquad
e=\frac{\varepsilon\operatorname{Im}b_0[B]}{v^2}\ge0.
$$

Here $e=0$ through $T$, $b,e=O(\varepsilon)$, and $d_0=O(\varepsilon^2)$ in $C^\mu([4,H])$. The normalized double-spectral term is regular at 4 because its projection contains a factor $(s-4)^{3/2}$ multiplying an integrable spectral moment.

Let $\mathcal T$ be the explicit bounded real-part operator of the compact single-spectral crossing lift. Solve

$$
W_S=(b-\mathcal T d_0+\mathcal T W_S)^2+v^2(e+W_S)^2.
$$

The [local scalar contraction](../work/elastic-low-wave.md), in the prescribed-defect form proved in [finite-energy-margin.md](../work/finite-energy-margin.md), has an $O(\varepsilon^2)$ solution. The lift $U$ with density corresponding to $W_S-d_0$ has zero double discontinuity, is $O(\varepsilon^2)$, and has no high-energy absorption. It gives exactly

$$
\operatorname{Im}a_0[\varepsilon B+C_2+U]-|a_0[\varepsilon B+C_2+U]|^2
=\varepsilon\operatorname{Im}b_0[B]
\quad(4\le s\le H).
$$

The full auxiliary update is

$$
q\longmapsto Q_x[A_t(x+i0,\cdot),A_t(x-i0,\cdot)],
\qquad A=\varepsilon B+C_2(q)+U(q).
$$

[The coupled-map proof](../work/coupled-map.md) verifies the actual high-transfer and compact-transfer feedback bounds, the regular normalized S data, and Lipschitz dependence in the chosen mixed space. With fixed finite constants,

$$
\|F_q\|\le C_B\varepsilon+C_R\varepsilon^2+C_L\|q\|,
\qquad
\|\mathcal Mq-\mathcal Mq'\|
\le C\varepsilon\|q-q'\|
$$

on a suitable ball $\|q\|\le R\varepsilon^2$. Choosing $R$ first and then a sufficiently small positive $\varepsilon$ gives a contraction mapping that preserves the Landau support.

The positive-core cone is invariant. Below $H$, absorptive higher waves follow from positive light data and the S wave from its scalar equation. On $[H,Y]$, the farther angular singularity of any negative correction is dominated by the positive seed. Above $Y$, the filtered row has nonnegative coefficients. Legendre continuation then makes the low-transfer elastic-bank input nonnegative real, while the fixed buffer puts its high-transfer part in a sector of width less than $\pi/2$. The symmetric positive kernel therefore preserves the nonnegative core. Iterating from zero gives a fixed point in this cone.

At that fixed point, Froissart–Gribov inversion is valid for every even $\ell\ge2$, since the global growth exponent is below two. The product identity for $Q_\ell$ identifies the projection of the Mandelstam quadratic image with $|a_\ell|^2$. The actual density equals that image through $T$ and majorizes it on $(T,H]$. Together with the S-wave equation, this proves exact elasticity through $T$ and the quadratic inequalities through $H$. Odd waves vanish by crossing.

## Uniform high-energy inequality

Write $C=C_2+U$ for the completed correction. Its absolute partial-wave norm is $O(\varepsilon^2s^{q_0-1})$. This alone is insufficient; the following lower estimate is essential.

When both input transfers are above the reconstruction onset, the exact feedback formula gives $\operatorname{Re}A_t\ge\varepsilon B_t\ge0$. The invariant phase sector makes the quadratic integrand nonnegative at all other transfers as well. One may therefore restrict the kernel to a product region where both input transfers are large; no comparison with the seed at every finite transfer is needed. The seed's positive partial waves imply $B_t(x,y)\ge B_t(0,y)\ge cy\log^2y$ there for fixed $x\in(4,16)$. This product region yields the uniform floor

$$
\sigma_s(x)\ge c\varepsilon^2s\log^5s
\quad\text{on }I=[4.05,4.1],
$$

for all sufficiently large $s$, with onset and constant independent of $0<\varepsilon\le\bar\varepsilon$. Dropping logarithms is allowed in the following rate estimates.

Set $b=4.1$ and $\lambda=\ell/(\sqrt s\log s)$. The [positive Laplace lower bound](../work/intermediate-spin-lower.md), optimizing over retained filter degrees, gives

$$
\operatorname{Im}a_\ell[C](s)
\ge c_K\varepsilon^2(\log s)^{-1}s^{\mathcal L_b(\lambda)-1},
\quad 0\le\ell\le K\sqrt s\log s,
$$

where

$$
\mathcal L_b(\lambda)=1+
\inf_{0\le t\le b}
\left[\kappa\log\frac{r(t)}{r(b)}-2\lambda\sqrt t\right].
$$

The [integrated Legendre contour estimate](../work/intermediate-spin-upper.md) retains the $1/s$ normalization and gives, throughout the intermediate range,

$$
|a_\ell[C](s)|\le C_K\varepsilon^2(\log s)^M
s^{\mathcal U_2(\lambda)-1},
\qquad
\mathcal U_2(\lambda)=
\inf_{0\le t\le2}[p(t)-2\lambda\sqrt t].
$$

The fixed cap 2 lies below the light threshold and has $p(2)<1$, so the crossing-paired energy estimates converge uniformly. No contour approaches 4.

The rate gap is uniform. Before the upper minimizer reaches 2, both minimizers coincide and the derivative of $2\mathcal U_2-\mathcal L_b-1$ is $-2\sqrt{t_*}$. Afterwards it is at most $-4\sqrt2+2\sqrt b<0$. Thus

$$
2\mathcal U_2(\lambda)-\mathcal L_b(\lambda)-1
\le2q_0-2+\kappa\log\frac{r(b)}{r_0}
=:-\Delta,
\qquad \Delta\simeq0.016026>0.
$$

Consequently the squared-wave to absorption ratio is bounded by $C\varepsilon^2(\log s)^{M'}s^{-\Delta}$ in the intermediate window. The growing low-spin range follows from the absolute upper bound and the same positive coefficient floor. The [far-spin estimate](../work/high-energy-margin.md) uses the nearer positive light cut to dominate the signed heavy compensator, followed by an ellipse below 4 whose squared real tail decays faster than that light lower bound. It gives the same vanishing-ratio conclusion for $\ell\ge K\sqrt s\log s$, after choosing a fixed sufficiently large $K$.

These three ranges cover every spin. All input bounds have correction size $O(\varepsilon^2)$ and floor size $O(\varepsilon^2)$, so the constants and an initial high energy $S_1$ can be chosen uniformly for $0<\varepsilon\le\bar\varepsilon$. For example, after increasing this fixed $S_1$,

$$
|a_\ell[C](s)|^2\le\tfrac14\operatorname{Im}a_\ell[C](s)
\quad(s\ge S_1,\ \ell\text{ even}).
$$

Scale the seed sufficiently far inside its disk so that $|\varepsilon b_\ell|^2\le\operatorname{Im}(\varepsilon b_\ell)/4$ for $s\ge Y$. Then $|a+b|^2\le2|a|^2+2|b|^2$ proves the full quadratic inequality for $s\ge S_1$.

## No uncovered finite-energy interval

The onset $S_1$ above is fixed before the final coupling is reduced. This prevents a circular choice of a compact interval depending uncontrollably on that coupling.

[The finite-energy proof](../work/finite-energy-margin.md) covers the remaining ranges:

1. On $[4,T]$, the fixed-point product identity and S-wave equation give exact elasticity. On $(T,H]$, the fixed Hölder majorant gives the higher-wave inequalities and the scalar equation gives the prescribed nonnegative S-wave defect.
2. On $[H,Y]$, any negative absorptive correction has angular threshold beyond 18, while the seed has threshold 17. The squared full wave is estimated on the ellipse with transfer endpoint 3.6. The inequality $4(3.6)+4(3.6)^2/(Y-4)>17$ supplies a uniform exponential gap. The order-$\varepsilon$ seed margin dominates both order-$\varepsilon^2$ errors at every spin.
3. On $[Y,22]$, the correction's absorptive coefficients are already nonnegative. The same square-gap estimate works because $4(3.6)+4(3.6)^2/(22-4)=17.28>17$.
4. On the prescribed compact interval $[22,S_1]$, the nonzero threshold S wave and exact low-energy elasticity force a lower spectral bound $c(S_1)\varepsilon^4$ on $[15,15.5]$. Positivity of the filter as a Legendre operator transfers this bound to the absorptive waves. Its finite-degree light tail is nearer than its own heavy counterterm. The correction's squared real tail can be estimated at transfer 3.99, for which $4(3.99)=15.96>15.5$. Hence all sufficiently large spins on this compact interval have a quadratic correction margin independent of $\varepsilon$. Finitely many remaining spins are controlled by the strictly positive order-$\varepsilon$ seed absorption.

There are only finitely many smallness restrictions. First fix the seed, intervals, filter parameters, norm radius, and preliminary contraction range $0<\varepsilon\le\bar\varepsilon$. Next fix the uniform high-energy onset $S_1$. Finally choose any positive $\varepsilon$ below all contraction, cone, seed-slack, and compact-margin bounds. The fixed-point family and the uniform high-energy bounds remain valid after this last reduction.

Thus $\operatorname{Im}a_\ell\ge|a_\ell|^2$ holds for every $s>16$ and every spin. The disk inequality itself implies $0\le\operatorname{Im}a_\ell\le1$.

## Forward limit and threshold

The reconstruction gives $C_2(s+i0,0)=O(\varepsilon^2s^{q_0})$ and the compact lift has zero high-energy absorption. Therefore

$$
\lim_{s\to\infty}\frac{\sigma_A(s)}{\log^2s}
=\varepsilon c_B>0.
$$

Choose, for example, $c_-=\varepsilon c_B/2$ and $c_+=3\varepsilon c_B/2$, and increase a finite $s_*>16$ until the two-sided inequality holds for every $s\ge s_*$. This is the proposition's uniform tail statement, not merely a statement along a sequence.

The finite bank values at $s=4$ and the physical projection give $a_\ell(4)=0$. Exact elasticity through 17 and continuous bank limits imply the elastic identity at $s=16$. The construction has no threshold poles. All cuts and added spectral intervals lie on the prescribed channel cuts; the full amplitude is holomorphic on $D$.

## Requirement audit

| Requirement | Evidence in the constructed amplitude |
| --- | --- |
| Holomorphy on $D$ and Hermitian analyticity | Explicit seed, normally convergent real spectral reconstruction, and compact real single-spectral lift. |
| Full crossing | Six ordered spectral terms and the three-channel single-spectral sum; the seed is fully symmetric. |
| One finite global polynomial bound | Heavy exponent $P_0<3/2$, seed exponent below $3/2$, and the global Cauchy estimate. |
| One positive local bank Hölder exponent, finite endpoints | Mixed norm with $\mu=1/8$, endpoint-vanishing light data, square-root heavy endpoints, smooth energy cutoff, and Hölder Cauchy transforms. A smaller common positive exponent may be taken. |
| Every elastic partial wave on $(4,16)$ | Mandelstam fixed point plus the exact $Q_\ell$ product identity for even $\ell\ge2$; the solved S wave; odd waves vanish. |
| Every inelastic wave at every $s>16$ | Majorant interval, compact ellipse estimates, compact spectral-floor bridge, and uniform low/intermediate/far-spin asymptotic estimates. |
| Limits at 4 and 16 | Bounded threshold amplitude and continuity; exact elasticity persists through 17. |
| Positive finite asymptotic coefficient | The correction is subleading and $\sigma_A/\log^2s\to\varepsilon c_B>0$. |
| No stronger target substituted | The heavy double density is signed; no multiparticle amplitudes, sharp coefficient, or QFT reconstruction are assumed. |

The proof therefore supplies an affirmative answer to the supplied formal proposition. Its principal review-sensitive steps are the mixed weighted operator bounds, the globally uniform contour estimate, and the coupling of the phase cone to the finite-energy majorant. Their derivations are recorded rather than delegated to numerical checks. Independent review remains outstanding.
