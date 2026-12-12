# Explicit delayed Froissart seed

Date: 2026-11-15. Status: a construction of a seed, not a solution of the research problem. The seed is crossing symmetric, has no cut below a freely chosen $T>16$, has forward $s\log^2s$ absorption, and, after one common rescaling, obeys every partial-wave unitarity inequality at all sufficiently high energies. It is real in the elastic region, as required of a first-order term in a weak-coupling elastic completion. Exact elastic unitarity and the intervening finite energy interval remain unsolved. The derivation has not received a separate independent review.

Continuation: [seed-finite-energy.md](seed-finite-energy.md) proves absorptive partial-wave positivity at every $s>T$ after enlarging the same background coefficient. Quadratic inequalities near the delayed threshold and the nonlinear elastic completion remain separate.

The construction modifies [Kupsch's formulas `f1`–`f13`](../input/arxiv-0801.4871v3/source/main.tex) directly at unchanged kinematics $s+t+u=4$. An intercept derivative makes its absorption positivity particularly transparent. No affine rescaling of the Mandelstam variables is used.

## Parameter and formula

Choose $T>16$, put $a=\sqrt T$ and $A=T+1$, and choose a nonnegative smooth function $\sigma$ supported in $[A,A+1]$, with integral one. Set

$$
L(z)=\int_A^{A+1}\sigma(x)\log(x-z)\,dx,
\qquad
\gamma(\xi)=g\frac{\sqrt a-\sqrt{a-\xi}}{\sqrt a+\sqrt{a-\xi}}.
$$

Use the branches real below their right cuts. Choose a nonnegative smooth probability density $\rho$ supported inside $[1,2]$. Write $\bar\lambda=\int\lambda\rho(\lambda)d\lambda$. A sufficient smallness choice is $g=1/2000$; more generally it suffices that

$$
2g(C_*+1)<1,
\qquad C_*:=\frac{36\sqrt2\pi}{e^{-1}-e^{-2}}<689.
$$

Choose an integer $M\ge4$ and define

$$
\beta(v)=\left(\frac{2\sqrt T}{\sqrt T+\sqrt{T-v}}\right)^{2M}.
$$

For an unordered pair $x,y$ with complementary transfer $v=4-x-y$, put

$$
H_v=L(x)+L(y)-L(v+1),
\qquad
\Gamma_r(H,z)=-\frac{\exp[(1+r+z)H/2]}{\cos[\pi(r+z)/2]},
$$

$$
\Phi_r(H,v;\lambda)
=\frac{\Gamma_r(H,\lambda\gamma(\sqrt v))-
\Gamma_r(H,\lambda\gamma(-\sqrt v))}{\sqrt v},
$$

and

$$
F_v(x,y)=2\beta(v)\left.\partial_r
\int\rho(\lambda)\Phi_r(H_v,v;\lambda)d\lambda\right|_{r=0}.
$$

The quotient at $v=0$ is defined by its removable limit. The auxiliary parameter $r$ is differentiated in a fixed small neighborhood of zero, where $|r|+2g<1$.

Finally set

$$
f(z)=\frac1{\sqrt T+\sqrt{T-z}},
\qquad G(s,t)=f(s)f(t)+f(t)f(u)+f(u)f(s),
$$

$$
B(s,t)=F_t(s,u)+F_u(s,t)+F_s(t,u)+\kappa G(s,t).
$$

The finite positive constant $\kappa$ is chosen below to dominate the remaining crossed contribution. All the functions appearing in this formula are explicit one-dimensional integrals or elementary functions. No double spectral completion is hidden in $B$.

## Analytic property

The conformal map in $\gamma$ has modulus below one on $\mathbb C\setminus[a,\infty)$, so $|\gamma|<g$, $\gamma(0)=0$, and $\gamma'(0)=g/(4a)$. Its limit at infinity is $-g$. The pair $\gamma(\sqrt v),\gamma(-\sqrt v)$ has its first transfer cut at $v=a^2=T$. The antisymmetric numerator divided by $\sqrt v$ is single valued and holomorphic through zero.

The logarithms have cuts at $x=A$, $y=A$, and $v=A-1=T$. The functions $\beta$ and $f$ have their first cuts at $T$. Thus $B$ is holomorphic on the domain with all three cuts delayed to $[T,\infty)$, and therefore on the prescribed domain $D$. It is Hermitian analytic and symmetric in $s,t,u$.

Smearing the logarithm gives locally Hölder boundary values, while the other thresholds have square-root behavior. Products and the removable quotient preserve local Hölder regularity with exponent $1/2$. The secant denominators stay uniformly away from zero. The bounds $|\operatorname{Im}L|\le\pi$ and $|\operatorname{Re}L|\le C+\log(1+|z|)$, with a uniform lower bound on $\operatorname{Re}L$, make every exponential in $\Gamma_r$ polynomially bounded. Differentiation in $r$ introduces only logarithms. Hence $B$ satisfies the problem's finite global polynomial bound and local boundary regularity.

For $4<s<16$, physical $t,u\le0$ and $s<T$; all terms in $B$ are real. This meets the first-order elastic constraint of [the classical note](classical-construction.md#first-order-elastic-constraint). It does not meet exact elastic unitarity at nonzero coupling: a real nonzero partial wave needs a quadratic absorptive completion.

## Forward coefficient

At $v=0$, direct differentiation gives

$$
F_0=-\beta(0)\gamma'(0)\bar\lambda\,
e^{H_0/2}(H_0^2+\pi^2).
$$

For $s>A+1$ on the upper physical bank, write

$$
H_0=h_0(s)-i\pi,
\qquad h_0(s)=2\log s-L(1)+O(s^{-1}).
$$

Consequently

$$
\operatorname{Im}F_0
=\beta(0)\gamma'(0)\bar\lambda e^{h_0(s)/2}h_0(s)^2
\sim4\beta(0)\gamma'(0)\bar\lambda e^{-L(1)/2}s\log^2s.
$$

Here $\beta(0)=1$. At $(s,0,4-s)$ the two other transfers have $H_s\to L(0)+i\pi$ and $H_u\to L(0)-i\pi$, so their contributions are $O(s^{-M-1/2})$. Also $\operatorname{Im}G(s,0)=O(s^{-1/2})$. Therefore

$$
\lim_{s\to\infty}\frac{\sigma_B(s)}{\log^2s}
=32\pi\gamma'(0)\bar\lambda e^{-L(1)/2}>0.
$$

A subsequent common positive rescaling multiplies this coefficient by that scale.

## Positive angular function

At physical $s>A+1$ write $H_t=h(s,t)-i\pi$. If $q=(s-4)/2$ and $X=t+q$, the nonconstant Taylor coefficient of $h$ at $X=0$ is

$$
[X^n]h
=\frac1n\int\sigma(y)
\left[(y-1+q)^{-n}+(-1)^{n+1}(y+q)^{-n}\right]dy\ge0,
\qquad n\ge1.
$$

The constant coefficient is at least $\log(s-A-1)$. Thus, for any fixed $h_*>0$, increasing the lower energy threshold $S$ ensures that $h-h_*$ has nonnegative angular Taylor coefficients for every $s\ge S$. Such functions have nonnegative Legendre coefficients. Products and exponentials with nonnegative coefficients preserve that cone; denote its order by $\prec$.

The function $\beta(t)$ belongs to the same cone. For example, $(\sqrt T+\sqrt{T-t})^{-2M}$ is a positive Laplace superposition of $e^{-r\sqrt{T-t}}$, and each latter function has nonnegative Taylor coefficients about every real $t<T$. This can also be seen by expanding $\sqrt{T-t_0}-\sqrt{T-t}$ about $t_0$.

## Positive measure for the trajectory

Write $\gamma=-g+\widehat\mu$, where the transform is $\widehat\mu(\xi)=\int_0^\infty e^{\xi r}\mu(dr)$. The positive measure is

$$
\mu(dr)=\frac{2g\sqrt a}{\pi}
\left[\int_a^\infty\frac{\sqrt{v-a}}v e^{-vr}dv\right]dr.
$$

Its mass is $g$ and its first moment is $g/(4a)$. The representation follows from the positive discontinuity

$$
\operatorname{Im}\gamma(v+i0)=\frac{2g\sqrt a\sqrt{v-a}}v,
\qquad v>a.
$$

For a positive measure $\nu$ with finite first moment, define

$$
D\nu(t)=\frac{\widehat\nu(\sqrt t)-\widehat\nu(-\sqrt t)}{\sqrt t}
=2\int r\,\operatorname{sinc}(r\sqrt{-t})\nu(dr).
$$

This function has nonnegative Legendre coefficients. Indeed, with $k=\sqrt{s-4}/2$,

$$
\operatorname{sinc}\!\left(2kr\sin\frac\theta2\right)
=\sum_{\ell\ge0}(2\ell+1)j_\ell(kr)^2P_\ell(\cos\theta).
$$

The coefficients of $D\nu$ are therefore $2\int rj_\ell(kr)^2\nu(dr)\ge0$.

For fixed $\lambda$, write $d=\lambda g$, $\mu_\lambda=\lambda\mu$, and $\lambda\gamma=-d+\widehat\mu_\lambda$. On the physical bank,

$$
\Gamma_r(h-i\pi,z)
=\left(\tan\frac{\pi(r+z)}2+i\right)e^{(1+r+z)h/2}.
$$

Complex conjugacy of the two values of $\gamma$ then gives

$$
\operatorname{Im}\Phi_r
=e^{(1+r-d)h/2}\sum_{n\ge1}\frac{(h/2)^n}{n!}D(\mu_\lambda^{*n}).
$$

All factors have positive Legendre coefficients when $r$ is real and sufficiently small. The intercept derivative specifically gives

$$
\operatorname{Im}F_t=\beta(t)h(s,t)
\int\rho(\lambda)\operatorname{Im}\Phi_0\,d\lambda,
$$

which has nonnegative coefficients. This avoids the extra $-\pi\operatorname{Re}\Phi$ term produced by multiplying $\Phi$ by the complex quantity $H$ alone.

## Linear sector estimate

The positive measure also controls real parts. The following explicit, conservative convolution estimate is sufficient:

$$
\mu*\mu\le C_*g\,\mu.
$$

To prove it, scale $x=ar$ and write $\mu(dr)=ga\,w(ar)dr$, where

$$
w(x)=\frac2\pi e^{-x}x^{-1/2}
\int_0^\infty\frac{u^{1/2}e^{-u}}{x+u}du.
$$

For $v(x)=e^{-x}/[\sqrt x(1+x)]$, elementary bounds give

$$
\frac{e^{-1}-e^{-2}}\pi v(x)\le w(x)\le\frac3{\sqrt\pi}v(x).
$$

The lower bound restricts $u$ to $[1,2]$; the upper bound uses $(1+x)/(x+u)\le1+1/u$. Splitting the convolution at $x/2$ gives $v*v\le4\sqrt2\pi v$, which proves the displayed constant $C_*$.

For $\mu_\lambda$ the convolution constant is $c_\lambda=C_*d$. The functions

$$
\tan\frac{\pi(z-d)}2,\qquad \sec^2\frac{\pi(z-d)}2
$$

have Taylor radius at least $1-d$ at $z=0$. Since $c_\lambda<1-d$ uniformly for $\lambda\in[1,2]$, replacing $z^n$ by $\mu_\lambda^{*n}$ defines signed measures $\tau$ and $\zeta$ whose non-atomic parts are bounded in absolute value by finite constants times $\mu_\lambda$. These constants are uniform in $\lambda$.

Set $E_*:=\exp_*[(h_*/2)\mu_\lambda]$, where the exponential is convolutional and includes the atom $\delta_0$. The elementary estimate

$$
\mu_\lambda*E_*
\le\left(c_\lambda+\frac2{h_*}\right)(E_*-\delta_0)
$$

shows that $|\tau*E_*|\le C_T E_*$ and $|\zeta*E_*|\le C_S E_*$. Expand the remaining factor in powers of $h-h_*$ and use positivity of $D\nu$ term by term. This gives

$$
-C_T\operatorname{Im}\Phi_0\prec\operatorname{Re}\Phi_0
\prec C_T\operatorname{Im}\Phi_0.
$$

For the intercept derivative,

$$
2\operatorname{Re}\partial_r\Phi_r|_0
=h\operatorname{Re}\Phi_0
+\pi D\!\left[\sec^2(\pi\lambda\gamma/2)e^{(1+\lambda\gamma)h/2}\right].
$$

The same measure domination and $h\succeq h_*$ therefore imply the direct-channel linear sector

$$
-C_F\operatorname{Im}F_t\prec\operatorname{Re}F_t
\prec C_F\operatorname{Im}F_t,
\qquad C_F=C_T+\pi C_S/h_*.
$$

Here $D$ in the preceding formula denotes the divided difference; the measure proof identifies it with the earlier $D\nu$. Integration over the nonnegative $\rho$ and multiplication by $\beta$ preserve the inequalities.

## Uniform partial-wave bound

The direct-channel partial waves are uniformly bounded for $s\ge S$. A sufficient bound is

$$
\int_{4-s}^0|F_t(s,4-s-t)|\,dt\le C s.
$$

Near $t=0$, put $w=\sqrt{-t}$ and $L_s=\log s$. The trajectory has $\operatorname{Re}\gamma(iw)\le0$, $|\gamma(iw)|\asymp w$ for $0\le w\le1$. For $wL_s\le1$, the divided difference and one intercept derivative give $|F_t|\le CsL_s^2$. For $wL_s\ge1$, integrate the smooth $\lambda$ integral twice by parts in $\exp[\lambda\gamma(iw)H/2]$. The secant factors and their derivatives are uniformly bounded, and the exponential's real part is bounded above. The result is

$$
|F_t|\le\frac{CsL_s^2}{(1+wL_s)^3},
\qquad -1\le t\le0.
$$

Its integral in $t$ is $O(s)$ after the substitution $y=wL_s$.

For $-t\ge1$, the conformal map satisfies $\operatorname{Re}\gamma(i\sqrt{-t})\le-c_0<0$. Since $h\ge0$ and

$$
e^{h/2}\le\frac{Cs}{\sqrt{1+|t|}},
$$

the remaining integrand is bounded by

$$
Cs^{1-\eta}\log s\,(1+|t|)^{-M-1+\eta/2}
$$

for some fixed $\eta>0$. This is integrable and $O(s)$ uniformly in energy. The original normalization then bounds every partial wave, using $|P_\ell|\le1$. The argument includes the intercept-derivative secant term, which has one fewer power of $\log s$ and satisfies the same bound.

## Crossing completion above a fixed energy

The terms $F_t(s,u)$ and $F_u(s,t)$ are related by the physical angular reflection $t\leftrightarrow u$. Thus their even waves add, their odd waves cancel, and their even waves retain the direct-channel positivity and sector estimate. Only $F_s(t,u)$ remains to be controlled.

The explicit background $G$ has positive even-wave absorption. Its Stieltjes representation uses

$$
f(z)=\int_T^\infty\frac{w(x)}{x-z}dx,
\qquad w(x)=\frac{\sqrt{x-T}}{\pi x}.
$$

On the physical bank,

$$
\operatorname{Re}f(s)=\frac{\sqrt T}{s},
\qquad \operatorname{Im}f(s)=\frac{\sqrt{s-T}}s.
$$

The identity

$$
\frac1{(x-t)(y-u)}
=\frac{(x-t)^{-1}+(y-u)^{-1}}{x+y+s-4}
$$

and positivity show, in even-wave order,

$$
0\prec f(t)f(u)
\prec f(4-s-T)[f(t)+f(u)].
$$

Consequently the even waves $g_\ell$ of $G$ satisfy

$$
0\le\operatorname{Re}g_\ell
\le C_G\operatorname{Im}g_\ell,
\qquad s\ge S,
$$

because $[\operatorname{Re}f(s)+f(4-s-T)]/\operatorname{Im}f(s)$ is bounded on any $[S,\infty)$ with $S>T$. Their magnitudes are bounded; directly, the physical integral of $|G|$ is $O(1)$, so $|g_\ell|=O(s^{-1})$.

To dominate the crossed term, choose fixed

$$
T<T_0<T_1<A.
$$

At fixed physical $s$, the function $F_s(t,u)$ is angularly holomorphic through the ellipse with right transfer endpoint $T_1$, since its angular singularities come from $L(t),L(u)$ at $A$. Let

$$
\alpha_i(s)=\operatorname{arccosh}\left(1+\frac{2T_i}{s-4}\right).
$$

On that ellipse, $|\operatorname{Im}H_s|\le3\pi$ and $\operatorname{Re}H_s\le\log s+C$. Therefore

$$
\sup_{\rm ellipse}|F_s|
\le C s^{-M+g}\log s.
$$

Chebyshev approximation on the ellipse, followed by orthogonality against $P_\ell$, bounds its partial waves $c_\ell$ by

$$
|c_\ell(s)|
\le C s^{-M+g+1/2}\log s\,e^{-\ell\alpha_1(s)}.
$$

This coarse estimate includes $\ell=0$ by increasing $C$. The extra $s^{1/2}$ bounds $(1-e^{-\alpha_1})^{-1}$.

On the other hand, restricting the Stieltjes integral for the positive even waves of $G$ to a fixed subinterval of $(T,T_0)$ gives

$$
\operatorname{Im}g_\ell(s)
\ge c s^{-3/2}Q_\ell(\cosh\alpha_0(s))
\ge\frac{c s^{-3/2}}{\sqrt{\ell+1}}e^{-\ell\alpha_0(s)}.
$$

The last inequality follows uniformly for bounded positive $\alpha$ from the integral representation of $Q_\ell(\cosh\alpha)$, restricted to an interval of length $(\ell+1)^{-1/2}$. Since $\alpha_1-\alpha_0\asymp s^{-1/2}$,

$$
\sup_{\ell\ge0}\sqrt{\ell+1}
e^{-\ell(\alpha_1-\alpha_0)}\le Cs^{1/4}.
$$

Thus, for every even $\ell$ and $s\ge S$,

$$
\frac{|c_\ell(s)|}{\operatorname{Im}g_\ell(s)}
\le C s^{-M+g+9/4}\log s\le K<\infty.
$$

The final bound holds for $M\ge4$. Take $\kappa=K+1$, for example. Then the waves of $F_s+\kappa G$ have nonnegative imaginary part and a uniform real-to-imaginary sector bound. Together with the direct pair, the fully crossing-symmetric $B$ has constants $Y,C_B<\infty$ such that

$$
0\le\operatorname{Im}b_\ell(s)\le Y,
\qquad
|\operatorname{Re}b_\ell(s)|\le C_B\operatorname{Im}b_\ell(s),
\qquad s\ge S.
$$

Odd waves vanish. A common scale

$$
0<\varepsilon\le\frac1{Y(1+C_B^2)}
$$

therefore makes every wave of $\varepsilon B$ obey $\operatorname{Im}a_\ell\ge|a_\ell|^2$, and hence $\operatorname{Im}a_\ell\le1$, for every $s\ge S$.

## Remaining elastic completion

This seed provides concrete input for a nonlinear completion, with the first-order elastic reality condition and eventual all-spin inequalities already built in. It does not prove the target proposition. Since $B$ is real below $T$, its nonzero waves violate the quadratic inequality there before completion. An added term must generate the light elastic cut at $4$, solve all exact identities on $(4,16)$, control the finite interval up to $S$, and preserve the asymptotic coefficient and high-spin margins.

The present high-energy sector estimate depends on a delayed nearest transfer cut. A light-cut completion changes the angular decay rate, so its stability cannot be inferred from this estimate or from smallness in an unweighted norm. The [dispersive note](dispersive-route.md#high-spin-obstruction-to-a-small-additive-repair) identifies that remaining issue. The explicit seed is a meaningful first step of that route, not a substitute for the missing nonlinear amplitude.
