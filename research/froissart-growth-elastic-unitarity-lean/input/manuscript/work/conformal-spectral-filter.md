# Conformal spectral filter

Date: 2026-11-15. Status: complete rowwise construction with an unresolved full-amplitude completion. A signed spectral contribution above the elastic threshold can suppress a positive light-strip Cauchy transform on the entire physical transfer half-line, preserve its light discontinuity, and leave every absorptive partial-wave coefficient nonnegative. Its norm grows faster than the light input, as required by the obstruction in [spectral-cancellation.md](spectral-cancellation.md). The construction does not yet control the real partial waves after crossing and dispersion.

Continuation: the reconstruction now uses smaller exponents in [filtered-reconstruction.md](filtered-reconstruction.md), and the regularity estimate is in [weighted-regularity.md](weighted-regularity.md). For an actual elastic correction, extend the light profile smoothly past 16 to some $L<R_1$ before cutting it off; none of the filter arguments requires $L\le16$. The [phase-buffer construction](elastic-phase.md) uses this extension to control elastic-bank phases.

## Light and heavy interval

Fix

$$
4<L\le16<R_1<R_2<S,
\qquad c=\frac{R_1+R_2}{2},\quad d=\frac{R_2-R_1}{2}.
$$

For each high energy $y\ge S$, let $\sigma_y(x)\ge0$ be integrable and supported in $[4,L]$. Define the light Cauchy transform

$$
C_y(t)=\frac1\pi\int_4^L\frac{\sigma_y(x)}{x-t}\,dx.
$$

When boundary regularity is needed, take $\sigma_y$ Hölder continuous and vanishing at its finite support endpoints. Its upper-bank imaginary part on the light interval is $\sigma_y$.

The heavy-interval conformal coordinate is

$$
w(t)=\frac{t-c}{d}-\sqrt{\left(\frac{t-c}{d}\right)^2-1},
$$

where the square root behaves as $(t-c)/d$ at infinity. Thus $w(\infty)=0$, $|w|<1$ off $[R_1,R_2]$, and

$$
t=c+\frac d2(w+w^{-1}).
$$

For real $t<R_1$, write

$$
r(t)=-w(t)=\exp\!\left[-\operatorname{arcosh}\frac{c-t}{d}\right]\in(0,1).
$$

It is strictly increasing. In particular,

$$
0<r_0:=r(0)<r_4:=r(4)\le r(x)\le r(L)<1.
$$

## Exact polynomial subtraction

The Chebyshev generating function gives

$$
C_y(t(w))=\sum_{n\ge1}c_n(y)w^n,
\qquad
c_n(y)=-\frac{2}{\pi d}\int_4^L
\sigma_y(x)U_{n-1}\!\left(\frac{x-c}{d}\right)dx.
$$

The series converges for $|w|<r_4$. Put $P_{y,N}(w)=\sum_{n=1}^Nc_n(y)w^n$ and

$$
E_{y,N}(t)=C_y(t)-P_{y,N}(w(t)).
$$

The subtracted polynomial has no discontinuity on $[4,L]$, so $E_{y,N}$ retains exactly the prescribed light density. The new contribution $-P_{y,N}(w(t))$ has only the heavy cut $[R_1,R_2]$, tends to zero at infinity, and is bounded at both endpoints. If $v=c+d\cos\theta$, $0<\theta<\pi$, its upper-bank spectral density is explicitly

$$
\tau_{y,N}(v)=\sum_{n=1}^Nc_n(y)\sin(n\theta).
$$

Indeed $w(v+i0)=e^{-i\theta}$, so the imaginary part of $-P_{y,N}$ is the displayed sum. Cauchy's formula yields

$$
-P_{y,N}(w(t))=\frac1\pi\int_{R_1}^{R_2}
\frac{\tau_{y,N}(v)}{v-t}\,dv.
$$

For each finite $N$, the heavy density vanishes with at least a square root at its endpoints. It is signed for generic coefficients. No threshold pole or delta-function derivative is introduced.

## Uniform physical suppression

Fix any $r$ with $r_0<r<r_4$. The light transform on $|w|=r$ obeys

$$
|C_y(t(w))|\le M_y(r),\qquad
M_y(r)\le K_r\|\sigma_y\|_{L^1},
$$

where $K_r$ is finite and independent of $y$. Cauchy's coefficient estimate gives $|c_n(y)|\le M_y(r)r^{-n}$. Since $|w(t)|\le r_0$ for all real $t\le0$,

$$
\boxed{
\sup_{t\le0}|E_{y,N}(t)|
\le\frac{M_y(r)}{1-r_0/r}\left(\frac{r_0}{r}\right)^{N+1}.
}
$$

Suppose $\|\sigma_y\|_1\le Cy^p h(\log y)$. Taking $N(y)\ge\kappa\log y$ gives a physical bound of order

$$
y^{p-\kappa\log(r/r_0)}h(\log y).
$$

Thus any desired smaller exponent $q<p$ can be obtained by choosing $\kappa\ge(p-q)/\log(r/r_0)$. In particular $q<1$ makes this contribution subleading to a Froissart forward term.

On the heavy cut, however,

$$
\sup_{v\in[R_1,R_2]}|\tau_{y,N}(v)|
\le\sum_{n=1}^N|c_n(y)|
\le\frac{M_y(r)}{1-r}r^{-N}.
$$

For $N(y)=\lceil\kappa\log y\rceil$, this costs only a fixed additional polynomial power $y^{\kappa\log(1/r)}$. The target permits an existential polynomial exponent. This observation avoids a purely growth-based rejection of the construction; it does not prove that the reconstructed amplitude has all the required bounds.

The degree can be smoothed in $y$. If $\chi$ is smooth, equals zero below 0, and equals one above 1, replace the sharp subtraction by a convex interpolation between adjacent truncations with interpolation parameter $\chi(\kappa\log y-N)$. On any finite energy compact set only finitely many degrees occur. The same suppression and polynomial amplification estimates hold up to constants. Such interpolation avoids artificial jumps in the spectral input.

## Absorptive partial-wave positivity

The filter has more structure than a uniform approximation. Since $\sigma_y\ge0$ and $(x-c)/d<-1$, the coefficients satisfy

$$
c_n(y)=(-1)^n b_n(y),\qquad b_n(y)\ge0.
$$

Consequently, on $t\le0$,

$$
E_{y,N}(t)=\sum_{n>N}b_n(y)r(t)^n.
$$

The function $r(t)$ is itself a positive Stieltjes transform:

$$
r(t)=\frac1\pi\int_{R_1}^{R_2}
\frac{\sqrt{1-((v-c)/d)^2}}{v-t}\,dv.
$$

At any fixed physical energy $y>4$, every factor $(v-t)^{-1}$ has strictly positive Legendre coefficients: after $t=(y-4)(z-1)/2$, its coefficients are positive multiples of $Q_\ell(1+2v/(y-4))$. Products of functions with nonnegative Legendre coefficients retain that property, by the nonnegative linearization coefficients of products of Legendre polynomials. Hence $r(t)^n$ has nonnegative coefficients for every $n$.

The tail series converges uniformly over the physical angular interval, because $r(t)\le r_0<r_4$. Projection term by term therefore proves that $E_{y,N}(t)$ has nonnegative Legendre coefficients at every spin. The symmetric angular expression

$$
E_{y,N}(t)+E_{y,N}(4-y-t)
$$

has nonnegative even coefficients and vanishing odd coefficients. Convex interpolation between truncations preserves this conclusion. This is an exact all-spin positivity result for the specified absorptive row, not an asymptotic impact-parameter statement.

It does not establish $\operatorname{Im}a_\ell\ge|a_\ell|^2$. The real parts are not yet specified by this rowwise construction.

## Matching a variable transfer exponent

There is a useful exact alternative to a constant-power estimate. Write $r_x=r(x)$ and $r_t=r(t)$. Since

$$
\left|U_{n-1}\!\left(\frac{x-c}{d}\right)\right|
=\frac{r_x^{-n}-r_x^n}{r_x^{-1}-r_x},
$$

the remainder has the identity

$$
E_{y,N}(t)=\frac2{\pi d}\int_4^L
\frac{\sigma_y(x)}{r_x^{-1}-r_x}
\left[
\frac{(r_t/r_x)^{N+1}}{1-r_t/r_x}
-\frac{(r_t r_x)^{N+1}}{1-r_t r_x}
\right]dx.
$$

Initially this follows from the convergent series for $t<4$; both sides then analytically continue off the light and heavy cuts. For real $t\le0$, the bracket is positive and bounded above by a fixed constant times $(r_t/r_x)^{N+1}$.

Consider inputs with a matched envelope

$$
\sigma_y(x)\le C y^q
\left(\frac{r_x}{r_0}\right)^{N(y)}h(\log y),
\qquad N(y)=\kappa\log y+O(1).
$$

The effective transfer exponent is

$$
p(x)=q+\kappa\log\frac{r(x)}{r_0}.
$$

It can exceed one on the elastic strip while $p(0)=q<1$. The exact remainder estimate gives

$$
E_{y,N(y)}(t)
\le C' y^q h(\log y)
\left(\frac{r_t}{r_0}\right)^{N(y)+1},
\qquad t\le0.
$$

This shows that an increasing transfer exponent and a subleading physical forward exponent are compatible at the spectral-filter level.

For a concrete parameter window, choose $[R_1,R_2]=[20,28]$, $q=9/10$, and $\kappa=4/5$. Then

$$
p(x)=\frac9{10}+\frac45
\left[\operatorname{arcosh}6-\operatorname{arcosh}\frac{24-x}{4}\right],
$$

so $p(4)\simeq1.04837$ and $p(16)\simeq1.82874$, while $p(0)=0.9$. The heavy-cut amplification power for this matched envelope is $q+\kappa\log(1/r_0)\simeq2.88231$. Thus an elastic-strip exponent strictly between one and two, a subleading physical exponent, and finite polynomial cost can coexist. A delayed seed with uniformly smaller strip exponent can fit inside this size envelope. This parameter observation does not provide the missing reconstruction or Hölder estimates.

For a more precise reconstruction calculation, set $\sigma_y(x)=y^q(r_x/r_0)^N f_y(x)$. The same identity factors as

$$
E_{y,N}(t)=\frac{2y^q r_t^{N+1}}{\pi d r_0^N}
\int_4^L\frac{f_y(x)}{r_x^{-1}-r_x}
\left[
\frac1{r_x-r_t}
-\frac{r_x^{2N+1}}{1-r_t r_x}
\right]dx.
$$

The first term is a Cauchy singular integral in the variable $r_x$, while the second has no light-cut singularity. Uniform Hölder bounds on $f_y$ with endpoint control would allow a bound on the bank values of this expression. The displayed algebra alone does not supply such Hölder bounds after the nonlinear elastic map.

## Crossing and unresolved reconstruction

The rowwise compensator can be inserted symmetrically into double spectral data on

$$
[R_1,R_2]\times[S,\infty)
\quad\text{and its transpose}.
$$

Because $R_1>16$, it leaves the prescribed double discontinuity on each elastic strip unchanged. Because $R_2<S$, at high energies $y\ge S$ the added row is precisely the intended heavy-band compensator, without an extra transpose contribution in that row. This is a statement about the spectral array; the resulting real parts and subtraction data must still be reconstructed.

The remaining requirements are substantial:

* Spectral regularity must be preserved by the full nonlinear map, including the moving Landau boundary and the energy-dependent filter degree.
* A crossing reconstruction must implement the cancellations without introducing unwanted polynomial subtraction terms at physical transfer. Separate channel integrals may require more subtractions than their grouped physical combination.
* Exact elastic unitarity must hold for the low partial waves determined by subtraction data, as well as for the double spectral equation.
* The real partial waves and the finite-energy inelastic interval, including $[R_1,R_2]$, need uniform margin estimates. Absorptive positivity alone is insufficient.
* In a nonlinear iteration, the elastic-strip density need not remain nonnegative everywhere. The positivity argument above applies to nonnegative row input; the size and exact-remainder formulas extend to signed input with absolute-value bounds, but the partial-wave sign conclusion does not.

The construction supplies a concrete alternative to a fixed signed leading profile. It preserves the light spectral data while using increasing heavy spectral complexity and polynomial norm amplification. Whether this filter can be combined with the [full-kernel norm](full-kernel-norm.md) and a delayed Froissart seed into an admissible fixed point is the next research question.
