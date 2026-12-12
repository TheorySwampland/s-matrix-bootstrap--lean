# Spectral cancellation and the size of a heavy correction

Date: 2026-11-15. Status: partial analytic result, not a decision of [the existence proposition](../input/61-froissart-growth-elastic-unitarity.md). The results below concern an explicitly stated finite-subtraction spectral reconstruction. They show that a signed heavy correction cannot cancel a superlinear light-strip contribution while remaining of the same weighted spectral size. They do not exclude energy-dependent corrections with larger signed norm, or changes of the light-strip asymptotic. No separate independent review has been performed.

## Reconstruction under consideration

Let $F_s(t)=\operatorname{Abs}_sA(s,t)$, $\delta=s-4$, and $u=-\delta-t$. The fixed-$s$ spectral form considered here is

$$
F_s(t)=P_s(t)+\frac1\pi\int_4^\infty\rho_s(x)
\bigl[R_q(x,t)+R_q(x,u)\bigr]dx,
\qquad
R_q(x,v)=\frac{v^q}{x^q(x-v)}.
$$

Here $q\ge0$ is fixed, $P_s$ has a fixed finite degree bound in $t$, and the integrals defining the representation converge. The spectral data may be real signed measures; densities are written for convenience. For $q=0$ this is the crossed Cauchy kernel in [Kupsch equation `el-14`](../input/arxiv-0801.4871v3/source/main.tex). For $q>0$ it is the ordinary subtracted version, with subtraction terms included in $P_s$. This representation is a hypothesis of the route; no claim is made here that it has already been proved for every amplitude in $\mathcal A_K$.

The light and heavy split has the form

$$
\rho_s=\rho_{{\rm el},s}+\rho_{{\rm MP},s},
\qquad
\operatorname{supp}\rho_{{\rm MP},s}\subset[16,\infty).
$$

The motivating light contribution is the elastic quadratic image on a compact interval strictly below 16. Its conditional positive growth estimate was obtained in [the classical construction note](classical-construction.md#growth-generated-by-the-mandelstam-map). The present argument does not assume global positivity of $\rho_s$ or of $\rho_{{\rm MP},s}$.

For a physical amplitude with nonnegative absorptive partial waves, Legendre positivity gives

$$
|F_s(t)|\le F_s(0),\qquad -\delta\le t\le0.
$$

The class upper bound established in [the obstruction note](obstruction-route.md#positive-transfer-growth), together with the optical theorem, gives $F_s(0)=O(s\log^2s)$. These two facts, rather than a positivity assumption on the double spectral function, drive the result.

## Forward moment cancellation is insufficient

An elementary slice model illustrates the distinction between canceling a forward coefficient and satisfying all partial-wave inequalities. Temporarily omit $P_s$ and use $q=0$. For a light point $a<16$ and a heavy point $H\ge16$, the signed measure

$$
r=\delta_a-\frac Ha\delta_H
$$

obeys $\int r(dx)/x=0$. It therefore cancels the leading direct-channel forward moment. Nevertheless its total mass is negative. For every fixed even $\ell$,

$$
Q_\ell\!\left(1+\frac{2x}{s-4}\right)
=\frac12\log s-\frac12\log x-H_\ell+o(1)
$$

at each fixed $x>0$, where $H_\ell$ is the harmonic number. The corresponding absorptive partial wave is negative for sufficiently large $s$. Matching the forward moment has not preserved positivity.

Allowing both signs in the heavy region removes that simple mass obstruction. For $a<H_1<H_2$, put

$$
r=\delta_a+c_1\delta_{H_1}+c_2\delta_{H_2},
\qquad
c_1=\frac{H_1(a-H_2)}{a(H_2-H_1)},\quad
c_2=\frac{H_2(H_1-a)}{a(H_2-H_1)}.
$$

Then $\int r=\int r/x=0$, but its Cauchy transform is

$$
H(t)=\int\frac{r(dx)}{x-t}
=\frac{(H_1-a)(H_2-a)}a\,
\frac{t}{(a-t)(H_1-t)(H_2-t)}.
$$

Thus $H(t)\ne0$ at every fixed $t<0$. Multiplying this profile by $s^p$ with $p>1$ leaves a physical negative-transfer absorptive contribution of order $s^p$, although the direct forward coefficient is canceled. It cannot coexist with $|F_s(t)|\le F_s(0)=O(s\log^2s)$ if the rest of the amplitude is smaller at those transfers. Atoms here are diagnostics for spectral moments, not candidates satisfying the problem's boundary regularity. Smooth compactly supported replacements give the same distinction between finitely many moment conditions and the full angular constraint.

## Exact bound for a purely negative heavy term

There is an exact finite-energy restriction when the heavy correction has only the negative sign. Let $\rho_s=\mu_s-\nu_s$, where $\mu_s,\nu_s$ are positive, $\mu_s$ is supported in $[a,b]$, $\nu_s$ is supported in $[h,\infty)$, and $b<h$. Continue to assume $q=0$ and $P_s=0$ in this subsection only.

With $z=1+2t/\delta$ and $\xi=1+2x/\delta$, the crossed kernel is

$$
k_x(z)=\frac4\delta\frac{\xi}{\xi^2-z^2}.
$$

Its angular average divided by its forward value is

$$
\mathcal H(\xi)=
\frac{\frac12\int_{-1}^1k_x(z)dz}{k_x(1)}
=(\xi-\xi^{-1})\operatorname{atanh}(\xi^{-1}).
$$

This function increases strictly with $\xi>1$. Indeed, on setting $r=\xi^{-1}$, its derivative with respect to $r$ is

$$
\frac{r-(1+r^2)\operatorname{atanh}r}{r^2}<0.
$$

Let $L_s$ and $V_s$ denote the positive light and heavy contributions to the forward value, including the factor $1/\pi$. Positivity of the spin-zero absorptive wave requires a nonnegative angular average. Consequently

$$
0\le\frac12\int_{-1}^1F_s(z)dz
\le\mathcal H\!\left(1+\frac{2b}\delta\right)L_s
-\mathcal H\!\left(1+\frac{2h}\delta\right)V_s.
$$

It follows that

$$
F_s(0)=L_s-V_s
\ge\left[
1-\frac{\mathcal H(1+2b/\delta)}{\mathcal H(1+2h/\delta)}
\right]L_s.
$$

The bracket is positive and tends to $1-b/h$ as $s\to\infty$. Therefore a purely negative heavier correction cannot cancel even the leading order of a positive superlinear light forward term while retaining spin-zero positivity. Signed heavy terms and subtraction polynomials evade this particular inequality; they are covered only under the norm hypothesis of the next result.

## Obstruction to a correction of the same spectral order

**Claim.** Suppose the finite-subtraction representation above holds at arbitrarily large $s$, all absorptive partial waves are nonnegative, and $F_s(0)=O(s\log^2s)$. Let $g(s)>0$ satisfy

$$
\frac{g(s)}{s\log^2s}\longrightarrow\infty.
$$

Assume there is a fixed finite $M\ge0$ such that

$$
\int_4^\infty(1+x)^{-M}|\rho_s|(dx)\le Cg(s).
$$

Then every weak limit against compactly supported continuous test functions of $\rho_s/g(s)$ is zero. In particular, these assumptions are incompatible with a fixed nonnegative test function $\varphi$ supported in an interval $I\Subset(4,16)$ for which

$$
\liminf_{s\to\infty}\frac1{g(s)}
\int\varphi(x)\rho_s(dx)>0.
$$

**Proof.** Define finite signed measures

$$
\nu_s(dx)=\frac{\rho_s(dx)}{g(s)(1+x)^M}.
$$

Their total variations are uniformly bounded. Every energy sequence has a subsequence converging weakly against continuous functions vanishing at infinity to a finite signed measure $\nu$. Mass may escape to infinity; tightness is not assumed.

Choose an integer $k$ above the degree of $P_s$, with $k\ge q$ and $k+1>M$. For distinct fixed nodes $t_0,\ldots,t_k<0$, let $[t_0,\ldots,t_k]F_s$ be the divided difference of order $k$. All these nodes are physical for sufficiently large $s$. The physical absorptive bound implies

$$
\frac{[t_0,\ldots,t_k]F_s}{g(s)}\longrightarrow0.
$$

The subtractions disappear from this divided difference, since

$$
R_q(x,v)=\frac1{x-v}-\sum_{j=0}^{q-1}\frac{v^j}{x^{j+1}}.
$$

The exact remaining kernel is

$$
\frac{[t_0,\ldots,t_k]F_s}{g(s)}
=\frac1\pi\int\nu_s(dx)(1+x)^M
\left[
\frac1{\prod_{j=0}^k(x-t_j)}
+\frac{(-1)^k}{\prod_{j=0}^k(x+\delta+t_j)}
\right].
$$

The first weighted kernel is a continuous function vanishing at infinity because $k+1>M$. The supremum of the second weighted kernel tends to zero: once $\delta$ is large compared with $\max_j|t_j|$, it is bounded by a constant times $\delta^{M-k-1}$. Passage to the weak limit therefore gives

$$
\int\frac{(1+x)^M\nu(dx)}{\prod_{j=0}^k(x-t_j)}=0.
$$

Let the nodes coalesce at any fixed $t<0$, using domination by the same integrable weighted bound. Writing $r(dx)=(1+x)^M\nu(dx)$ gives

$$
\int\frac{r(dx)}{(x-t)^{k+1}}=0\qquad(t<0).
$$

This generalized Stieltjes transform is injective in the present weighted class. A direct proof is to differentiate at $t=-1$ any number of times. The resulting identities say that the finite signed measure $\lambda(dx)=r(dx)/(x+1)^{k+1}$ has all moments in $y=(x+1)^{-1}$ equal to zero, including the zeroth moment. Push $\lambda$ to the compact interval $[0,1/5]$. Density of polynomials among continuous functions implies that this measure is zero, hence $r=0$ and $\nu=0$.

Every convergent subsequence thus has zero compact limit. A positive compactly supported test-function lower bound would persist along a subsequence and contradict $\nu=0$. This proves the claim.

## Consequence for the elastic completion

Suppose the positive elastic strip supplies $\int\varphi\rho_s\ge c g(s)$ on a fixed interval strictly below 16, while the heavy multiparticle term has support at or above 16. The latter cannot cancel this test-function contribution directly. If the completed amplitude obeys the physical absorptive bound, the theorem implies, for every finite admissible weight exponent $M$,

$$
\frac1{g(s)}\int_4^\infty(1+x)^{-M}|\rho_s|(dx)
\longrightarrow\infty.
$$

Otherwise a subsequence with a bounded ratio would violate the theorem. Therefore a correction of order $g$ in any such fixed weighted variation norm is insufficient. The alternatives are to change the light-strip asymptotic or to generate a larger signed spectral norm, with increasingly precise cancellation on the physical transfer interval.

This is compatible with the problem's polynomial bound. If the light strip grows like $s^p$, the permitted global exponent can be a larger $n>p$, leaving room for a heavy spectral norm of order $s^n$. No bound in the target says that the light strip and the heavy correction must have the same exponent. The result therefore identifies a necessary cost of this completion strategy, not an obstruction to every amplitude in $\mathcal A_K$.

The next constructive step is to allow energy-dependent oscillation of a signed heavy density and quantify its amplified norm, while retaining exact elastic feedback and the partial-wave inequalities. Canceling any fixed finite list of forward moments, or choosing a fixed signed heavy profile, cannot by itself accomplish that step.
