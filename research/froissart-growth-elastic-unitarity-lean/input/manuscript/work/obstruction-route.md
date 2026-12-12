# Obstruction route

Status: partial analytic result, 2026-11-15. These arguments do not decide the proposition. The finite-spin exclusion and moment bounds below are derived directly in the problem's normalization; they have not received a separate independent review.

## Scope

The authoritative question is [Physics Atlas #61](../input/61-froissart-growth-elastic-unitarity.md). The full [entry](../ENTRY.md) and [source description](../input/README.md) were read. No inconsistency was found between the stated Mandelstam domain, the uniform polynomial growth bound, the local boundary Hölder condition, and exact low-energy elastic unitarity. This is a failure to find an immediate obstruction, not a proof that a nonzero amplitude with the desired growth exists.

The notation used below is

$$
F_s(t)=\operatorname{Im}A(s+i0,t),\qquad
y_\ell(s)=\operatorname{Im}a_\ell(s),\qquad
W(s)=\sum_{\ell\text{ even}}(2\ell+1)y_\ell(s).
$$

For real $s>4$ and $-s<t<4$, the boundary absorptive part is real and holomorphic as a function of $t$ before restricting to the real axis. More precisely, use $(A(s+i0,t)-A(s-i0,t))/(2i)$ for complex $t$. The local uniform bound inherited from the global polynomial bound and the prescribed boundary limits gives this holomorphy by normal-family convergence. The Legendre expansion converges in every smaller ellipse inside the nearest $t$- and $u$-channel threshold. In particular, termwise evaluation and differentiation at $t=0$, and evaluation at $0<t<4$, are legitimate.

The expansion and optical theorem give

$$
F_s(t)=2\sqrt{\frac{s}{s-4}}
\sum_{\ell\text{ even}}(2\ell+1)y_\ell(s)
P_\ell\!\left(1+\frac{2t}{s-4}\right),
\qquad
\sigma_A(s)=\frac{16\pi}{s-4}W(s).
$$

Both elastic and inelastic unitarity imply $0\le y_\ell\le1$. None of the moment estimates below needs the exact equality separately.

## Finite-spin exclusion

**Claim.** Suppose an amplitude in the stated analytic and crossing class obeys exact elastic unitarity on a nonempty open interval $I\subset(4,16)$. If its absorptive part is a polynomial of uniformly bounded degree $L$ in the scattering angle for all $s\in I$, then the amplitude vanishes identically.

**Derivation.** Orthogonality gives $\operatorname{Im}a_\ell(s)=0$ for every $\ell>L$ and $s\in I$. Exact elastic unitarity therefore gives $a_\ell(s)=0$ there. The full boundary amplitude, not merely its absorptive part, is a polynomial of degree at most $L$ in $t$ on the physical angular interval.

Choose a smaller energy interval and a common open real $t$ interval lying in its physical angular ranges. The preceding boundary holomorphy in $t$ implies that the boundary value of $\partial_t^{L+1}A$ is zero there. For each fixed real $t$ in that common interval, this derivative is holomorphic on the upper $s$ half-neighborhood, continuous to the interval, and has zero boundary values. Schwarz reflection extends it through the interval and the identity theorem makes it zero. The identity theorem in $t$, followed by analytic continuation in the connected Mandelstam domain, gives

$$
\partial_t^{L+1}A=0.
$$

Crossing under $s\leftrightarrow t$ also gives $\partial_s^{L+1}A=0$. On a Euclidean polydisk these two identities make $A$ a bivariate polynomial, of degree at most $L$ in each variable. Analytic continuation identifies $A$ with this polynomial throughout its domain. Hermitian analyticity makes its coefficients real. It consequently has zero absorptive part on the real physical region. Elastic unitarity now sets every partial wave to zero on $I$, and polynomial uniqueness gives $A=0$.

**Consequence.** A crossing-symmetric single-variable ansatz

$$
A(s,t)=F(s)+F(t)+F(u)+P(s,t,u)
$$

with Hermitian-analytic $F$ having only the prescribed right cut and a real crossing-symmetric polynomial $P$ cannot give a nonzero exact-elastic solution. In the elastic physical region only $F(s)$ has an absorptive part, so that absorptive part is independent of angle. The result also excludes a literal finite partial-wave cutoff on any open elastic energy interval. A finite numerical projection can still approximate an amplitude; it cannot certify the exact all-spin condition by setting the remaining waves to zero.

There is related historical literature: A. P. Balachandran, [“Uniqueness of the Partial-Wave Amplitudes,” Phys. Rev. 132, 894 (1963)](https://doi.org/10.1103/PhysRev.132.894). Its abstract states uniqueness from all but finitely many partial waves under crossing, or under an elastic crossed-channel hypothesis. The proof above is included to make the precise application to the present boundary class explicit; no claim of novelty is made.

## Forward moment bound

Set

$$
M(s)=\sum_{\ell\text{ even}}(2\ell+1)\ell(\ell+1)y_\ell(s).
$$

At fixed $W$, this moment is minimized by filling the lowest even angular momenta first, because $\ell(\ell+1)$ increases with $\ell$ and each occupation lies in $[0,1]$. Fill $N$ even spins, $\ell=0,2,\ldots,2N-2$. Their total capacity and moment are

$$
W_N=N(2N-1),\qquad M_N=W_N(W_N-1).
$$

The next shell has cost per unit occupation

$$
(2N)(2N+1)=W_N+W_{N+1}-1.
$$

Thus if $W_N\le W\le W_{N+1}$, the exact minimum is

$$
M_{\min}(W)
=W(W-1)+(W-W_N)(W_{N+1}-W)
\ge W(W-1).
$$

The same formula includes $N=0$, $0\le W\le1$, where the exact minimum is zero. Since $P_\ell'(1)=\ell(\ell+1)/2$, whenever $F_s(0)>0$ this proves

$$
\boxed{
\frac{\partial_tF_s(0)}{F_s(0)}
=\frac{M(s)}{(s-4)W(s)}
\ge\frac{\sigma_A(s)}{16\pi}-\frac{1}{s-4}.
}
$$

For a putative amplitude with $\sigma_A(s)\ge c_-\log^2s$, the forward logarithmic slope must therefore diverge at least as $c_-\log^2s/(16\pi)$. In particular the normalized analytic profiles $F_s(t)/F_s(0)$ cannot be locally uniformly bounded on any fixed complex neighborhood of $t=0$: such boundedness would give a uniform derivative bound by Cauchy's estimate. Uniform convergence to a fixed analytic profile near $t=0$ is excluded as well.

This is a slope statement. It does not by itself determine a complete physical diffraction profile or prove a particular width for every definition of a diffraction cone. The fixed-profile contradiction already follows from inequality unitarity and does not settle the extra elastic-unitarity problem.

## Higher moment and Regge restriction

The occupation argument extends to every fixed integer $k\ge1$. The exact derivative is

$$
\left.\partial_t^kP_\ell\!\left(1+\frac{2t}{s-4}\right)\right|_{t=0}
=\frac{(\ell+k)!}{(\ell-k)!\,k!\,(s-4)^k}
\quad(\ell\ge k),
$$

and it is zero for $\ell<k$. This cost increases with $\ell$, so filling the lowest even spins again minimizes the derivative at fixed $W$. If the last occupied shell has spin $L$, then $L=\sqrt{2W}+O(1)$. For fixed $k$ the minimum weighted numerator satisfies

$$
\sum_{\ell\text{ even}}(2\ell+1)
\frac{(\ell+k)!}{(\ell-k)!}\,y_\ell
\ge
\frac{(2W)^{k+1}}{2(k+1)}
\left(1+O_k(W^{-1/2})\right).
$$

Here the inequality denotes a lower bound with a relative error tending to zero; it follows by summing the degree-$2k$ shell cost through the filled shells and allowing the final fractional shell. Consequently

$$
\boxed{
\frac{\partial_t^kF_s(0)}{F_s(0)}
\ge
\frac{1+o_k(1)}{k!(k+1)}
\left(\frac{\sigma_A(s)}{8\pi}\right)^k,
\qquad W(s)\longrightarrow\infty.
}
$$

For $k=1$ this reproduces the leading term of the exact preceding inequality. The target therefore requires a hierarchy of derivatives growing at least as $\log^{2k}s$ relative to the forward absorptive part, for every fixed $k$.

This excludes a useful restricted class of high-energy descriptions. Suppose, on a fixed complex neighborhood of $t=0$, that

$$
F_s(t)=\sum_{j=1}^{J}
s^{\alpha_j(t)}(\log s)^{q_j}\beta_j(t)+R_s(t),
$$

where $J$ is finite, $\alpha_j$ and $\beta_j$ are analytic and independent of $s$, the real exponents $q_j$ are fixed, and $\operatorname{Re}\alpha_j(0)\le1$. Put $Q=\max_jq_j$. Differentiating $k$ times at zero gives an $O_k(s\log^{Q+k}s)$ bound for the finite sum, because each differentiation of $s^{\alpha_j(t)}$ supplies at most one factor of $\log s$.

Choose an integer $k>\max(0,Q-2)$. If the remainder obeys the explicit differentiated estimate

$$
\partial_t^kR_s(0)=o\!\left(s\log^{2k+2}s\right),
$$

then the ansatz predicts $\partial_t^kF_s(0)=o(s\log^{2k+2}s)$. The target and the moment inequality instead give $\partial_t^kF_s(0)\ge c_k s\log^{2k+2}s$ for some $c_k>0$ at all sufficiently large energies. This is a contradiction.

Thus a finite family of analytic Regge trajectories with intercepts of real part at most one, finite logarithmic orders, and the stated control after differentiation cannot support the target. This includes a single analytic trajectory with forward behavior $s\log^2s$. The higher-moment argument also covers finite sums whose residues vanish at $t=0$, concealing higher powers of $\log s$ in the forward value. It does not exclude an infinite accumulation of Regge structures, nonuniform asymptotics in $t$, intercepts outside the stated restriction, or a remainder carrying the necessary derivatives. No differentiation of a merely pointwise asymptotic statement has been assumed.

## Positive-transfer growth

The same occupation constraint gives a useful direct version of the polynomial-growth implication. Suppose along an unbounded sequence of energies

$$
\sigma_A(s)\ge c\log^2s,\qquad c>0.
$$

Fix $0<t<4$ and $0<\varepsilon<1$. Define

$$
W_0(s)=\frac{c(s-4)}{16\pi}\log^2s.
$$

Choose an even integer $L(s)$ so that the capacity of even spins below $L(s)$ is at most $(1-\varepsilon)W_0(s)$, with

$$
L(s)=\sqrt{2(1-\varepsilon)W_0(s)}+O(1).
$$

At least $\varepsilon W_0(s)$ of the occupation weight then lies at spins at least $L(s)$. For $z>1$, $P_\ell(z)$ increases with $\ell$, so

$$
F_s(t)\ge2\sqrt{\frac{s}{s-4}}\,
\varepsilon W_0(s)P_{L(s)}\!\left(1+\frac{2t}{s-4}\right).
$$

Write $1+2t/(s-4)=\cosh\eta(s)$, where $\eta(s)=2\sqrt{t/(s-4)}(1+O(s^{-1}))$. The integral representation

$$
P_L(\cosh\eta)
=\frac1\pi\int_0^\pi(\cosh\eta+\sinh\eta\cos\theta)^L\,d\theta
$$

gives, for $0<\eta\le1$ and $L\eta\ge1$, a lower bound of the form

$$
P_L(\cosh\eta)\ge C_0\frac{e^{L\eta}}{\sqrt{L\eta}},
$$

with an absolute constant $C_0>0$. To see this, restrict the integral to $0\le\theta\le(L\eta)^{-1/2}$ and use $\cos\theta\ge1-\theta^2/2$; on that interval the logarithm of the integrand base is at least $\eta-C_1\eta\theta^2$. In the present scaling $L\eta$ is a positive constant times $\log s$.

It follows along the same energy sequence that

$$
F_s(t)\ge
s^{\,1+\sqrt{(1-\varepsilon)ct/(2\pi)}+o(1)}.
$$

The global hypothesis $|A(s,t)|\le C(1+|s|+|t|)^n$ gives $F_s(t)\le C_t s^n$ on this boundary. Letting $\varepsilon\downarrow0$ therefore implies

$$
c\le\frac{2\pi(n-1)^2}{t}
$$

when $n>1$. Since this argument applies to every sequence with the specified lower value and every $t<4$, it yields

$$
\boxed{
\limsup_{s\to\infty}\frac{\sigma_A(s)}{\log^2s}
\le\frac{\pi}{2}(n-1)^2,
\qquad n>1.
}
$$

For $n\le1$, the forward polynomial bound itself gives a zero limsup. The coefficient above is tied to the problem's precise normalization, even-spin restriction, and chosen polynomial exponent; it is not a claim about the sharp Froissart–Martin coefficient. Since the exponent $n$ is existential and can be enlarged, this is fully compatible with a positive logarithm-squared coefficient. It does show directly that the finite-upper-limsup part of the target follows from the class assumptions. The substantive missing condition is a strictly positive lower liminf.

## Remaining obstruction

[Kupsch §3.2](../input/arxiv-0801.4871v3/source/main.tex) excludes growing cross sections under an additional globally positive double spectral function. This hypothesis is absent here. [Kupsch §3.3](../input/arxiv-0801.4871v3/source/main.tex) and [Martin–Richard equations (3)–(9)](../input/arxiv-hep-ph0103283v1/source/hel.tex) explain the Gribov conflict between factorized asymptotics continued across the elastic transfer cut and the continued elastic convolution. The forward-only lower bound does not impose that factorization.

The conclusions above require a candidate to have infinitely many elastic waves, a nontrivial angular scaling regime, and sufficient nonphysical growth to support its forward weight. They leave room for an amplitude with sign-changing double spectral density and a shrinking angular scale. Neither the positive-transfer bound nor boundary uniqueness upgrades these conditions to a contradiction. The main unresolved step remains simultaneous control of exact elastic completion, crossing, and all-energy/all-spin inelastic inequalities while retaining a positive high-energy coefficient.
