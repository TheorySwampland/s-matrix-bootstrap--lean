# Dispersive route

Date: 2026-11-15.

Status: exploratory partial result. This note does not construct an amplitude in the target class and does not prove a no-go theorem. The kernel identity, tail estimate, and sequence-level perturbation obstruction below have complete elementary derivations. The proposed functional completion remains conditional.

## Source

* [Tourkine–Zhiboedov, arXiv:2303.08839v1](../input/arxiv-2303.08839v1/source/dispersiveiterations.tex), §2, especially source labels `eq:mandelstam-eqn`, `eq:Phi-fixed-point`, `eq:doublespectraliter`, and `eq:t-channel-SD-iteration`; appendix `app:atkinsonproofd34`.
* [Gümüş–Leflot–Tourkine–Zhiboedov, arXiv:2601.22145v1](../input/arxiv-2601.22145v1/source/2PRR.tex), §2, source labels `eq:mandelstam-eqn`, `eq:eta-t-z1-def`, and `eq:LeadingLC`; §§6.2–6.3 and §6.6.
* [Wanders, “The role of the input in Roy's equations for pion-pion scattering,” arXiv:hep-ph/0005042](https://arxiv.org/abs/hep-ph/0005042), consulted at abstract level only. It supports the relevance of finite-energy response to high-energy absorptive input, not an existence theorem for the present all-spin class.

The local versions are the reference baseline. The newer paper's optional planar-cross support condition on multiparticle data is stronger than the four-point assumptions in the research problem; it must not be silently imposed on the target class.

## Existing mechanism

The spectral iteration separates a prescribed multiparticle input from the elastic double spectral density:

$$
\rho(s,t)=\rho_{\rm el}(s,t)+\rho_{\rm el}(t,s)+\rho_{\rm MP}(s,t).
$$

The elastic term is a quadratic Mandelstam functional of the single discontinuity. Its support begins at

$$
t_{\rm el}(s)=\frac{16s}{s-4}.
$$

Consequently its crossed image vanishes when the first variable is in the elastic interval. This is how imposing elastic unitarity and restoring crossing avoid an immediate conflict. The spin-zero equation is imposed separately. In a Froissart class one must also check the spin range in which Froissart–Gribov inversion is valid; the source's assertion of validity for $\operatorname{Re}J>0$ uses its particular Regge class.

There are three distinct missing ingredients when using this construction for the present goal:

1. A spectral representation and function space containing a forward $s\log^2s$ absorptive tail.
2. A fixed point with uniform control as energy and spin tend to infinity.
3. The inelastic inequalities above $s=16$.

The 2023 paper explicitly treats the third item as a condition to check after solving the iteration, not a guaranteed output (§2.2, around source lines 850–853 and 929–935). Its analytic contraction proof is for a zero-double-discontinuity toy model in $3<d<4$. The proof requires

$$
0<\mu<\min\left(\frac{d-3}{2},\frac{4-d}{2}\right),
$$

which degenerates at $d=4$. Its proposed four-dimensional regulator $h(x)$, with $x=4/s$, gives bounds depending on the regulator, and removing it is not justified by that contraction argument. This is explained in the appendix around source lines 3666–3697.

The 2026 construction has decaying spectral densities and a constant fixed-transfer Regge limit in its demonstrated 2PRR family. Its future-direction item beginning at source line 1958 identifies two subtractions and Froissart growth as an extension. These statements do not establish failure of every possible dispersive construction.

## Crossing subtraction identity

One must distinguish separately convergent channel integrals from a jointly defined crossing sum. Let $a=4/3$ and $s+t+u=3a$. Then

$$
K(x;s,t,u)
=\sum_{v\in\{s,t,u\}}\frac{v-a}{(x-a)(x-v)}
=\sum_{v\in\{s,t,u\}}\frac{(v-a)^2}{(x-a)^2(x-v)}.
$$

Indeed, for each $v$,

$$
\frac{v-a}{(x-a)(x-v)}
=\frac{v-a}{(x-a)^2}
+\frac{(v-a)^2}{(x-a)^2(x-v)},
$$

and the first terms sum to zero. Thus $K=O(x^{-3})$ on every compact set of Mandelstam variables. A common spectral function satisfying $|\rho(x)|\le Cx\log^2x$ gives a convergent joint integral $\int \rho(x)K(x)\,dx$, although the individual once-subtracted channel integrals generally diverge.

This is not a construction of the desired amplitude: a single spectral function gives angularly constant physical absorption, and exact elastic unitarity requires a nontrivial double spectral completion. The identity only prevents a mistaken argument that the displayed algebraic once-subtracted crossing sum, interpreted jointly, necessarily excludes a Froissart tail. The source's function spaces and separately evaluated channel expressions carry additional restrictions.

## Finite-energy effect of a distant tail

Here is an explicit estimate for a fixed-transfer crossing-even dispersive tail. This is a statement about the displayed operator; it does not assume that every amplitude in the target class has already been proved to admit this particular subtraction formula.

Fix $-T\le t\le0$ with $T<4$, set

$$
a_t=\frac{4-t}{2},\qquad \nu=s-a_t,
$$

and let $q(x,t)$ be an absorptive input satisfying $|q(x,t)|\le Cx\log^2x$ for $x\ge S$. Define

$$
H_S(\nu,t)=\frac{2\nu^2}{\pi}
\int_S^\infty
\frac{q(x,t)\,dx}
{(x-a_t)\big((x-a_t)^2-\nu^2\big)}.
$$

For $|\nu|\le R$, write $A=\max_{[-T,0]}|a_t|$ and choose $S\ge\max(2A,A+2R,2)$. Then

$$
x-a_t\ge\frac{x}{2},\qquad
\left|(x-a_t)^2-\nu^2\right|
\ge\frac34(x-a_t)^2,
$$

so

$$
|H_S(\nu,t)|
\le\frac{64CR^2}{3\pi}
\int_S^\infty\frac{\log^2x}{x^2}\,dx
=\frac{64CR^2}{3\pi S}
\big(\log^2S+2\log S+2\big).
$$

Thus the high-energy tail can remain asymptotically Froissart-sized while its explicitly subtracted contribution on a fixed low-energy compact set tends to zero as $S\to\infty$.

For an amplitude already satisfying the partial-wave inequalities, the needed fixed-negative-transfer estimate follows from positivity of the absorptive partial waves. In the problem's convention, with $\beta(s)=\sqrt{(s-4)/s}$,

$$
\operatorname{Im}A(s,t)
=\frac{2}{\beta(s)}
\sum_{\ell\ge0}(2\ell+1)\operatorname{Im}a_\ell(s)
P_\ell\!\left(1+\frac{2t}{s-4}\right).
$$

At physical $t$, $|P_\ell|\le1$ gives

$$
|\operatorname{Im}A(s,t)|\le\operatorname{Im}A(s,0).
$$

Together with the stated optical theorem and a Froissart upper bound this gives $|q(s,t)|\le Cs\log^2s$. For sufficiently large $s$, every fixed $t\in[-T,0]$ is physical. The partial-wave expansion is understood in its angular analyticity domain, or through convergent boundary limits.

The estimate says why a local elastic-completion strategy is plausible. It does not control subtraction functions, establish a crossing-compatible global reconstruction, or prove high-energy unitarity of the completed amplitude.

## High-spin obstruction to a small additive repair

Let the unitarity margin of one partial wave be

$$
g(a)=\operatorname{Im}a-|a|^2.
$$

For a correction $b$,

$$
g(a+b)=g(a)+\operatorname{Im}b
-2\operatorname{Re}(\overline a b)-|b|^2.
$$

A uniform bound $|b_\ell|\le\varepsilon$ cannot preserve all-spin positivity, because an analytic amplitude has $g(a_\ell)\to0$ as $\ell\to\infty$. For example, at one fixed energy take

$$
a_\ell=i\varepsilon e^{-\beta_H\ell},\qquad
b_\ell=\delta e^{-\beta_L\ell},
\qquad 0<\varepsilon<1,\quad\delta\ne0.
$$

The seed is inequality-unitary, but

$$
g(a_\ell+b_\ell)
=\varepsilon e^{-\beta_H\ell}
-\varepsilon^2e^{-2\beta_H\ell}
-\delta^2e^{-2\beta_L\ell}
$$

is negative for all sufficiently large $\ell$ whenever $2\beta_L<\beta_H$. This is an exact sequence-level counterexample to the proposed stability inference, not itself a crossing amplitude.

The relevant angular decay scale for a crossed-channel singularity at $t=q>0$ is

$$
\beta(q;s)=\operatorname{arccosh}\left(1+\frac{2q}{s-4}\right).
$$

If a completion introduces a real tail associated with the light threshold $q=4$, its square has exponential scale $2\beta(4;s)$. Solving

$$
\beta(q_{\rm el};s)=2\beta(4;s)
$$

gives, using $\cosh(2z)=2\cosh^2z-1$,

$$
q_{\rm el}
=16+\frac{64}{s-4}
=\frac{16s}{s-4}.
$$

This is precisely the elastic Landau curve in the Mandelstam equation. Algebraic prefactors in the large-spin expansion do not remove the exponential mismatch when the inequality of scales is strict.

A seed whose absorptive tail has a higher crossed threshold than $q_{\rm el}$ therefore cannot in general absorb a light real correction merely because the correction is small. The completion must also generate absorptive strength with the appropriate doubled angular scale. This explains the need for the nonlinear double spectral term in a delayed-onset/high-threshold construction.

A sufficient, though potentially restrictive, stability norm is a relative-margin norm. For instance, if

$$
|b_\ell(s)|\le\frac12\frac{g(a_\ell(s))}{1+2|a_\ell(s)|},
$$

then $g(a_\ell+b_\ell)\ge0$. To see this, use $0\le g(a)\le1/4$ in the unitarity disk and the preceding expansion to obtain

$$
g(a+b)\ge\frac12g(a)-\frac14g(a)^2\ge0.
$$

Where the seed margin vanishes this sufficient condition forces $b=0$, so it is suitable for preserving a strictly inelastic seed above threshold, not for producing the required elastic identity itself.

## Conditional fixed-point formulation

Suppose a crossing-compatible reconstruction of an elastic spectral correction $r$ has the form

$$
A=B+Lr,\qquad r=Q(A,A),
$$

where $B$ is a prescribed source with no low-energy absorption and $Q$ encodes the elastic discontinuity. Let $X,Y$ be Banach spaces such that

$$
\|Lr\|_Y\le L_0\|r\|_X,\qquad
\|Q(F,G)\|_X\le K\|F\|_Y\|G\|_Y.
$$

If $b=\|B\|_Y$ and $4KL_0b<1$, the map $r\mapsto Q(B+Lr,B+Lr)$ is a contraction on $\|r\|_X\le4Kb^2$. Indeed $\|B+Lr\|_Y\le2b$, the ball maps into itself, and the Lipschitz constant is at most $4KL_0b$.

The elementary contraction lemma is not the difficult part. What remains is to exhibit $X,Y,L,Q,B$ for which all of the following hold simultaneously:

* $B$ has a positive Froissart coefficient and the appropriate boundary regularity.
* The bounds are uniform in energy, angle, and spin, including crossed elastic strips and Landau thresholds.
* The correction preserves the forward $s\log^2s$ tail.
* The completed amplitude obeys the high-energy inelastic inequalities, with a tail argument that includes the light singularities generated by $Q$.

A norm on a finite physical-energy interval cannot by itself supply these properties. The Mandelstam functional evaluates crossed-channel discontinuities at arbitrarily large transfer, and a positive inelastic margin is not uniform in spin. The two complete estimates above isolate both sides of the problem: finite-energy dispersive forcing can be made small, while global partial-wave positivity remains sensitive to the completion's angular scale.

## Next direction

The most useful extension is a two-subtraction or explicitly crossing-grouped dispersive space with separate control of (a) the forward Froissart tail, (b) the elastic Landau contribution at its exact angular decay scale, and (c) the remaining inelastic partial-wave margin. The multiparticle input should be allowed to change sign; replacing its admissibility condition by positivity would import a known stronger obstruction that the research question deliberately excludes.

No numerical experiment is needed to establish the elementary statements in this note. A finite-grid experiment would be useful only after choosing such a weighted function space, because convergence on a grid would not test either the $s\to\infty$ tail or the large-spin margin demonstrated above.
