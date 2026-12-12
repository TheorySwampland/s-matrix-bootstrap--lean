# Seed absorption at finite energy

Date: 2026-11-15. Status: the delayed Froissart seed can be chosen to have nonnegative absorptive partial waves at every energy above its delayed threshold, by increasing the coefficient of the same explicit background. This closes the finite-energy **absorption-positivity** gap for that seed. It does not establish the quadratic inequalities near the delayed threshold or exact low-energy elastic unitarity. The derivation awaits separate independent review.

Use the notation and explicit functions of [the delayed-seed construction](delayed-seed.md). In particular,

$$
B_\kappa(s,t)=F_t(s,u)+F_u(s,t)+F_s(t,u)+\kappa G(s,t),
$$

$$
f(z)=\frac1{\sqrt T+\sqrt{T-z}},\qquad
G(s,t)=f(s)f(t)+f(t)f(u)+f(u)f(s).
$$

The logarithmic smearing has support $[A,A+1]$, where $A=T+1$. Its density is smooth on the real line and therefore flat at its support endpoints. The function $F_t$ contains $L(s)+L(u)-L(t+1)$; the function $F_s$ contains $L(t)+L(u)-L(s+1)$.

The concrete parameter window requested for the current construction is

$$
T=17,\qquad A=18,\qquad Y=\frac{144}{7}.
$$

The same argument works for arbitrary fixed $T>16$ and any finite upper energy $Y>A$.

## Positivity statement

Let $b_{\kappa,\ell}$ and $g_\ell$ be the problem-normalized partial waves of $B_\kappa$ and $G$. There exists a finite $\kappa$ such that

$$
\operatorname{Im}b_{\kappa,\ell}(s)
\ge\operatorname{Im}g_\ell(s)>0
\qquad(s>T,\ \ell\text{ even}),
$$

while odd partial waves vanish. Below $T$, the seed has zero absorptive part. If a different positive multiplicative constant in front of $g_\ell$ is desired, it can be obtained by further increasing $\kappa$.

For $s\ge Y=144/7$, the direct-channel sector argument in the delayed-seed note is already available. Indeed its angular constant term is bounded below by

$$
\log(s-A-1)\ge\log(Y-19)=\log(11/7)>0.
$$

One may take $h_*=\tfrac12\log(11/7)$. The existing proof controls all larger energies after choosing a finite background coefficient. Increasing that coefficient preserves the sector inequalities and uniform partial-wave boundedness, because $G$ itself has those properties on $[Y,\infty)$. It suffices to prove a uniform comparison on $(T,Y]$.

## Angular comparison lemma

For fixed $s$, write

$$
q_s=\frac{s-4}{2},\qquad t=q_s(z-1),\qquad
\mathcal P_{s,\ell}[R]=\frac14\sqrt{\frac{s-4}{s}}
\int_{-1}^1R(q_s(z-1))P_\ell(z)\,dz.
$$

Let $s$ range over a compact interval $I\Subset(4,\infty)$. Suppose $R_s(t)$ is holomorphic up to a right cut starting at $T$, its left cut starts at complementary transfer $A>T$, and it is uniformly bounded on the banked closure of a common family of slit ellipses. Assume its right-cut discontinuity satisfies

$$
|d_s(x)|\le C\sqrt{x-T},\qquad
d_s(x)=\frac{R_s(x+i0)-R_s(x-i0)}{2i},
\quad T<x<T+\delta,
$$

uniformly in $s$. Then

$$
|\mathcal P_{s,\ell}[R_s]|
\le K\mathcal P_{s,\ell}[f],
$$

for one finite $K$, every $s\in I$, and every $\ell\ge0$. The coefficients on the right are strictly positive. A common prefactor $\eta(s)$ in both the contour bound and the discontinuity bound gives the corresponding estimate with $K\eta(s)$ on the right.

To prove this, choose

$$
T<T_0<T_1<T_2<\min(T+\delta,A).
$$

A Cauchy contour around the slit ellipse with right transfer endpoint $T_2$ gives, inside it,

$$
R_s(t)=\frac1\pi\int_T^{T_2}\frac{d_s(x)}{x-t}\,dx+H_s(t).
$$

The small arc at $T$ vanishes by boundedness. The function $H_s$ is the outer-contour integral; it is holomorphic and uniformly bounded on the smaller ellipse with endpoint $T_1$. The contour is interpreted with its two bank limits at the point where it meets the cut. This representation does not require a separate Hölder estimate for a sharply truncated Cauchy transform.

The Stieltjes formula

$$
f(t)=\int_T^\infty\frac{w(x)}{x-t}\,dx,
\qquad w(x)=\frac{\sqrt{x-T}}{\pi x}
$$

shows that $|d_s(x)|/\pi\le CT_2w(x)$ on the local segment. Since

$$
\int_{-1}^1\frac{P_\ell(z)}{x+q_s-q_sz}\,dz
=\frac2{q_s}Q_\ell\!\left(1+\frac{x}{q_s}\right)>0,
$$

the local Cauchy term is bounded coefficientwise by $CT_2\mathcal P_{s,\ell}[f]$.

Put $\alpha_i(s)=\operatorname{arccosh}(1+T_i/q_s)$. The analytic remainder has coefficients bounded by $C_1e^{-\ell\alpha_1(s)}$, by polynomial approximation on its ellipse. Restricting the positive Stieltjes integral for $f$ to a fixed subinterval of $(T,T_0)$ gives

$$
\mathcal P_{s,\ell}[f]
\ge C_2\frac{e^{-\ell\alpha_0(s)}}{\sqrt{\ell+1}}.
$$

All constants are uniform on the compact energy interval. Since $\min_{s\in I}(\alpha_1-\alpha_0)>0$, the remainder-to-background ratio is bounded uniformly in $\ell$, including $\ell=0$. This proves the lemma. The same proof carries a common prefactor $\eta(s)$ through each step.

## Direct-channel absorption

Define the analytic angular absorptive function

$$
R_s(t)=\operatorname{Abs}_s F_t(s,4-s-t).
$$

For $T<s<A$, this function vanishes: the only physical $s$ cut of the direct term comes from $L(s)$, whose support starts at $A$. The same statement holds for the reflected term $F_u(s,t)$.

Now let $s\in[A,Y]$. The right angular cut of $R_s$ starts at $t=T$, through $\beta(t)$, $\gamma(\sqrt t)$, and $L(t+1)$; its left cut begins when $u=A$. Near the right threshold, the first two functions have square-root bank differences. The logarithmic term has

$$
\operatorname{Disc}L(x+1)
=-2\pi i\int_A^{x+1}\sigma(v)\,dv,
$$

which is $O((x-T)^N)$ for every fixed $N$ as $x\downarrow T$, by smoothness and flatness of $\sigma$. The other trajectory branch $\gamma(-\sqrt t)$ is regular there.

All remaining compositions in $F_t$ are analytic in bounded values of these ingredients: the secant denominators stay away from zero, $t^{-1/2}$ is regular near the positive number $T$, and the intercept derivative adds only bounded factors on these compact sets. Hence

$$
|\operatorname{Abs}_tR_s(x)|\le C\sqrt{x-T},
\qquad T<x<T+\delta,
$$

uniformly for $s\in[A,Y]$. The same explicit formula supplies a common bound on the required banked slit-ellipse closure. Smearing $L(s)$ makes the bounds uniform through both endpoints of its support; no derivative in $s$ is required here.

The comparison lemma therefore gives

$$
|\operatorname{Im}a_\ell[F_t](s)|
\le K_D\mathcal P_{s,\ell}[f],
\qquad A\le s\le Y.
$$

For even $\ell$, reflection doubles the left side's possible absolute bound, whereas

$$
\operatorname{Im}g_\ell(s)
=2\operatorname{Im}f(s)\,\mathcal P_{s,\ell}[f].
$$

Since $\operatorname{Im}f(s)=\sqrt{s-T}/s$ has a strictly positive minimum on $[A,Y]$, the direct pair obeys

$$
|\operatorname{Im}a_\ell[F_t+F_u](s)|
\le K_D'\operatorname{Im}g_\ell(s)
\qquad (T<s\le Y,\ \ell\text{ even}).
$$

The extension to $(T,A)$ is immediate because the direct absorptive part is zero there. This bound does not assert that the direct pair itself has positive coefficients during the partially opened logarithmic cut.

## Crossed-transfer absorption

Let

$$
C_s(t)=\operatorname{Abs}_s F_s(t,4-s-t).
$$

Its angular singularities arise only from $L(t)$ and $L(u)$, at complementary transfer $A$. Choose any fixed ellipse endpoint $b$ with $T<b<A$. On the compact family of these ellipses and for $T<s\le Y$,

$$
|C_s(t)|\le C\sqrt{s-T}.
$$

For $s$ near $T$, this follows from the square-root jumps of $\beta(s)$ and $\gamma(\sqrt s)$; the jump of $L(s+1)$ is flatter as above. The other branch, the factor $s^{-1/2}$, and the angular logarithms are regular. Away from $T$, uniform boundedness on the compact set absorbs division by $\sqrt{s-T}$. Thus the estimate is uniform down to the delayed threshold.

Analytic-ellipse decay for $C_s$ and the strictly nearer Stieltjes cut of $f$ now give

$$
|\mathcal P_{s,\ell}[C_s]|
\le K_C\sqrt{s-T}\,\mathcal P_{s,\ell}[f],
\qquad T<s\le Y.
$$

This is also the prefactor version of the comparison lemma, with no local right-cut contribution below $b$. Since $\sqrt{s-T}=s\operatorname{Im}f(s)$ and $s\le Y$, it follows for even waves that

$$
|\operatorname{Im}a_\ell[F_s](s)|
\le K_C'\operatorname{Im}g_\ell(s).
$$

The common square-root factor is essential: an absolute bound independent of $s-T$ would not control the ratio at the delayed threshold.

## Background coefficient and margin

Combining the direct and crossed bounds supplies a finite $K_{\rm fin}$ such that

$$
\left|\operatorname{Im}a_\ell[F_t+F_u+F_s](s)\right|
\le K_{\rm fin}\operatorname{Im}g_\ell(s)
\qquad (T<s\le Y,\ \ell\text{ even}).
$$

Choose $\kappa\ge K_{\rm fin}+1$ and also large enough for the already established high-energy comparison. Then $\operatorname{Im}b_{\kappa,\ell}\ge\operatorname{Im}g_\ell$ on the whole interval $s>T$. Both the strictly positive Froissart coefficient and the delayed analytic cuts are unchanged by increasing this background coefficient; $G$ is asymptotically subleading.

For later estimates, the background gives an explicit compact-energy high-spin lower bound. On $T<s\le Y$,

$$
\operatorname{Im}g_\ell(s)
\ge c\sqrt{s-T}\,(\ell+1)^{-2}
\exp\!\left[-\ell\operatorname{arccosh}
\left(1+\frac{2T}{s-4}\right)\right]
\qquad(\ell\text{ even}).
$$

To obtain it, restrict the Stieltjes integral to $T<x<T+c_0/(\ell+1)$. Its density contributes $(\ell+1)^{-3/2}$; the elementary lower bound for $Q_\ell$ contributes $(\ell+1)^{-1/2}$. On this short interval the change in its exponential argument is uniformly $O((\ell+1)^{-1})$. The other normalization factors stay bounded above and below because $s$ ranges over a compact interval separated from $4$.

## Limitation

The conclusion is all-spin absorptive positivity of the seed. It is compatible with the absence of seed absorption on $4<s<T$. A nonzero real seed wave at those energies still violates $\operatorname{Im}a\ge|a|^2$ before nonlinear completion. Near $T$ the reference absorptive margin vanishes as $\sqrt{s-T}$. For any wave whose real threshold limit is nonzero, an energy-independent positive rescaling alone cannot enforce the quadratic inequality arbitrarily close to that threshold.

The nonlinear completion must generate the light cut at $4$, enforce exact elastic unitarity, and control its real partial waves and high-spin contribution. The present result removes a possible first-order sign obstruction above $T$ and supplies a quantitative positive reference margin; it does not solve those remaining equations.
