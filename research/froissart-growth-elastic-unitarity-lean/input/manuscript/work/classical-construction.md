# Classical construction route

Date: 2026-11-15. Status: exploratory deduction; the proposition remains unresolved. The calculations below isolate requirements for an elastic correction of a growing seed. They do not construct an admissible amplitude or prove a general obstruction.

## Source map

The reference is the pinned [Kupsch source](../input/arxiv-0801.4871v3/source/main.tex), arXiv:0801.4871v3.

* Section 4.2, equations `el-4`–`el-15`, gives the quadratic Mandelstam map and its established small-norm construction. The norm in `el-7`–`el-8` and the unsubtracted reconstruction are designed for decreasing spectral data.
* Section 4.1, equations `a1`–`a6`, describes the extension to one subtraction and the strongest established positive-spectral exact-elastic construction, with forward growth $s(\log s)^{-3}$.
* Section 5.1, equations `lin1a`–`lin5`, gives the linear sector inequalities used for the growing inequality-unitary constructions. The paragraph immediately following `lin5` says these stronger inequalities are incompatible with the double-spectral region imposed by elastic unitarity.
* Section 5.3, equations `f1`–`f13`, constructs the crossing-trajectory seed with Froissart growth, then adds a positive-spectral background to obtain crossing and inequality unitarity.
* Section 6, before Section 6.1, states that the fixed-point construction has not been extended to double poles or crossing trajectories/cuts. Section 6.1, immediately before the discussion of Watson–Sommerfeld transforms, states that inserting an ordinary Regge seed into the simpler map requires $\operatorname{Re}\alpha(t)<1$ for $t\le16$ and can make the generated background dominate the physical asymptotics.
* Section 6.2 explains the separate unresolved problem of proving all-energy partial-wave positivity for the simple-pole exact-elastic solutions. Its Lemma 1, equation `rel14`, shows why the positive-residue argument used for inequality-unitary seeds fails: the elastic residue develops a negative discontinuity proportional to $(t-4)^{\alpha(4)+1/2}\log(t-4)$ near threshold.

The section numbers above count the introduction as Section 1, as in the source. Source labels are included to avoid ambiguity in other renderings.

## First-order elastic constraint

Suppose a family of amplitudes has an expansion

$$
A_\varepsilon=\varepsilon B+\varepsilon^2 C+o(\varepsilon^2)
$$

uniformly on compact physical integration intervals, so its partial waves have the corresponding expansion $a_{\ell,\varepsilon}=\varepsilon b_\ell+\varepsilon^2 c_\ell+o(\varepsilon^2)$. Exact elastic unitarity gives

$$
\operatorname{Im}b_\ell(s)=0,
\qquad
\operatorname{Im}c_\ell(s)=|b_\ell(s)|^2,
\qquad 4<s<16.
$$

This follows by equating the coefficients of $\varepsilon$ and $\varepsilon^2$ in $\operatorname{Im}a=|a|^2$. Consequently, simply scaling a generic inequality-unitary Kupsch amplitude and adding an $O(\varepsilon^2)$ correction cannot work: its order-$\varepsilon$ elastic absorptive part must first be removed. An $O(\varepsilon)$ correction is not excluded, but its effects cannot be dismissed as a second-order error.

A possible bypass is to build the seed with every channel cut beginning at $T>16$. It is then real on the elastic physical region. This is compatible with the required analytic domain, which permits the discontinuity to vanish on part of a cut. The problem only requires the inequality above 16; it does not require strictly positive particle production immediately above 16.

Moving thresholds in the explicit seed formulas deserves investigation. It is not achieved by an affine rescaling of an already constructed amplitude. A common affine map $x'=a x+b$ preserves $s'+t'+u'=4$ only when $4a+3b=4$. Raising its threshold to $T>4$ requires $a<1$ and $b>0$, so physical forward scattering $t=0$ maps to positive transfer $t'=b$. For the crossing-trajectory seed, that evaluates a superlinear nonphysical asymptotic instead of the desired forward asymptotic.

## Elastic circle and the linear sector

There is an elementary low-energy manifestation of the conflict with the linear sector. Suppose a continuous partial wave on $[4,16]$ satisfies $a(4)=0$, exact elastic unitarity, and $|\operatorname{Re}a|\le c\operatorname{Im}a$ for one finite constant $c$. Writing $r=|a|$ gives $\operatorname{Im}a=r^2$ and

$$
r^2=r^4+(\operatorname{Re}a)^2\le(1+c^2)r^4.
$$

Thus either $r=0$ or $r\ge(1+c^2)^{-1/2}$. Continuity from threshold forces $a=0$ throughout the interval. The same argument applies separately to every partial wave. A nontrivial exact-elastic construction therefore cannot preserve the seed's uniform linear sector all the way to threshold.

This lemma does not exclude a linear sector restricted to sufficiently large energies. The stronger high-energy incompatibility discussed by Kupsch uses the double-spectral support and should not be replaced by this simpler argument.

## A sufficient weighted correction estimate

Let a seed partial wave $b$ obey $|b|\le B$ and $|b|^2\le M y$, where $y=\operatorname{Im}b\ge0$. Let $a=\varepsilon b+d$ and suppose

$$
|d|\le K\varepsilon^2 y.
$$

For the unitarity defect $D(a)=\operatorname{Im}a-|a|^2$, direct expansion gives

$$
\begin{aligned}
D(a)
&=\varepsilon y-\varepsilon^2|b|^2+\operatorname{Im}d
 -2\varepsilon\operatorname{Re}(b\overline d)-|d|^2\\
&\ge\varepsilon y\bigl[1-M\varepsilon-K\varepsilon(1+2B\varepsilon)-K^2B\varepsilon^3\bigr].
\end{aligned}
$$

The last step uses $0\le y\le B$. A sufficiently small $\varepsilon$, chosen independently of energy and spin, proves all the inelastic inequalities. At $y=0$ the assumptions force both $b$ and $d$ to vanish.

The useful point is the required weight. A bound $\sup_{s,\ell}|d_\ell(s)|=O(\varepsilon^2)$ alone does not imply unitarity: the seed's margin tends to zero in the large-spin tail. The displayed relative estimate is sufficient, not necessary, and may be too strong for a successful construction because the correction introduces nearer crossed-channel singularities. A weaker estimate can separately control the negative part of $\operatorname{Im}d$, the cross term, and $|d|^2$ against the actual margin.

## Growth generated by the Mandelstam map

The high-threshold bypass does not put the seed into the established small-norm space. The following conditional estimate makes that issue precise without claiming that every seed satisfies its sign hypothesis.

Fix a compact interval $I\Subset(4,16)$. Let real seed absorptive data $F_x(v)$ satisfy

$$
F_x(v)\ge0\quad(v\ge4),
\qquad
F_x(v)\ge c v^p\quad(v\ge V),
\qquad x\in I,
$$

for uniform $c,V>0$ and $p>1$. Define the first quadratic image

$$
Q_x(t)=\int_4^\infty\!dt_1\int_4^\infty\!dt_2\,
K(x,t,t_1,t_2)F_x(t_1)F_x(t_2)
$$

with the physical-support Mandelstam kernel in `el-5`. Then for sufficiently large $t$,

$$
Q_x(t)\ge c' t^p\log t,
\qquad x\in I.
$$

To see this, choose $0<d_1<d_2<\min_{x\in I}(x-4)/4$ and integrate only over

$$
t^{1/3}\le t_1\le t^{2/3},
\qquad
d_1t/t_1\le t_2\le d_2t/t_1.
$$

Both integration variables tend to infinity, while $t_1+t_2=o(t)$ and $t_1t_2/t\in[d_1,d_2]$. The discriminant in `el-5` is bounded above and below by positive multiples of $t^2$, so $K\asymp t^{-1}$ on this region, uniformly in $x$. The product of data is at least $c^2(d_1t)^p$, and the region has area proportional to $t\log t$. Positivity elsewhere permits the restriction of the integral and proves the lower bound. Without the global sign hypothesis this proves a positive contribution from the displayed region, not a lower bound for the full quadratic integral.

In particular, this image cannot be reconstructed by the positive unsubtracted or once-subtracted formulas `a1` or `a2`: their large-$y$ integrands contain $Q_x(y)/y$ and $Q_x(y)/y^2$, respectively, and diverge when $p>1$. For factorized data $v^p(\log v)^q$, the same region instead contributes $t^p(\log t)^{2q+1}$; when all data are nonnegative and have that lower bound, this is again a lower bound. The logarithm is the elementary origin of the familiar singularity-order problem in the elastic iteration.

The shifted Froissart seed has a growing branch $1+\lambda\gamma(\sqrt{x})>1$ at positive $x<T$, provided $\gamma(\sqrt{x})>0$. This makes the estimate a relevant diagnostic, but verification of the complete seed's sign for every $v$ is still required before applying the lower bound to it. The estimate rules out a direct import of the positive, at-most-once-subtracted contraction. It does not exclude a construction with further subtractions, complex trajectories, cancellations, or modified inelastic spectral data.

## Angular-momentum diagnostic

In the simplified Mellin equation `rel9`, the elastic condition takes the form

$$
\operatorname{Abs}_x f(x,\nu)
=C(x,\nu)a(x+i0,\nu)a(x-i0,\nu),
$$

where $C$ is nonzero at the relevant real poles. If the upper and lower boundary amplitudes have a common real pole of order $m$ with nonzero leading coefficient, and the background is holomorphic there, the left side has order at most $m$, while the right side has order $2m$. Such an unchanged pole is impossible. This is an order-counting diagnostic for the meromorphic representation, not a theorem for arbitrary amplitudes in $\mathcal A_K$.

The original crossing-trajectory seed uses $\alpha_\pm(x)=1+\lambda\gamma(\pm\sqrt{x})$ with $\gamma$ cut only on $[2,\infty)$. Its minus branch remains real on $4<x<16$. A correction that retains that branch unchanged and holomorphic in the elastic variable cannot solve the pole condition. In the actual Froissart construction, integration over $\lambda$ produces cuts, so the pole-counting statement applies directly only before that integration; the cut discontinuity requires its own equation.

One analytic input worth exploring is

$$
f(\xi)=\frac{\xi}{2+\sqrt{4-\xi^2}},
\qquad
\gamma(\xi)=a f(\xi)+b f(\xi)^2,
\qquad 0<2b<a,\quad a+b<1.
$$

The branch is chosen with $\sqrt{4-\xi^2}=2$ at $\xi=0$. The function $f$ maps the doubly slit plane to the unit disk; hence $|\gamma|<1$. For $\xi=i\tau$, writing $f(i\tau)=ir$ gives $\gamma(i\tau)=-br^2+iar$, which supplies both damping and opposite complex trajectories at negative transfer. For $x>4$, writing $f(\sqrt{x}+i0)=p+iq$ gives imaginary parts $(a+2bp)q$ and $(-a+2bp)q$ for $\gamma(\sqrt{x})$ and $\gamma(-\sqrt{x})$, respectively. Both branches now have an elastic discontinuity.

This explicit input is not an elastic solution. In particular, its generic square-root threshold discontinuity fails the required Regge threshold law $\operatorname{Im}\alpha(x+i0)\sim(x-4)^{\alpha(4)+1/2}$. It only illustrates that the two-branch analytic geometry can be modified without immediately losing the forward-shrinkage mechanism; the threshold law and residue equations still have to be solved.

## Next calculation

The most useful continuation is to formulate an elastic map for the full spectral measure of the crossing trajectories, with a seed whose cuts start above 16, and allow that measure to change. A viable estimate must control the forward amplitude and the inelastic margin uniformly while allowing substantial changes at positive nonphysical transfer. Keeping the seed's entire Regge data fixed is unnecessarily restrictive, but treating the generated term as uniformly small in the known decreasing norm is unsupported. No all-energy positivity estimate or contraction in a suitable replacement space has been obtained here.
