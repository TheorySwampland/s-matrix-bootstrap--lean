# Coupled elastic map with a fixed spectral majorant

Date: 2026-11-15. Status: assembled small-coupling construction, pending independent review. The explicit operators below form a contraction for the double spectral unknown, with the S-wave lift solved inside the map. The fixed point has crossing, the required analytic and boundary structure, exact elasticity through the delayed seed threshold, a positive Froissart coefficient, and the finite-energy inequalities described below. High-energy quadratic inequalities require the separate margin argument; they are not a consequence of this contraction.

The construction uses [the seed](delayed-seed.md), [its finite-energy positivity](seed-finite-energy.md), [the filter](conformal-spectral-filter.md), [the crossing reconstruction](filtered-reconstruction.md), [the weighted regularity estimate](weighted-regularity.md), and [the S-wave equation](elastic-low-wave.md). The invariant-cone step uses the geometry and estimates in [elastic-phase.md](elastic-phase.md) and the finite-energy argument developed separately. No globally positive double spectral function is imposed: the heavy compensator remains signed.

## Fixed parameter

Use

$$
T=17,\qquad H=\frac{35}{2},\qquad L=18,
\qquad [R_1,R_2]=[18.5,20],\qquad Y=\frac{144}{7}.
$$

The exact elastic identities will be imposed through $T$, which is stronger than their required interval through 16. The auxiliary unknown extends through $H>T$ to control the cutoff defect. Put

$$
Y_H=\frac{16H}{H-4}=\frac{560}{27}>Y,
\qquad c=19.25,\quad d=0.75,
$$

$$
r(x)=\exp\!\left[-\operatorname{arcosh}\frac{c-x}{d}\right],
\quad r_0=r(0),\quad
p(x)=q_0+\kappa\log\frac{r(x)}{r_0},
\quad q_0=0.98,\quad\kappa=0.1.
$$

Then $p(4)\simeq1.003316>1+2g=1.001$ for the seed's $g=1/2000$, while $p(L)\simeq1.263935$ and the heavy amplification exponent is $P_0\simeq1.373796<2$. Fix $P$ with $P_0<P<2$, for example $P=3/2$, and choose $0<\mu<1/4$, $\beta>1$. Values $\mu=1/8$, $\beta=2$ suffice.

Enlarge the seed's existing positive background coefficient once more, if necessary, so that

$$
B(s,t)\ge b_*>0
\qquad(4\le s\le T,\quad4-s\le t\le0).
$$

This is possible because the background $G$ is strictly positive on this compact set, while the other seed terms are bounded and real there. It preserves the positive Froissart coefficient and all previously established seed inequalities. This extra choice is useful for a later strictly positive threshold floor; it is not needed for the contraction itself.

## Actual Banach space

Let $z=\log(y/4)$, $h(z)=(1+z)^{-\beta}$, and set

$$
W(x,y)=y^{p(x)}h(\log(y/4)).
$$

The unknown is a real core density $q(x,y)$ on $4\le x\le H$, $y\ge4$. Its deweighted profile $f(x,z)=q(x,4e^z)/W(x,4e^z)$ belongs to

$$
\mathcal B=C^\mu_z\bigl(C^\mu_x([4,H])\bigr),
$$

where the $z$ seminorm is taken for $|z-z'|\le1$ and the supremum over the full half-line is included. Equivalently, the norm includes the separate Hölder seminorms and the rectangular mixed-increment seminorm. Require the closed support condition

$$
q(x,y)=0\quad\text{when}\quad y\le\frac{16x}{x-4},
$$

with $q(4,y)=0$. These conditions define a closed real Banach subspace $\mathcal X$ of $\mathcal B$. In particular every row is identically zero for $y<Y_H$.

The input discontinuities of the quadratic kernel do not need this support condition. They use the corresponding weighted mixed space on $[4,H]\times[4,\infty)$ without support restriction. The physical logarithmic transfer coordinate is used for the norm. When applying the kernel theorem, pass first to separate Hölder estimates in the threshold-centered rapidity coordinate. The kernel then regains mixed control directly in the physical coordinate. No general invariance of an arbitrary mixed Hölder function under an $x$-dependent coordinate change is assumed.

## Fixed-ball majorant and buffer

Fix a radius coefficient $R>0$, to be chosen below, and work on $\|q\|_{\mathcal X}\le R\varepsilon^2$. Choose a smooth nonnegative energy cutoff $\chi$ which vanishes near $Y$ and equals one for $y\ge Y_H$. For each row, define a deweighted light extension by

$$
\widetilde f_y(x)=
\begin{cases}
f_y(x),&4\le x\le T,\\
f_y(T)+M R\varepsilon^2\chi(y)(x-T)^\mu,&T<x\le H,
\end{cases}
$$

where $M\ge1$ is fixed. Beyond $H$, continue its endpoint value using a fixed nonnegative smooth cutoff equal to one at $H$ and vanishing before $L$. Finally add

$$
\Lambda R\varepsilon^2\chi(y)\psi(x),
$$

where $\psi\ge0$ is a fixed smooth bump supported in $(H,L)$. The constant $\Lambda$ is chosen large enough for the phase estimate below. The actual light density is

$$
\sigma_y(x)=W(x,y)\widetilde f_y(x).
$$

On the cone $q\ge0$ for $x\le T$, this entire light density is nonnegative. For $T<x\le H$, it majorizes the unknown:

$$
\sigma_y(x)\ge q(x,y).
$$

Indeed the ball controls $|f_y(x)-f_y(T)|$ by $R\varepsilon^2(x-T)^\mu$ wherever the unknown can be nonzero, and there $\chi=1$. Where $\chi<1$, the support condition makes the unknown zero. On $x\le T$ the actual density equals $q$ exactly.

All source terms in this majorant are fixed once $R,\varepsilon$ are fixed. Its dependence on the unknown is affine and bounded in the mixed norm. This avoids a functional-analytic defect of using the variable amplitude $\|f_y\|_{C^\mu_x}$: although a norm is pointwise Lipschitz, that fact alone does not make its composition locally Lipschitz in the full $C^\mu_z(C^\mu_x)$ norm. No such composition claim is needed here.

The positive buffer can dominate the whole ball. After the conformal change of variable used in [the phase note](elastic-phase.md), the Hilbert part of the core and its extension is bounded by $C R\varepsilon^2$, uniformly in energy and filter degree. The buffer kernel has a strictly positive lower bound on $x\le T$ because its support is separated above $H>T$. Thus a fixed sufficiently large $\Lambda$ gives

$$
\operatorname{Re}E_y(x+i0)\ge D\,|\operatorname{Im}E_y(x+i0)|
\qquad(4\le x\le T),
$$

for any prescribed fixed $D>1$. On the positive core cone the imaginary part is also nonnegative. The constants can be chosen uniformly for the bounded fractional powers appearing when adjacent filter degrees are interpolated.

## Filter and crossing reconstruction

Apply the conformal filter with a fixed baseline degree $N_0\ge6$ and

$$
N(y)=N_0+\kappa\log(y/Y)+O(1),
$$

using smooth convex interpolation between adjacent integer truncations. Write its complete oriented density as $\eta_y$, supported in $[4,L]\cup[R_1,R_2]$, and its Cauchy row as

$$
E_y(t)=\frac1\pi\int\frac{\eta_y(x)}{x-t}\,dx.
$$

Define

$$
\mathcal F_q(s,t)=\frac1\pi\int_Y^\infty
K_2(y;s)E_y(t)dy,
\qquad K_2(y;s)=\frac{s^2}{y^2(y-s)},
$$

and let $\mathcal C_{\varepsilon,R}(q)$ be the six-term sum of $\mathcal F_q$ over ordered unequal Mandelstam variables. This operator is affine in $q$, not merely formal. It obeys

$$
\|\mathcal C_{\varepsilon,R}(q)\|_{\rm analytic}
\le C(\|q\|_{\mathcal X}+R\varepsilon^2),
$$

and its difference at two inputs has the same bound with $\|q_1-q_2\|_{\mathcal X}$. Here the analytic norm includes the global polynomial bound with exponent $P<2$ and suitable bank Hölder bounds.

The global estimate follows from $\|\eta_y\|_{C^\mu}\le C(\|q\|+R\varepsilon^2)y^P$: the $O(\log y)$ filter degree produces only polynomial powers of $\log y$, absorbed by the strict gap $P-P_0$. The normally convergent energy integral has tail $y^{P-3}$. Its boundary Cauchy transform is controlled by the logarithmic-energy Hölder bound. Endpoint vanishing at 4 and $L$, square-root heavy endpoints, and the cutoff near $Y$ give finite Hölder bank values.

## Bounded feedback on the exact space

For $4\le x\le H$, put $u=4-x-v$. The discontinuity fed into the elastic kernel is exactly

$$
\operatorname{Abs}_v\mathcal C(q)(x\pm i0,v)=
\begin{cases}
E_v(x\pm i0)+E_v(u),&v\ge Y,\\
\displaystyle\frac1\pi\int_Y^\infty
[K_2(y;x)+K_2(y;u)]\eta_y(v)dy,&v\in J,\\
0,&v\notin J\cup[Y,\infty),
\end{cases}
$$

where $J=[4,L]\cup[R_1,R_2]$.

For high $v$, the matched filter identity factors $E_v(x)$ into its weight $W(x,v)$ times a Cauchy singular integral of the deweighted light profile. The degree-independent Cauchy bound in [weighted-regularity.md](weighted-regularity.md) therefore gives the mixed input norm. The reflected term $E_v(4-x-v)$ has the additional factor $(r(4-x-v)/r_0)^{N(v)+1}$; its rapid decay controls the same norm.

For compact $v$, every kernel and its first derivatives in $x,v$ are bounded by $Cy^{-3}$, uniformly because $x\le H<Y$ and $u<0$. The integrable envelope $y^{P-3}$ shows that this feedback is Lipschitz in $x$ with values in $C^\mu_v$. Zero extensions through the gaps and endpoints match. Hence it belongs to the physical mixed norm. These are the actual compact-feedback estimates, not an assumption that arbitrary mixed norms survive coordinate pullback.

Consequently the full discontinuity feedback is bounded and Lipschitz into the input space of the quadratic kernel, with size

$$
C(\|q\|_{\mathcal X}+R\varepsilon^2).
$$

The seed belongs to this space: its growth is bounded by $y^{1+2g}$ times logarithms, strictly below $p(4)$, and its finite thresholds have square-root regularity. The gap in powers absorbs the logarithms and mixed increments.

## S-wave elimination with a prescribed positive defect

Let $D_q=\varepsilon B+\mathcal C_{\varepsilon,R}(q)$ and write

$$
a_0[D_q](s)=v(s)b_q(s)+i v(s)^2[e(s)+d_q(s)],
\qquad
e(s)=\frac{\varepsilon\operatorname{Im}b_0[B](s)}{v(s)^2}.
$$

Here $e\ge0$, $e=0$ on $[4,T]$, and $e\in C^\mu([4,H])$ has norm $O(\varepsilon)$. The normalized background satisfies

$$
\|b_q\|_{C^\mu}\le C(\varepsilon+\|q\|+R\varepsilon^2),
\qquad
\|d_q\|_{C^\mu}\le C(\|q\|+R\varepsilon^2),
$$

with corresponding Lipschitz difference bounds.

There is no hidden threshold division loss. If $a=s-4$, the exact S-wave double-spectral kernel is

$$
J_2(s,y)=\frac{a^2}{y^3}
\int_0^1\frac{\theta^2}{1+a\theta/y}\,d\theta,
$$

so

$$
d_q(s)=\frac{\sqrt{s}\,a^{3/2}}\pi
\int_Y^\infty\frac{\sigma_y(s)}{y^3}
\int_0^1\frac{\theta^2}{1+a\theta/y}\,d\theta\,dy.
$$

The integral is a bounded $C^\mu$ function; its energy envelope has power below two. The prefactor makes $d_q(4)=0$. The real normalized wave $b_q$ is the angular average of the bounded Hölder background and has the stated norm as well.

Let $U_Z=f_Z(s)+f_Z(t)+f_Z(u)$ be the compact single-spectral lift of [elastic-low-wave.md](elastic-low-wave.md), now with its core interval extended to $[4,H]$ and its smooth cutoff before $L$. Denote its bounded normalized real-part operator by $\mathcal T$; its imaginary S wave is $v^2Z$.

Solve for $W_q$ in

$$
\boxed{
W_q=(b_q-\mathcal T d_q+\mathcal T W_q)^2
+v^2(e+W_q)^2.
}
$$

This is the small-data scalar contraction with a known first-order reserve $e$. If $\delta=\max(\|b_q-\mathcal T d_q\|,\|e\|)$, a ball $\|W_q\|\le M_0\delta^2$ is invariant for sufficiently small $\delta$, where one may take $M_0=8(1+\|v^2\|)$. Indeed both squared terms are bounded by constants times $\delta^2$, and the derivative in $W$ is $O((\|\mathcal T\|+\|v^2\|)\delta)$. This also gives Lipschitz dependence on $q$.

Put $Z_q=W_q-d_q$ and

$$
A_q=\varepsilon B+\mathcal C_{\varepsilon,R}(q)+U_{Z_q}.
$$

The lift is $O(\varepsilon^2)$ on the double-spectral ball and has no high-energy absorption. By construction,

$$
\operatorname{Im}a_0[A_q]-|a_0[A_q]|^2
=v^2e=\varepsilon\operatorname{Im}b_0[B]\ge0
\quad(4\le s\le H).
$$

It is exactly zero through $T$. The lift changes the higher real waves and is included, rather than appended afterward, in the next quadratic update.

## Concrete contraction

Define the full elastic-bank feedback $F_q(x,v)=\operatorname{Abs}_v A_q(x+i0,v)$ and the map

$$
(\mathcal M_\varepsilon q)(x,y)
=Q_x[F_q,\overline{F_q}](y),\qquad4\le x\le H.
$$

The exact feedback and S-wave estimates give fixed finite constants such that, on the ball,

$$
\|F_q\|\le C_B\varepsilon+C_R\varepsilon^2+C_L\|q\|,
\qquad
\|F_q-F_{q'}\|\le L_F\|q-q'\|.
$$

The single-spectral contribution has compact transfer support, is independent of $x$ before deweighting, and satisfies the same mixed input bound. The bilinear kernel theorem gives a constant $C_Q$ with

$$
\|\mathcal M_\varepsilon q\|\le C_Q\|F_q\|^2,
\qquad
\|\mathcal M_\varepsilon q-\mathcal M_\varepsilon q'\|
\le C_Q(\|F_q\|+\|F_{q'}\|)L_F\|q-q'\|.
$$

Choose $R\ge8C_QC_B^2$ and then choose $\varepsilon>0$ sufficiently small that the scalar contraction holds, $\|F_q\|\le2C_B\varepsilon$, and $4C_QC_BL_F\varepsilon<1/2$. The ball maps strictly into itself and the map is a contraction there. Its output is real because the kernel is symmetric and the two inputs are conjugates. Its Landau support is automatic, so it remains in the closed subspace $\mathcal X$.

This produces a unique small fixed point for the explicitly chosen majorant, cutoff, and buffer. The fixed source of size $R\varepsilon^2$ is harmless: it changes the allowed upper bound on $\varepsilon$, not the leading $O(\varepsilon)$ feedback or the quadratic ball scale.

## Elastic identities at the fixed point

For even $\ell\ge2$, the global exponent below two permits Froissart–Gribov projection. The product formula for $Q_\ell$ and the Mandelstam kernel gives

$$
|a_\ell[A_q](s)|^2
=\frac2{\pi\sqrt{s(s-4)}}
\int_4^\infty(\mathcal M_\varepsilon q)(s,y)
Q_\ell\!\left(1+\frac{2y}{s-4}\right)dy.
$$

The same projection of the actual imaginary part uses the seed plus $\sigma_y(s)$. On $s\le T$, the seed absorption is zero and $\sigma_y(s)=q(s,y)$. At the fixed point this proves exact elastic unitarity for every even $\ell\ge2$. The separately solved S-wave equation supplies $\ell=0$; odd waves vanish. Continuity supplies both threshold limits.

For $T<s\le H$, the actual density majorizes the fixed-point output. Positivity of the Legendre $Q_\ell$ kernel gives

$$
\operatorname{Im}a_\ell-|a_\ell|^2
\ge\varepsilon\operatorname{Im}b_\ell[B]\ge0
\qquad(\ell\ge2\text{ even}),
$$

and the S-wave equation gives the same inequality for $\ell=0$.

## Positive cone and the finite energy band

The contraction itself does not need a phase or sign restriction. To obtain the useful positive fixed point, restrict to the closed cone $q\ge0$ on $[4,T]$. Its actual extended light density is nonnegative. For each state in this cone, physical absorptive waves are nonnegative below $H$: the higher waves see positive light density, and the S wave has nonnegative defect and absorption by its scalar equation.

On the compact band $[H,Y]$, the reconstructed correction's absorptive angular singularities begin at $Y$, apart from its angle-independent single-spectral term. Thus its absorptive coefficients are bounded by $C\varepsilon^2e^{-\ell\alpha_U(s)}$ for any fixed $T<U<Y$, for example $U=18$. The full real amplitude is bounded on an ellipse with transfer endpoint $\tau<4$, giving $C\varepsilon e^{-\ell\alpha_\tau(s)}$. Choose $\tau=3.6$. Then

$$
\alpha_U>\alpha_T,
\qquad 2\alpha_\tau>\alpha_T
\quad\text{uniformly on }[H,Y],
$$

where $\alpha_z(s)=\operatorname{arcosh}(1+2z/(s-4))$. The latter inequality follows from $4\tau+4\tau^2/(Y-4)>T$. The positive seed lower bound is $c(\ell+1)^{-2}e^{-\ell\alpha_T}$ on this compact band. Both exponentially improved correction terms are therefore absorbed by the order-$\varepsilon$ seed margin for sufficiently small $\varepsilon$, uniformly in spin. This proves the finite-band inequalities and, in particular, absorptive positivity for every state in the cone.

Above $Y$, the physical absorptive row is the positive seed plus the filtered nonnegative light row; the single-spectral lift has no absorption. Consequently physical absorptive waves are nonnegative at every energy for these cone states. Below $Y$, their continuation to $x\le T$ is real and nonnegative: no correction double discontinuity lies with both variables below $Y$, and the seed's first transfer cut is $T$. At high transfer, the exact feedback is the real nonnegative seed plus the buffered bank and its real nonnegative reflected value. These values remain in one phase sector of width below $\pi/2$.

The positive-kernel phase lemma therefore gives $\mathcal M_\varepsilon q\ge0$ on $[4,T]$. The cone is invariant. Starting the contraction at zero produces a fixed point in this cone, without assuming positivity of the signed heavy compensator.

## What the construction supplies

The resulting small fixed-point amplitude is holomorphic on $D$, Hermitian analytic, fully crossing symmetric, polynomially bounded with exponent below two, and locally Hölder on its closed banks. It is exactly elastic through $s=T=17$, satisfies the inelastic inequalities through $Y$, and has nonnegative absorptive partial waves at every energy. Its partial-wave magnitudes are uniformly $O(\varepsilon)$, so the upper bound $\operatorname{Im}a_\ell\le1$ follows after decreasing $\varepsilon$ if necessary.

The double-spectral correction is $O(\varepsilon^2s^{q_0})$ at forward high energy, and the single-spectral lift has zero high-energy absorption. Hence

$$
\lim_{s\to\infty}\frac{\sigma_A(s)}{\log^2s}
=\varepsilon\lim_{s\to\infty}\frac{\sigma_B(s)}{\log^2s}>0.
$$

This component does not finish the target theorem by itself. The inequality $\operatorname{Im}a_\ell\ge|a_\ell|^2$ above $Y$ needs the separate uniform margin estimate, including any bounded energy interval before its asymptotic range. Neither a small magnitude nor nonnegative absorption replaces that estimate. Those estimates and the order of the small-coupling choices are now assembled in [the existence proof](../output/existence-proof.md).
