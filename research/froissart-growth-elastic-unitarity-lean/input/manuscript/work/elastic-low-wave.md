# Exact completion of the elastic S wave

Date: 2026-11-15. Status: a local construction for the missing low partial wave of a prescribed background. The S-wave equation can be solved exactly, with an explicit crossing-symmetric single-spectral lift, when the normalized background is small and Hölder continuous on $[4,16]$. The lift is bounded, has zero double spectral density, and does not change the high-energy absorptive tail. It changes the real higher partial waves, so the double-spectral equation must still be solved jointly. This is not a construction of a full amplitude in the target class.

## Source and subtraction count

The authoritative partial-wave convention is that of [the problem](../input/61-froissart-growth-elastic-unitarity.md). Define

$$
\delta=s-4,\qquad v(s)=\sqrt{\frac{s-4}{s}},\qquad
a_\ell(s)=\frac{v(s)}4\int_{-1}^1 A(s+i0,t_s(z))P_\ell(z)\,dz,
\quad t_s(z)=\frac\delta2(z-1).
$$

[Kupsch](../input/arxiv-0801.4871v3/source/main.tex), immediately after equations `el-4`–`el-6`, states that an $n$-subtracted reconstruction needs separate elastic identities for $0\le\ell<n$. Odd waves vanish here. Thus two subtractions leave only the S wave; three generally leave both spin zero and spin two. His subsection `subt` also emphasizes that the arbitrary-subtraction elastic construction does not by itself bound the physical partial waves.

[Tourkine–Zhiboedov](../input/arxiv-2303.08839v1/source/dispersiveiterations.tex), equations `eq:iterationrho0` and `eq:t-channel-SD-iteration`, separates the single-spectral S-wave update from the double-spectral Mandelstam update. [Gümüş–Leflot–Tourkine–Zhiboedov](../input/arxiv-2601.22145v1/source/2PRR.tex), equation `eq:single-disc-unitarity`, uses the same separation and distinguishes the regular threshold branch. The formulas below are derived directly in the problem's normalization.

## Explicit projection for two subtractions

Consider an absorptive row of the form

$$
A_s(s,t)=r(s)+\frac1\pi\int_4^\infty\rho(s,x)
\left[K_2(x,t)+K_2(x,u)\right]dx,
\quad K_2(x,t)=\frac1{x-t}-\frac1x-\frac{t}{x^2}.
$$

The notation $r(s)$ denotes the single-spectral term in this representation. Since $t+u=-\delta$,

$$
K_2(x,t)+K_2(x,u)
=\frac1{x-t}+\frac1{x-u}-\frac2x+\frac\delta{x^2}.
$$

Its subtraction part is angularly constant. Thus every even projection with $\ell\ge2$ is unchanged by these subtractions. Direct integration gives

$$
\operatorname{Im}a_0(s)=\frac{v(s)}2
\left[r(s)+\frac2\pi\int_4^\infty\rho(s,x)J_2(s,x)\,dx\right],
$$

where

$$
J_2(s,x)=\frac1\delta\log\left(1+\frac\delta x\right)
-\frac1x+\frac\delta{2x^2}.
$$

The continuous limit at $\delta=0$ is zero, and $J_2=\delta^2/(3x^3)+O(\delta^3/x^4)$. For $\delta\ge0$, $J_2\ge0$: the numerator $\log(1+r)-r+r^2/2$ has derivative $r^2/(1+r)$. This kernel is integrable against a growing row $\rho(s,x)=O(x^p)$ whenever $p<2$.

The missing exact equation is therefore

$$
\boxed{
r(s)=\frac{2|a_0(s)|^2}{v(s)}
-\frac2\pi\int_4^\infty\rho(s,x)J_2(s,x)\,dx,
\qquad 4<s<16.
}
$$

This is an equation for the single-spectral function, not an equation for a subtraction constant alone. The real part of $a_0$ depends on its dispersive transform and crossed images. A crossing-symmetric polynomial of total degree at most one contributes only a constant, because $s+t+u=4$; it may be treated as a fixed real coupling in the background.

## A crossing lift with a bounded real-part operator

Fix $R>16$, for example $R=18$, and $0<\mu<1/2$. Let $E$ be a bounded linear extension from $C^\mu([4,16])$ to $C^\mu([4,R])$, equal to the input on $[4,16]$ and vanishing near $R$. One concrete choice extends $Y$ past 16 as $Y(16)\chi(x)$, with a smooth cutoff $\chi$ equal to one near 16 and zero near $R$.

For real $Y\in C^\mu([4,16])$, define

$$
f_Y(z)=\frac2\pi\int_4^R\frac{v(x)(EY)(x)}{x-z}\,dx,
\qquad
U_Y(s,t)=f_Y(s)+f_Y(t)+f_Y(u).
$$

The zero extension of $vEY$ to the real line belongs to $C^\mu$ and has compact support: $v(4)=0$ supplies the lower endpoint vanishing, and the cutoff supplies the upper one. Its Cauchy transform has bounded Hölder boundary values. Hence $U_Y$ is holomorphic on the required domain, crossing symmetric, Hermitian analytic, and bounded by a constant times $\|Y\|_{C^\mu}$. It has no double spectral density.

On the physical elastic region, only $f_Y(s)$ has an imaginary part. Therefore

$$
\operatorname{Im}a_0[U_Y](s)=v(s)^2Y(s),\qquad
\operatorname{Im}a_\ell[U_Y](s)=0\quad(\ell>0).
$$

The normalized real S wave is the explicit operator

$$
\frac{\operatorname{Re}a_0[U_Y](s)}{v(s)}=(TY)(s),
$$

$$
\boxed{
(TY)(s)=\frac1\pi\operatorname{PV}\int_4^R
\frac{v(x)(EY)(x)}{x-s}\,dx
+\frac2{\pi\delta}\int_4^R
v(x)(EY)(x)\log\left(1+\frac\delta x\right)dx.
}
$$

The second kernel extends smoothly to $\delta=0$ and equals $2/x$ there, including its displayed prefactor $1/\pi$. The endpoint value is consequently

$$
(TY)(4)=\frac1\pi\int_4^R v(x)(EY)(x)
\left[\frac1{x-4}+\frac2x\right]dx,
$$

which is finite. The first term is the Hilbert transform of a compactly supported $C^\mu$ function; the second is a smooth integral operator on the energy interval. Thus

$$
\|TY\|_{C^\mu([4,16])}\le K\|Y\|_{C^\mu([4,16])},
\qquad K<\infty.
$$

The bound is a standard elementary Hölder singular-integral estimate: subtract the value at the evaluation point in the near integral, bound the difference by $|x-s|^\mu$, and split the difference between two evaluation points into a near interval and its complement. The two contributions are bounded by constants times $|s-r|^\mu$; compact support controls the far integral. This verifies the needed operator hypothesis for this particular lift. No high-energy regulator is being removed, since the single-spectral unknown has fixed compact support.

## Local exact solution including background absorption

Let $D$ be the prescribed analytic background, including the delayed seed and the reconstructed double-spectral term. Assume its S wave has the regular normalized form

$$
a_0[D](s)=v(s)b(s)+i v(s)^2d(s),
\qquad b,d\in C^\mu([4,16];\mathbb R).
$$

These normalized regularity assumptions must be obtained from the background construction; they do not follow merely from boundedness of $D$. In particular division by $v^2$ is not harmless for an arbitrary absorptive background.

For $A=D+U_Y$, define the total normalized absorption $Z=d+Y$. Then

$$
a_0[A]=vX+i v^2Z,
\qquad X=b+TY=b-Td+TZ.
$$

The elastic identity becomes

$$
Z=X^2+v^2Z^2.
$$

The small branch, selected continuously from zero coupling, is

$$
\Psi_v(X)=\frac{2X^2}{1+\sqrt{1-4v^2X^2}}
=X^2+v^2X^4+2v^4X^6+\cdots.
$$

It is regular also at $s=4$. With $B=b-Td$, the complete scalar equation is

$$
\boxed{Z=\Psi_v(B+TZ),\qquad Y=Z-d.}
$$

This includes the double-spectral contribution to the imaginary S wave. Omitting $d$ would solve the wrong low-wave equation.

Here is an explicit small-data result. Give $C^\mu$ its submultiplicative norm $\|f\|=\|f\|_\infty+[f]_\mu$, put $V=\|v^2\|_{C^\mu}$, and let $\varepsilon=\|B\|$. If

$$
\varepsilon\le\min\left\{\frac1{32K},\frac1{\sqrt{32V}}\right\},
$$

the scalar map is a contraction on $\|Z\|\le8\varepsilon^2$. To verify this, on that ball $\|B+TZ\|\le2\varepsilon$. The Catalan expansion, using $C_{n-1}\le4^{n-1}$, gives

$$
\|\Psi_v(X)\|\le\frac{\|X\|^2}{1-4V\|X\|^2},
$$

and on $\|X_i\|\le M$,

$$
\|\Psi_v(X_1)-\Psi_v(X_2)\|
\le\frac{2M}{(1-4VM^2)^2}\|X_1-X_2\|.
$$

With $M=2\varepsilon$, the ball maps into itself and the contraction constant is at most $16K\varepsilon\le1/2$. The fixed point is real and pointwise nonnegative, gives $\operatorname{Im}a_0=|a_0|^2$ exactly on $[4,16]$, and satisfies $a_0(4)=0$. It is unique in the stated small ball and depends analytically on $B$ near zero.

If $b=O(\epsilon)$ and $d=O(\epsilon^2)$, then $Y=O(\epsilon^2)$ and

$$
Y=b^2-d+O(\epsilon^3)
$$

in the Hölder norm. This is the expected quadratic completion. For varying backgrounds the derivative of the fixed point is

$$
D_BZ=\left(I-M_{\Psi_v'(X)}T\right)^{-1}M_{\Psi_v'(X)},
$$

whose norm is $O(\|B\|)$. Thus the scalar solution has controlled dependence on the double-spectral forcing, suitable for insertion into a larger fixed-point map.

## High-energy effect and remaining coupling

The lift has no physical absorptive part for $s>R$, since all three arguments avoid its compact spectral support. It therefore leaves the high-energy total cross section unchanged exactly. For $s\ge2R$, if $r_Y(x)=2v(x)(EY)(x)$ and $D_Y=\|r_Y\|_1$, then

$$
|f_Y(s)|\le\frac{2D_Y}{\pi s},\qquad
\int_0^{s-4}|f_Y(-q)|dq
\le\frac{D_Y}{\pi}\log\left(1+\frac{s-4}{4}\right).
$$

The partial-wave projection and $|P_\ell|\le1$ imply

$$
\sup_{\ell\ge0}|a_\ell[U_Y](s)|
\le C D_Y\frac{1+\log s}{s}.
$$

This controls absolute size at high energy, not the relative inelastic margin. The lift introduces a light transfer cut at 4, and its very-high-spin real tail can still dominate a delayed seed's much smaller absorptive tail. The nonlinear double-spectral equation must generate the matching absorption.

Moreover, although $U_Y$ leaves the double spectral density unchanged algebraically, it changes the single discontinuities inserted into the quadratic Mandelstam functional. Solving the scalar equation for fixed $D$ does not preserve a previously solved double-spectral fixed point automatically. The concrete use of this result is to eliminate the single-spectral unknown as a controlled function of the background, then solve the remaining coupled reconstruction problem.

## Why a spin-two lift would be harder

If three subtractions were necessary, a zero-double-disc crossing lift could use

$$
\sum_{\rm cyc}\left[F_0(s)+(t-u)^2F_2(s)\right].
$$

Writing $r_j=\operatorname{Im}F_j$ gives the exact triangular map

$$
\Delta\operatorname{Im}a_0=\frac v2r_0+\frac{v\delta^2}{6}r_2,
\qquad
\Delta\operatorname{Im}a_2=\frac{v\delta^2}{15}r_2.
$$

The inverse is $r_2=15\Delta\operatorname{Im}a_2/(v\delta^2)$ and $r_0=(2\Delta\operatorname{Im}a_0-5\Delta\operatorname{Im}a_2)/v$. Regular threshold weights make this a bounded local map. But the crossed term $F_2(t)(s-u)^2$ behaves as $4s^2F_2(t)$ at fixed physical transfer. Such a lift cannot be treated as an independently harmless high-energy correction. It would need cancellations with the double-spectral reconstruction. Keeping that reconstruction in the two-subtraction regime is therefore a substantial simplification, not just a change in notation.
