# Finite energy cone and unitarity margin

Date: 2026-11-15. Status: a finite-energy closure mechanism for the proposed coupled construction, conditional on its bounded reconstruction and existence of the specified fixed point. The construction handles the delayed threshold without dividing an arbitrary Hölder error by its vanishing square-root margin. It proves cone preservation for small positive-core states and the quadratic inequalities through a fixed energy $Y$ at a fixed point. It does not settle the high-energy intermediate-spin problem or prove the complete fixed point by itself. The derivation awaits separate independent review.

Application: [the coupled-map construction](coupled-map.md) supplies the fixed point, and [the assembled existence proof](../output/existence-proof.md) supplies a high-energy onset uniform in the preliminary coupling range before applying this note's compact bridge.

The entry and authoritative problem were read. The component inputs are [the finite-energy seed](seed-finite-energy.md), [the phase buffer](elastic-phase.md), [the S-wave lift](elastic-low-wave.md), and [the filtered reconstruction](filtered-reconstruction.md).

## Geometry and size hypothesis

Use the concrete intervals

$$
T=17,\qquad H=\frac{35}{2}=17.5,\qquad L=18,
\qquad [R_1,R_2]=[18.5,20],\qquad Y=\frac{144}{7}.
$$

The auxiliary quadratic source will be evaluated for $4\le x\le H$, although exact elasticity is only required below 16. Its physical kernel support gives

$$
y\ge t_{\rm el}(x)=\frac{16x}{x-4}
\ge S_0:=t_{\rm el}(H)=\frac{560}{27}>Y.
$$

Choose $S_c$ strictly between $Y$ and $S_0$, for example their midpoint. Let $\chi(y)$ be a fixed smooth cutoff, zero for $y\le S_c$ and one for $y\ge S_0$. Thus the actual light/heavy spectral rectangles remain separated, and every auxiliary source row is zero where $\chi$ is not yet one.

Write $A=\varepsilon B+C$, where $B$ is the delayed seed and $C$ is the double-spectral correction plus the compact single-spectral lift. The reconstruction and scalar estimates are used in their small ball: on each fixed banked compact set, $C=O(R\varepsilon^2)$, with $R$ fixed independently of $\varepsilon$. In particular the required angular-ellipse bounds below have constants independent of energy on the displayed finite intervals. The seed has

$$
\operatorname{Im}b_\ell(s)\ge\operatorname{Im}g_\ell(s)>0
\quad(s>T,\ \ell\text{ even}),
$$

and zero absorption below $T$. Its eventual linear sector starts at $Y$. Odd waves vanish throughout the construction.

## Positive majorant after the delayed threshold

Let $q(x,y)$ be the auxiliary real spectral unknown on $[4,H]$, and set

$$
\widehat q(x,y)=\frac{q(x,y)}{w(x,y)},\qquad
w(x,y)=y^{p(x)}h(\log y)>0.
$$

Assume $q=0$ for $y<S_0$ and the chosen mixed norm ball gives

$$
\sup_y\|\widehat q(\cdot,y)\|_{C^\mu([4,H])}
\le R\varepsilon^2,
\qquad 0<\mu<1/4.
$$

The invariant cone imposes $q(x,y)\ge0$ only for $4\le x\le T$. No sign is imposed on the auxiliary values for $T<x\le H$.

Define the actual deweighted light density by

$$
\widehat\sigma(x,y)=
\begin{cases}
\widehat q(x,y),&4\le x\le T,\\[1mm]
\widehat q(T,y)+M R\varepsilon^2\chi(y)(x-T)^\mu,
&T<x\le H,
\end{cases}
$$

with a fixed $M\ge1$. Then

$$
\sigma(x,y)\ge0\quad(4\le x\le H),\qquad
\sigma(x,y)\ge q(x,y)\quad(T<x\le H).
$$

For $y\ge S_0$, the second assertion is exactly the Hölder inequality for $\widehat q$. Where $\chi<1$, the auxiliary source is zero, so the same assertion follows from positivity of the fixed majorant. The values match continuously at $x=T$.

After $H$, continue this positive expression with a fixed nonnegative cutoff which is one through $H$ and vanishes near $L$. Add the phase-control bump with support strictly inside $(H,L)$ and coefficient $\Lambda R\varepsilon^2\chi(y)$, where $\Lambda$ is a sufficiently large fixed constant. This changes no density on $x\le T$ and retains nonnegativity of the complete light density. The compensating heavy density on $[R_1,R_2]$ may be signed as before.

Both majorant coefficients are fixed by the ball radius. They are not a varying function $\|\widehat q(\cdot,y)\|_{C^\mu}$ of the unknown. Pointwise Lipschitz continuity of a norm does not automatically give Lipschitz continuity of that norm-composition operator in an energy Hölder space. The fixed coefficients avoid that issue: the extension is an affine bounded operation on the unknown plus fixed $O(\varepsilon^2)$ sources. Smooth energy cutoffs and the fixed spatial function $(x-T)^\mu$ preserve the selected Hölder class.

The phase-buffer proof applies with core endpoint $T$ rather than 16. Its constants can be chosen uniformly for the bounded multipliers arising from adjacent-degree interpolation. For rows where $\chi<1$, the core is zero and the extension contributes only a nonnegative real Cauchy term on the core; for rows with $\chi=1$, the fixed buffer dominates the possible negative Hilbert part of the core density.

## A scalar equation with a prescribed positive defect

Solve the S-wave lift on the full compact interval $[4,H]$, using a cutoff extension which vanishes before $L$. Let $\mathscr T$ denote its bounded real-part operator from [elastic-low-wave.md](elastic-low-wave.md), and let $v(s)=\sqrt{(s-4)/s}$.

For the background $D=\varepsilon B+A_2[\sigma]$, write

$$
a_0[D](s)=v(s)b(s)+i v(s)^2[e(s)+d(s)],
\qquad
e(s)=\frac{\varepsilon\operatorname{Im}b_0^{\rm seed}(s)}{v(s)^2}\ge0.
$$

Here $b,e=O(\varepsilon)$ and $d=O(\varepsilon^2)$ in $C^\mu([4,H])$. The function $e$ vanishes through $T$ and has the allowed square-root onset there. It is harmless at $s=4$, since it is identically zero near that endpoint. The normalized double-spectral term $d$ has the same regularity: its S-wave subtraction kernel vanishes quadratically in $s-4$, compensating division by $v$.

Put $Y_S=W-d$ for the single-spectral unknown. The total S wave is

$$
a_0[A]=vX+i v^2(e+W),\qquad
X=b-\mathscr T d+\mathscr T W.
$$

Impose the polynomial fixed-point equation

$$
\boxed{
W=(b-\mathscr T d+\mathscr T W)^2+v^2(e+W)^2.
}
$$

It yields exactly

$$
\operatorname{Im}a_0[A]-|a_0[A]|^2
=v^2e=\varepsilon\operatorname{Im}b_0^{\rm seed}\ge0.
$$

In particular the identity is elastic for $4\le s\le T$. The lift remains $O(\varepsilon^2)$; it does not introduce an order-$\varepsilon$ correction just above $T$.

For completeness, use a submultiplicative Hölder norm and constants $B_0,E_0\ge1$ such that $\|b-\mathscr T d\|\le B_0\varepsilon$, $\|e\|\le E_0\varepsilon$. Let $K=\|\mathscr T\|$, $V=\|v^2\|$, and $R_W=8(B_0^2+VE_0^2)$. On $\|W\|\le R_W\varepsilon^2$, sufficiently small $\varepsilon$ gives $\|X\|\le2B_0\varepsilon$, $\|e+W\|\le2E_0\varepsilon$. The map takes the ball into itself and has Lipschitz constant at most $4(KB_0+VE_0)\varepsilon$. It is therefore a contraction when this is below one. Iteration from zero has pointwise nonnegative right-hand side, so $W\ge0$ at the fixed point. Hence the total S-wave absorption is nonnegative throughout $[4,H]$, even before a double-spectral fixed point has been found.

## Exact higher-wave defect at the spectral fixed point

The necessary projection identity is algebraic and need not be assumed only in the elastic region. For an amplitude with global polynomial exponent below two, Froissart–Gribov inversion gives, for even $\ell\ge2$,

$$
a_\ell(s)=\frac2{\pi\sqrt{s(s-4)}}
\int_4^\infty F_s(t)Q_\ell\!\left(1+\frac{2t}{s-4}\right)dt,
\qquad F_s(t)=A_t(s+i0,t).
$$

The Legendre-product identity underlying the Mandelstam kernel implies

$$
\frac2{\pi\sqrt{s(s-4)}}\int_4^\infty
Q_s[F_s,\overline F_s](t)
Q_\ell\!\left(1+\frac{2t}{s-4}\right)dt
=|a_\ell(s)|^2.
$$

One way to see the normalization is to write $z_i=1+2t_i/(s-4)$ and use

$$
Q_\ell(z_1)Q_\ell(z_2)
=\int_{z_+}^\infty
\frac{Q_\ell(z)\,dz}{\sqrt{(z-z_+)(z-z_-)}},
\quad
z_\pm=z_1z_2\pm\sqrt{(z_1^2-1)(z_2^2-1)}.
$$

The two factors $2/(\pi\sqrt{s(s-4)})$ become exactly the kernel coefficient and the outer projection. Convergence holds for these waves in the below-two growth class. This is a product identity, not an added assumption that the physical amplitude is already elastic above 16.

At a fixed point $q=Q[A_t,\overline{A_t}]$ on $[4,H]$, the actual light density and the seed therefore give

$$
\begin{aligned}
\operatorname{Im}a_\ell[A](s)-|a_\ell[A](s)|^2
={}&\varepsilon\operatorname{Im}b_\ell(s)\\
&+\frac2{\pi\sqrt{s(s-4)}}\int_4^\infty
[\sigma(s,t)-q(s,t)]
Q_\ell\!\left(1+\frac{2t}{s-4}\right)dt.
\end{aligned}
$$

For $s\le T$, the second line vanishes and the seed absorption is zero. Exact elastic unitarity consequently holds, including the target interval $(4,16)$. For $T<s\le H$, the majorant makes the second line nonnegative, and the seed term is positive. This establishes every higher-wave inequality arbitrarily close to the delayed threshold. No estimate of the form $O(\varepsilon^2(s-T)^\mu)/\sqrt{s-T}$ is used.

## Compact interval after the majorant

It remains to control $I=[H,Y]$, where the spatial cutoff and heavy compensator can have either sign in their absorptive contributions. The interval stays a fixed distance from $T$, so the seed supplies

$$
y_\ell(s):=\operatorname{Im}b_\ell(s)
\ge c(\ell+1)^{-2}e^{-\ell\alpha_T(s)},
\qquad
\alpha_a(s)=\operatorname{arccosh}\left(1+\frac{2a}{s-4}\right).
$$

The correction's physical absorptive row has its right and left angular cuts at transfer at least $S_c>Y$. Indeed for $s<Y<S_c$, only the compact spectral variable contributes an $s$ discontinuity; its opposite variable is always $y\ge S_c$. The single-spectral lift contributes only an angular constant. Thus, for $U=18<S_c$, the angular absorptive row is bounded by $C\varepsilon^2$ on the closed ellipse with transfer endpoint $U$, uniformly for $s\in I$. Chebyshev approximation and orthogonality imply

$$
|\operatorname{Im}a_\ell[C](s)|
\le C\varepsilon^2e^{-\ell\alpha_U(s)}.
$$

On the smaller ellipse with transfer endpoint $\tau=18/5<4$, the full amplitude has the bound $C\varepsilon$ from the reconstructed small norm. Hence

$$
|a_\ell[A](s)|^2\le C\varepsilon^2e^{-2\ell\alpha_\tau(s)}.
$$

Both exponential comparisons with the seed are strict and uniform on $I$. First $U>T$, so $\alpha_U-\alpha_T>0$. Second, $2\alpha_\tau>\alpha_T$ is equivalent to

$$
4\tau+\frac{4\tau^2}{s-4}>T.
$$

The left side is minimized at $s=Y$, where it is approximately $17.52828>17$. The square of a light-cut real tail is therefore narrow enough to be compared with the delayed seed's absorptive tail on this entire finite interval.

Since $\sup_{\ell\ge0}(\ell+1)^2e^{-c\ell}<\infty$ for every fixed $c>0$, there are finite constants $C_1,C_2$ such that

$$
|\operatorname{Im}a_\ell[C](s)|\le C_1\varepsilon^2 y_\ell(s),
\qquad
|a_\ell[A](s)|^2\le C_2\varepsilon^2 y_\ell(s).
$$

Consequently

$$
\boxed{
\operatorname{Im}a_\ell[A]-|a_\ell[A]|^2
\ge\varepsilon y_\ell[1-(C_1+C_2)\varepsilon]\ge0
\quad(s\in[H,Y],\ \ell\text{ even})
}
$$

for one sufficiently small $\varepsilon$, uniformly in spin. This includes the cutoff region, the signed heavy band $[18.5,20]$, its endpoints, and both adjacent gaps. It also proves absorptive positivity there for every state in the small ball, not only at a spectral fixed point. The inequality itself implies the upper cap $\operatorname{Im}a_\ell\le1$.

## Extension to an arbitrary fixed upper energy

The finite-energy estimate can be connected to an asymptotic result with a fixed onset. This requires two further observations; the conclusion is uniform on a prescribed compact interval, not automatically on the whole half-line.

First the previous square-gap argument extends to $[Y,22]$. On this interval the compact light and heavy spectral variables and the single-spectral support are already below the physical energy. Hence

$$
\operatorname{Abs}_s C(s,t)=E_s(t)+E_s(u)
$$

has nonnegative coefficients. It need not have an angular ellipse reaching $U=18$, because its light cut is now present; instead discard this positive contribution in the lower bound for the defect. The full-amplitude bound on the ellipse $\tau=18/5$ still applies, and

$$
4\tau+\frac{4\tau^2}{22-4}=17.28>T.
$$

The seed consequently dominates the squared full wave uniformly on this extra compact interval for sufficiently small $\varepsilon$.

Now fix an arbitrary $S_1>22$, independent of $\varepsilon$. Enlarge the seed's background coefficient once more, if necessary, so that $B(4,0)>0$. This is possible because $G(4,0)>0$, and it preserves all established seed absorption and high-energy properties. The reconstructed correction is $O(\varepsilon^2)$ near threshold. Thus, on a sufficiently small fixed interval $v\in[4+\delta_1,4+\delta_2]$,

$$
|\operatorname{Re}a_0(v)|\ge c\varepsilon\sqrt{v-4}.
$$

The exact S-wave identity below $T$ and nonnegative physical absorptive coefficients give

$$
A_t(0,v)\ge\frac2{\beta_v}\operatorname{Im}a_0(v)
\ge c\varepsilon^2\sqrt{v-4},
$$

where $\beta_v=\sqrt{(v-4)/v}$ is the phase-space factor. Positive Legendre continuation gives the same lower bound at every fixed $x\le T$. These low-transfer values are real on the elastic banks by the double-spectral gap.

Choose a fixed light interval $I=[15,15.5]$. Since $t_{\rm el}(15)=240/11<22$, the numbers $\delta_1,\delta_2$ can be chosen so that the entire product rectangle in these low transfers lies strictly inside the kernel support for $x\in I$ and every $s\in[22,S_1]$. On that compact set the kernel is bounded below by a positive constant. The core phase cone makes all other contributions nonnegative. Therefore the quadratic image has

$$
q(x,s)\ge c(S_1)\varepsilon^4,
\qquad x\in I,\quad 22\le s\le S_1.
$$

At a spectral fixed point the actual light density agrees with this image on $I$. Take a fixed smooth nonnegative bump $\varphi$ supported inside $I$. By reducing its constant, $\sigma_s\ge c(S_1)\varepsilon^4\varphi$ there. Positivity of the filter as a Legendre operator then gives a lower bound by the filtered bump at the same degree. On the fixed energy interval the degrees are bounded; adjacent-degree interpolation is bounded below by the highest relevant degree, since the positive tail series decreases coefficientwise when its truncation degree increases.

For that fixed filtered bump, the light Cauchy contribution has a strictly nearer angular singularity than the compensator on $[18.5,20]$. Its signed heavy norm is a finite constant independent of $\varepsilon$. The usual compact-energy ellipse-gap estimate therefore gives, for all even $\ell\ge\ell_0(S_1)$,

$$
\operatorname{Im}a_\ell[C](s)
\ge c(S_1)\varepsilon^4(\ell+1)^{-1/2}
e^{-\ell\alpha_{15.5}(s)}.
$$

For the real correction, use the ellipse $\tau_*=3.99<4$ and its $O(\varepsilon^2)$ compact bound:

$$
|a_\ell[C](s)|^2\le C(S_1)\varepsilon^4
e^{-2\ell\alpha_{\tau_*}(s)}.
$$

Here $2\alpha_{\tau_*}>\alpha_{15.5}$ at every finite energy, because $4\tau_*=15.96>15.5$. Its positive minimum gap on $[22,S_1]$ makes

$$
\frac{|a_\ell[C](s)|^2}{\operatorname{Im}a_\ell[C](s)}
\le C(S_1)\sqrt{\ell+1}
e^{-\ell[2\alpha_{\tau_*}(s)-\alpha_{15.5}(s)]}
$$

smaller than $1/4$ for every $\ell\ge\ell_1(S_1)$, uniformly in $\varepsilon$. The factor $\varepsilon^4$ cancels on both sides. The compact single-spectral lift has no absorption here and is included in the real correction bound.

Scale the seed so that $|\varepsilon b_\ell|^2\le\operatorname{Im}(\varepsilon b_\ell)/4$ on $s\ge Y$, which is allowed by its uniform sector estimate. Then $|a+b|^2\le2|a|^2+2|b|^2$ proves the full inequality for $\ell\ge\ell_1(S_1)$ on $[22,S_1]$. The finitely many remaining even waves have a strictly positive minimum seed absorption on this compact interval. Their $O(\varepsilon^2)$ correction is dominated by the order-$\varepsilon$ seed margin after one further smallness restriction.

Thus every prescribed fixed upper energy $S_1$ can be covered, conditionally on the same fixed point and phase assumptions. To combine this with a high-energy theorem, its asymptotic onset must be chosen independently of the final small coupling, or its coupling dependence must be controlled explicitly. Letting $S_1$ depend arbitrarily on $\varepsilon$ and then choosing $\varepsilon$ afterward would be circular. No uniform assertion for $S_1\to\infty$ is extracted from this compact argument.

## Cone invariance before taking a fixed point

For any small state with $q\ge0$ on $[4,T]$, the constructed actual light density is nonnegative on $[4,L]$. At physical energies $4<s\le H$, every even absorptive wave above zero is nonnegative: the seed has nonnegative absorption, the compact light density is nonnegative, and the angular subtraction is constant. The scalar solver makes the S-wave absorption nonnegative as well. The compact estimate proves the same assertion on $[H,Y]$, even where the heavy density is signed.

For $4<v<Y$ and $x\le T$, the correction has no double discontinuity with both variables in this low rectangle. Its absorptive amplitude is real and angularly analytic past $x=T$. The seed has no $x$ discontinuity below $T$, and its finite threshold value gives the same statement by continuity at $T$. Nonnegative physical absorptive coefficients therefore imply

$$
A_t(x+i0,v)=A_t(x-i0,v)\ge0
\qquad(4\le x\le T,\ 4<v<Y).
$$

For $Y\le v<S_c$, only the seed contributes an absorptive row, again nonnegative. For $v\ge S_c$, the exact reconstruction formula is the seed plus $E_v(x+i0)+E_v(4-x-v)$; the reflected term is nonnegative real, and the fixed buffer places the direct term in the favorable sector on $x\le T$. The compact S-wave lift has no absorption at these energies.

Thus all input transfers lie in the same narrow phase cone for each $x\le T$, and the next quadratic image is nonnegative on the core. This proves preservation of the positive-core cone under the stated small-ball, reconstruction, and scalar-solver hypotheses. No phase condition is imposed for the auxiliary unknown at $T<x\le H$; it can be signed there because the majorant is used for the actual light density.

## Scope of the result

The finite-energy construction separates two claims. Cone invariance and physical absorptive positivity hold for every sufficiently small positive-core state with the specified reconstruction and S-wave solver. At a coupled spectral fixed point, the product identity and majorant additionally give exact elasticity through $T$ and all quadratic inequalities for $T<s\le Y$.

The existence of that coupled fixed point is a separate assembly task. Quadratic inequalities for $s>Y$ still require the high-energy estimates, including their intermediate-spin window. No general positivity assumption has been added to the research problem; the nonnegative core, positive majorant, and phase buffer are sufficient design choices for this route, while its heavy compensator remains signed.
