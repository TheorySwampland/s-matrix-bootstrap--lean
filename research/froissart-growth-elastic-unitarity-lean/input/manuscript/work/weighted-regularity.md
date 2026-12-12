# Weighted regularity for the elastic map and spectral filter

Date: 2026-11-15. Status: conditional operator estimates. This note extends the full-kernel size estimate to a variable-exponent Hölder space and gives the corresponding fixed-strip regularity estimate for the conformal filter. These estimates do not establish a fixed point of the complete crossing and unitarity system.

## Variable-exponent space

Fix $4<L<\infty$, a Lipschitz function $p:[4,L]\to\mathbb R$, and $\beta>1$. Assume

$$
p_-:=\min p>-1,\qquad
0<\mu<\frac12,\qquad p_-+\frac12>\mu.
$$

The intended application has $L<20$ and $p_->1$, comfortably inside this range. Put

$$
a=x-4,\quad r_0(x)=\operatorname{arcosh}(1+8/a),\quad
q_x=e^{-r_0(x)}=\frac{\sqrt x-2}{\sqrt x+2},
$$

and use the threshold-centered transfer coordinate

$$
t_x(u)=\frac a2[\cosh(r_0(x)+u)-1],\qquad u\ge0.
$$

Its continuous limit at $x=4$ is $t_4(u)=4e^u$. For boundary data $F(x,t)$ define the deweighted profile

$$
f(x,u)=e^{-p(x)u}(1+u)^\beta F(x,t_x(u)).
$$

Use the norm consisting of the supremum of $f$, its uniform $C^\mu$ seminorm in $x$, and its uniform local $C^\mu$ seminorm in $u$:

$$
\|F\|_{X_\mu}=
\|f\|_\infty+
\sup_{x\ne z,u}\frac{|f(x,u)-f(z,u)|}{|x-z|^\mu}
+\sup_{x,\,0<|u-v|\le1}\frac{|f(x,u)-f(x,v)|}{|u-v|^\mu}.
$$

This is a Banach norm on the corresponding deweighted continuous profiles. A stronger mixed-increment estimate is derived below for $\mu<1/4$.

## Exact normalized kernel

For the bilinear Mandelstam operator $Q_x[F,G]$ of [full-kernel-norm.md](full-kernel-norm.md), set

$$
R=u-r_0(x),\qquad d=R-u_1-u_2.
$$

The normalized output is zero when $R\le0$. For $R>0$ it equals

$$
\begin{aligned}
e^{-p(x)u}(1+u)^\beta Q_x[F,G](t_x(u))
={}&\frac1{2\pi}\sqrt{\frac ax}e^{-p(x)r_0}(1+u)^\beta\\
&\times\int_{u_1,u_2\ge0,\,u_1+u_2<R}
k_{p(x)}(d)\,\mathcal R(q_x;u_1,u_2,d)\,
h_\beta(u_1)h_\beta(u_2)f(x,u_1)g(x,u_2)\,du_1du_2,
\end{aligned}
$$

where

$$
h_\beta(v)=(1+v)^{-\beta},\qquad
k_p(d)=\frac{e^{-(p+1)d}}{\sqrt{1-e^{-d}}},
$$

and the nonsingular factor is

$$
\mathcal R(q;u_1,u_2,d)=
\frac{(1-q^2e^{-2u_1})(1-q^2e^{-2u_2})}
{\sqrt{(1-q^4e^{-2u_1-2u_2-d})
(1-q^2e^{-2u_1-d})(1-q^2e^{-2u_2-d})}}.
$$

Here the three factors inside the square root are multiplied. For $0\le q\le q_L<1$, this factor and its first derivatives in $q$ and $d$ are bounded uniformly in $u_1,u_2,d\ge0$. Constants may depend on $L$; the argument is not restricted to $x\le16$.

## Translation estimate

Extend $k_p(d)\mathcal R(q;u_1,u_2,d)$ by zero to $d<0$. Uniformly for $p$ in the compact range of $p(x)$ and $q\le q_L$,

$$
\int_{\mathbb R}(1+|d|)^\beta
|K(d+h)-K(d)|\,dd\le C|h|^{1/2},\qquad |h|\le1.
$$

To prove this, split the positive axis at $2|h|$. The kernel mass near zero is $O(\sqrt{|h|})$, since $k_p(d)=O(d^{-1/2})$. On the remaining interval, its derivative is bounded by a constant times

$$
(d^{-3/2}+d^{-1/2})e^{-c d},\qquad c>0.
$$

The mean-value bound therefore contributes $|h|\int_{2|h|}^1d^{-3/2}dd+O(|h|)=O(\sqrt{|h|})$. The same argument includes the polynomial weight. Differentiation in $p$ introduces one factor of $d$ and differentiation in $q$ only a bounded factor, so both parameter changes are Lipschitz in weighted $L^1$.

Together with $h_\beta*h_\beta\le C_\beta h_\beta$, these estimates control the full integral, including its moving support. In particular its normalized output has a uniform $1/2$-Hölder modulus in $u$, bounded by

$$
C A(x)\|f\|_\infty\|g\|_\infty,
\qquad
A(x)=\sqrt{\frac ax}e^{-p(x)r_0}(1+r_0)^\beta.
$$

The non-convolution factor $\mathcal R$ causes no extra singularity: in the difference at two output values only its $d$ argument changes, and the preceding derivative bound is uniform in the other integration variables. This yields a scalar integrable envelope for that difference before the $u_1,u_2$ integration.

## Hölder control at the elastic threshold

The exact formulas imply

$$
|r_0'(x)|=\frac2{\sqrt x(x-4)},\qquad
|q_x'|\le C_L,
$$

and, as $a\downarrow0$,

$$
A(x)\le C a^{p_-+1/2}(1+|\log a|)^\beta.
$$

Consider two elastic variables $x,z$ and let $a=\min(x,z)-4$, $\delta=|x-z|$. If $\delta\le a/2$, then $|r_0(x)-r_0(z)|\le C\delta/a$. The output translation estimate bounds the resulting change by

$$
C a^{p_-+1/2}(1+|\log a|)^\beta
(\delta/a)^\mu\|F\|_{X_\mu}\|G\|_{X_\mu}.
$$

Because $p_-+1/2>\mu$, its coefficient after division by $\delta^\mu$ stays bounded. The change of the prefactor is estimated by

$$
C\delta\,a^{p_--1/2}(1+|\log a|)^{\beta+1},
$$

which has the same Hölder bound when $\delta\le a/2$. Changes in $p$, $q_x$, and the input profiles are controlled by the weighted $L^1$ parameter bounds and their assumed Hölder norms.

If $\delta>a/2$, both distances to threshold are at most $3\delta$. The size estimate for each output separately gives an $O(\delta^\mu)$ bound, again because the strictly positive excess exponent absorbs the logarithm. Away from $x=4$, all parameter maps are Lipschitz and the same reasoning applies with fixed constants.

Thus the output extends by zero at $x=4$, and

$$
\boxed{
\|Q[F,G]\|_{X_\mu}
\le C\|F\|_{X_\mu}\|G\|_{X_\mu}.
}
$$

The corresponding local Lipschitz bound for $Q[F,F]$ follows by bilinearity. Multiplication of the output by a smooth cutoff equal to one on $[4,16]$ and zero before $L$ preserves the estimate. The cutoff is an auxiliary continuation beyond the elastic interval, not a demand for exact elasticity there.

The two one-variable seminorms imply ordinary joint Hölder continuity on compact coordinate patches. The coordinate relation

$$
\frac{t_x(u)}4=e^u
\left(\frac{1-q_xe^{-u}}{1-q_x}\right)^2
$$

has uniformly bounded derivatives after taking its logarithm, for $q_x\le q_L<1$. Hence the deweighted formulation is compatible with compact Hölder control in the physical variables $(x,t)$, including $x=4$.

## Mixed estimate

The kernel's half-order translation bound can be divided between two variables. For $0<\mu<1/4$ and $|h|,|k|\le1$,

$$
\|\Delta_h\Delta_k K\|_{L^1_\beta}
\le C\min(|h|^{1/2},|k|^{1/2})
\le C|h|^\mu|k|^\mu.
$$

The first inequality applies the single-translation estimate twice, in either order. The second follows from $\min(a,b)\le\sqrt{ab}$ and $|h|,|k|\le1$. The bound is uniform in the nonsingular kernel parameters, and their first derivatives obey the same bound.

Define the mixed seminorm of a profile by

$$
[f]_{\mu,\mu}
=\sup_{x\ne z,\,0<|u-v|\le1}
\frac{|f(x,u)-f(z,u)-f(x,v)+f(z,v)|}
{|x-z|^\mu|u-v|^\mu}.
$$

Apply the double-translation estimate to the change in $r_0(x)$ and the change in output $u$. If $\delta=|x-z|\le a/2$, it supplies the factor

$$
A(x)(\delta/a)^\mu|u-v|^\mu.
$$

The same threshold exponent condition as before makes its normalized coefficient bounded. Changes in input profiles supply $\delta^\mu$, while the single kernel translation supplies $|u-v|^{1/2}\le|u-v|^\mu$. Changes in the smooth parameters and prefactor are treated in the same way. If $\delta>a/2$, apply the uniform output $u$-Hölder bound separately to the two rows and use $A(x)+A(z)\le C\delta^\mu$.

Consequently, if $X_{\mu,\mu}$ adds this mixed seminorm to the previous norm, then

$$
\boxed{
\|Q[F,G]\|_{X_{\mu,\mu}}
\le C\|F\|_{X_\mu}\|G\|_{X_\mu},
\qquad 0<\mu<1/4.
}
$$

In particular $Q$ is bounded bilinear on the stronger space. No mixed regularity of the inputs was needed for this gain beyond their separate seminorms.

The estimate also holds in the physical logarithmic transfer coordinate $v=\log(t/4)$. This can be checked in the same integral formula rather than inferred for an arbitrary Hölder composition: the changes in $d=u_x(v)-r_0(x)-u_1-u_2$ are bounded by $C|\Delta v|$ and $C|\Delta x|/a$ in the two directions. The mixed change of this smooth coordinate is $O(|\Delta x||\Delta v|/a)$ and is controlled by the single half-order translation estimate. The remaining coordinate and weight factors have bounded smooth derivatives. Thus the same threshold and double-translation estimates give mixed Hölder control in $(x,\log(t/4))$ for the normalized output.

## Regularity of the matched spectral filter

Let $[R_1,R_2]$ be the heavy interval and let $4<L<R_1$. In the notation of [conformal-spectral-filter.md](conformal-spectral-filter.md), take a profile $f$ supported in $[4,L]$ whose extension by zero is $C^\mu$. The exact matched remainder, after removing the factor $y^q(r(x)/r_0)^N$, is the operator

$$
(T_N f)(x)=\frac{2r(x)}{\pi d}
\int_4^L\frac{f(z)}{r(z)^{-1}-r(z)}
\left[
\frac1{r(z)-r(x)}-
\frac{r(z)^{2N+1}}{1-r(x)r(z)}
\right]dz.
$$

On a light bank the first integral is understood as its Cauchy boundary value. The map $z\mapsto r(z)$ is a smooth increasing diffeomorphism on this finite interval. After changing variables, the first term is a Cauchy singular integral of a compactly supported Hölder function with smooth weights. The standard estimate follows directly by subtracting the value at the pole in the near part and estimating the far part; it preserves $C^\mu$ for $0<\mu<1$.

The second term is a regular integral. Its denominator is bounded below by $1-r(L)^2$, and its derivatives in the external variable are bounded uniformly in $N$. Thus, on either light bank,

$$
\|T_N f\|_{C^\mu([4,L])}\le C\|f\|_{C^\mu},\qquad N\ge0,
$$

with a constant independent of the filter degree. More precisely, its regular part is $O(r(L)^{2N+1})$ in this operator norm. The Plemelj imaginary part is exactly $f(x)$, independently of $N$.

The requirement to extend $f$ by zero as a Hölder function matters. A sharp cutoff of a nonzero density at 16 would produce a logarithmic endpoint singularity. One may instead continue the auxiliary profile smoothly to $L>16$ and make it vanish there, without altering its values on the required elastic interval.

For the continuous envelope $\sigma_y(z)=y^{p(z)}h(\log y)f_y(z)$, set $N=\lfloor\kappa\log y\rfloor$ and $\theta=\kappa\log y-N$. The normalized filtered operator is a conjugate of $T_N$ by the bounded multipliers $(r(z)/r_0)^\theta$ and $(r(x)/r_0)^{-\theta}$. Their Hölder norms and first derivatives in $\theta\in[0,1]$ are uniformly bounded. Smooth convex interpolation between the $N$ and $N+1$ truncations matches at the endpoints of each degree interval. It consequently preserves a uniform Hölder modulus in $\log y$, provided the deweighted input $f_y$ has that modulus in its $C^\mu$ norm.

This closes the filter's fixed-strip Hölder estimate in the vector-valued space $C^\mu_{\log y}(C^\mu_x)$ supplied by the mixed kernel estimate when $\mu<1/4$. Endpoint extension, the finite-transfer part of the crossing reconstruction, and any phase buffer must use compatible bounded operators in this same space; their compatibility is not a consequence of the rowwise formulas alone.

## Remaining use in a fixed point

The preceding estimates identify how to treat the moving Landau support and the degree-dependent filter without an uncontrolled logarithmic loss. They still concern components of the full map. A complete construction requires compatible reconstruction estimates, the low-wave equation, and inelastic inequalities. In particular, Hölder size control and absorptive positivity do not by themselves bound the negative part of the inelastic unitarity defect at large spin.
