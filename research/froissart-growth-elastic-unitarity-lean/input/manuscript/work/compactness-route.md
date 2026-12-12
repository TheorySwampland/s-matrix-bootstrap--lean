# Compactness route to an exact amplitude

This note gives a sufficient compactness criterion for converting approximate amplitudes into a solution of [the specified proposition](../input/61-froissart-growth-elastic-unitarity.md). The criterion is proved below, but no sequence satisfying all of its hypotheses has been constructed. Its main use is to identify the uniform estimates a numerical or analytic approximation scheme must supply.

## Sufficient criterion

Let $A_j$ be holomorphic on the prescribed domain $D$, Hermitian analytic, and fully crossing symmetric. They need not satisfy exact unitarity. Suppose the following data exist independently of $j$.

1. There are finite $C,n>0$ with $|A_j(s,t)|\le C(1+|s|+|t|)^n$ throughout $D$.
2. There is $0<\mu\le1/2$ and, on every compact patch of the closure approached from one specified bank, a common finite Hölder constant for the continuous extensions of all $A_j$. Distinct banks are kept distinct. This assumption includes the interior approach to a bank, not only pairs of points already on the boundary.
3. There are $L_j\to\infty$, $R_j\to\infty$, and $\epsilon_j\to0$ such that, writing $a_{j,\ell}$ for the problem's partial waves,

   $$
   \left|\operatorname{Im}a_{j,\ell}(s)-|a_{j,\ell}(s)|^2\right|\le\epsilon_j
   \quad (4+1/j\le s\le16,\quad 0\le\ell\le L_j),
   $$

   and

   $$
   \operatorname{Im}a_{j,\ell}(s)-|a_{j,\ell}(s)|^2\ge-\epsilon_j
   \quad (16\le s\le R_j,\quad 0\le\ell\le L_j).
   $$

4. There are fixed $s_*>16$ and $c_->0$ such that

   $$
   c_-\le\frac{8\pi\operatorname{Im}A_j(s+i0,0)}{\sqrt{s(s-4)}(\log s)^2}
   \quad (s_*\le s\le R_j).
   $$

Then a subsequence converges to an amplitude $A\in\mathcal A_K$ with the requested two-sided growth.

The second assumption is deliberately a sufficient regularity condition stronger than the statement of the problem, which prescribes Hölder continuity of boundary values alone. Establishing uniform boundary regularity for an ansatz without controlling its approach to the boundary is not, by itself, an invocation of this criterion.

## Proof

The uniform polynomial bound gives local boundedness in $D$. Montel compactness in several complex variables supplies a subsequence converging locally uniformly to a holomorphic function $A$. Its polynomial bound, reality, and crossing follow by passage to the limit.

Use a countable compact exhaustion of the banked closure. On each compact patch, the common bound and common Hölder modulus give Arzelà–Ascoli compactness. A diagonal subsequence converges uniformly on every such patch. Because these patches include approach from the interior, their limits coincide with the boundary extensions of the holomorphic limit. The common Hölder estimates pass to the limit, including finite threshold endpoints.

Write

$$
v(s)=\sqrt{\frac{s-4}{s}},\qquad t_s(z)=\frac{s-4}{2}(z-1).
$$

The partial-wave definition becomes

$$
a_{j,\ell}(s)=\frac{v(s)}4\int_{-1}^1 A_j(s+i0,t_s(z))P_\ell(z)\,dz.
$$

For each compact physical energy interval and every fixed $\ell$, uniform boundary convergence therefore gives uniform convergence of $a_{j,\ell}$ to $a_\ell$. In fact the error bound is independent of $\ell$, since $|P_\ell(z)|\le1$ on $[-1,1]$. Boundedness of the amplitudes at threshold gives $a_\ell(4)=0$.

Fix any $s\in(4,16)$ and integer $\ell\ge0$. Eventually $4+1/j\le s$, $\ell\le L_j$, and the elastic residual tends to zero. Thus exact elastic unitarity holds. The same argument at each $s>16$ gives $\operatorname{Im}a_\ell\ge|a_\ell|^2$. If $a=x+iy$, this inequality is equivalent to $x^2+(y-1/2)^2\le1/4$, so it also implies $0\le y\le1$. Continuity gives the required elastic identity at $s=16$.

Finally, fix any finite $s\ge s_*$. Eventually $s\le R_j$, and uniform boundary convergence at $(s,0)$ passes the forward lower bound to $A$. The coefficient and the onset energy were independent of $j$, so the conclusion holds for every $s\ge s_*$. No exchange of an asymptotic limit with $j\to\infty$ is used. The [positive-transfer estimate](obstruction-route.md#positive-transfer-growth), applied to the now unitary limit, supplies a finite upper limsup from its polynomial bound. Enlarging the onset energy if necessary gives the requested two-sided inequality. Thus no separate uniform upper cross-section estimate on the approximating sequence is required.

## Energy grid estimate

The continuum energy conditions can be obtained from a sufficiently fine grid when the uniform regularity constants are known. This observation does not eliminate the need for a growing spin cutoff or for uniform analytic control.

On the compact physical region $4\le s\le R$, suppose $|A_j|\le M_R$ and the boundary Hölder constant is $H_R$, both independent of $j$. Since

$$
|t_s(z)-t_r(z)|\le|s-r|,\qquad
|v(s)-v(r)|\le\tfrac12|s-r|^{1/2},
$$

the integral formula gives, uniformly in $j$ and $\ell$,

$$
|a_{j,\ell}(s)-a_{j,\ell}(r)|
\le\omega_R(|s-r|),\qquad
\omega_R(h)=\frac{M_R}{4}h^{1/2}+2^{\mu/2-1}H_Rh^\mu.
$$

Also $|a_{j,\ell}|\le M_R/2$. For $d(a)=\operatorname{Im}a-|a|^2$,

$$
|d(a_{j,\ell}(s))-d(a_{j,\ell}(r))|
\le(1+M_R)\omega_R(|s-r|).
$$

Thus a grid with covering radius $h_j$ and residual tolerance $\delta_j$ controls the continuum residual by $\delta_j+(1+M_{R_j})\omega_{R_j}(h_j)$. One must choose $h_j$ so this expression tends to zero. A fixed grid without a modulus gives no such result.

For the forward bound, set $g(s)=8\pi/[\sqrt{s(s-4)}(\log s)^2]$. On $[s_*,R]$ the cross-section ratio has modulus at most

$$
\|g\|_\infty H_R h^\mu+M_R\|g'\|_\infty h.
$$

Grid lower bounds with a fixed positive margin, combined with a mesh that makes this error smaller than that margin, imply the continuum version of hypothesis 4.

## Consequence for a finite ansatz

An amplitude may tend to a constant at fixed $t$ for every finite ansatz size and still converge on compact energy intervals to a growing amplitude. That fact alone neither proves nor rules out the proposition. The criterion only needs growth on expanding intervals; it requires a fixed positive lower coefficient and fixed onset energy on those intervals.

The numerical study [Cross-Section Bootstrap, Appendix G.2](../input/arxiv-2506.04313v1/source/main_submit.tex) explicitly describes the finite-size constant asymptotic behavior and a growing intermediate-energy plateau (source lines 1035–1053). It also describes increasing threshold structure (lines 988–1002). These observations do not provide the uniform polynomial bound, uniform regularity, vanishing elastic residual, or fixed-coefficient lower bound required here. The threshold issue is relevant because interior normal-family convergence alone does not prevent a limiting boundary singularity.

## Research implication

A productive approximation scheme must evolve the energy range, the spin range, and the energy mesh together, while controlling one analytic family all the way to its boundary. Uniform estimates are the missing mathematical content. Solving a finite grid more accurately, without those estimates, does not close this route.

The next constructive target is a family with an explicit analytic high-energy tail and nonlinear elastic completion, for which these compactness constants can be estimated. No such family is established in this note.
