# 61. Froissart growth with exact elastic unitarity

[Main comparison table](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/hep-th-open-problems-significance-2026-09-28.md#problem-61) · [Evaluation criteria](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/evaluation-criteria-v2-2026-09-28.md) · [Research record](https://github.com/CAMELLYA8000/theoretical-physics--problem-atlas--chimingchang/blob/c239c9dc470205da00724fa3d3b5600855714993/research/records/hep-th-expansion-smatrix-resurgence-thermalization-2026-10-09.md)

Stable problem ID: 61. Reviewed 2026-10-09. **Well-posedness: Pass for the specified candidate formulation. Precision: A. Open status: Supported open.**

Current significance reviewed 2026-10-09.

**Specified proposition.** In four spacetime dimensions, does there exist an identical-scalar amplitude satisfying the analytic and unitarity conditions below whose total cross section grows as $\Theta((\log s)^2)$? Fix the mass unit $m=1$ and $u=4-s-t$. The proposed affirmative statement is an existence theorem in the following class $\mathcal A_K$, based on the numbered assumptions 1–5 of [Kupsch, 0801.4871v3, §2, pp.3–4](https://arxiv.org/pdf/0801.4871v3), with boundary regularity made explicit.

1. **Analytic domain and reality.** $A(s,t)$ is holomorphic on
   $$
   D=\{(s,t)\in\mathbb C^2:s,t,4-s-t\notin[4,\infty)\},
   $$
   and obeys Hermitian analyticity,
   $$
   A(\bar s,\bar t)=\overline{A(s,t)}.
   $$

2. **Crossing.** The amplitude is invariant under every permutation of the three Mandelstam variables $(s,t,u)$.

3. **Growth and boundary values.** There are finite constants $C,n>0$ such that
   $$
   |A(s,t)|\le C(1+|s|+|t|)^n\qquad((s,t)\in D).
   $$
   Boundary values exist on each bank of the cuts, including their finite threshold endpoints. On every compact subset $K$ of each closed boundary bank, these values obey a Hölder estimate
   $$
   |A(x)-A(y)|\le C_K\|x-y\|^\mu\qquad(x,y\in K)
   $$
   with one exponent $0<\mu\le\tfrac12$ and a finite constant $C_K$ allowed to depend on $K$ and the bank. Here $x,y$ denote the boundary coordinates $(s,t)$, and different banks are not identified across a discontinuity. No global unweighted Hölder constant is imposed.

4. **Partial waves and exact elastic unitarity.** For each integer $\ell\ge0$ and each real $s>4$, set
   $$
   a_\ell(s)=\frac{1}{2\sqrt{s(s-4)}}\int_{4-s}^{0}
   A(s+i0,t)P_\ell\!\left(1+\frac{2t}{s-4}\right)\,dt,
   $$
   where $P_\ell$ is the Legendre polynomial. Require
   $$
   \operatorname{Im}a_\ell(s)=|a_\ell(s)|^2
   \qquad(4<s<16,\ \ell=0,1,2,\ldots).
   $$
   In this convention $S_\ell(s)=1+2i a_\ell(s)$; the displayed identity is $|S_\ell(s)|=1$. Odd partial waves vanish by crossing.

5. **Inelastic unitarity inequalities.** At every real $s>16$ and every integer $\ell\ge0$, require
   $$
   1\ge\operatorname{Im}a_\ell(s)\ge|a_\ell(s)|^2.
   $$
   Partial-wave values at $s=4$ and $s=16$ are understood by continuous limits. In particular $a_\ell(4)=0$ and the elastic identity persists at $s=16$ by continuity. The inequalities are equivalent to $|S_\ell(s)|\le1$.

The first inelastic threshold is fixed at $s=16$, as in the classical setup with no odd-particle production. No positivity assumption is made on the double spectral density. A full family of multiparticle amplitudes is not part of the admissible data.

Use the source's optical-theorem normalization
$$
\sigma_A(s)=\frac{8\pi\,\operatorname{Im}A(s+i0,0)}{\sqrt{s(s-4)}}.
$$
The proposition is
$$
\exists A\in\mathcal A_K\ \exists\,0<c_-\le c_+<\infty\ \exists s_*>16:
\quad
c_-\le\frac{\sigma_A(s)}{(\log s)^2}\le c_+
\quad\text{for every }s\ge s_*.
$$
Equivalently, the normalized cross section has strictly positive liminf and finite limsup. There is no prescribed coefficient, no requirement that the normalized cross section converge, and no claim that this amplitude maximizes a finite-energy observable.

**Precision A.** The analytic class, reality, boundary regularity, thresholds, normalization, infinitely many unitarity constraints and high-energy quantifiers are fixed. The constants in the growth and regularity assumptions belong to the existential data. Existence of an amplitude is the target rather than an assumed preliminary result. The local Hölder prescription avoids an unweighted global regularity condition that would incorrectly exclude the desired growth.

**Scope: candidate formalization / conditional version.** This is a fixed version of qualitative Froissart saturation in a classical Mandelstam-analytic four-point class. It tests compatibility of logarithmically growing cross sections with exact elastic identities and crossing. It does not ask for the sharp coefficient in the Froissart–Martin upper bound, a QCD amplitude, a full unitary multiparticle S-matrix, or reconstruction of a local QFT. The selected analyticity and boundary assumptions are part of the question, not claimed consequences of every gapped QFT.

**Existing baseline, reviewed 2026-10-09.** The familiar logarithm-squared upper bound uses less than the complete set of elastic/crossing constraints. [Martin–Richard, hep-ph/0103283v1, §1, pp.4–5, equations (10)–(12)](https://arxiv.org/pdf/hep-ph/0103283v1) identifies the unresolved compatibility of qualitative saturation with the exact identity below the first production threshold. The question is therefore stronger than writing a crossing-symmetric function with bounded partial waves.

[Kupsch, 0801.4871v3, §§1, 3.1, 4.1 and 5.3](https://arxiv.org/pdf/0801.4871v3) separates constructions with the exact elastic identity but decaying cross sections from growing constructions that satisfy the unitarity inequalities and omit that identity. These are different partial results. In the same source, §3.2 explains why positive double spectral functions would obstruct the intended growth; such positivity is not among the assumptions above.

Recent numerical and dispersive work provides tools and candidate amplitudes. [Tourkine–Zhiboedov, 2303.08839v1, discussion of multiparticle data and references 62, 87](https://arxiv.org/html/2303.08839v1) explicitly lists Froissart-saturating amplitudes among targets to encode in the dispersive-iteration framework. [Gümüş–Leflot–Tourkine–Zhiboedov, 2601.22145v1, §§6.2–6.3](https://arxiv.org/html/2601.22145v1#S6.SS2) distinguishes ordinary numerical bootstrap solutions from solutions respecting the detailed Atkinson–Mandelstam analytic structure, and treats uniform high-energy control as a separate challenge. These developments do not supply the stated existence theorem.

**Pure theoretical physics: Tier 2 (subdivision unresolved).** A complete affirmative resolution would establish that maximal logarithmic growth remains possible after imposing exact low-energy elastic unitarity and crossing simultaneously. It would close a substantive consistency question behind high-energy scattering models and identify the actual reach of these four-point constraints. The payoff stops short of showing that a particular QFT has this asymptotic behavior. Neither its age nor unknown construction methods increase the assessment.

**Mathematics: Tier 2, upper.** The direct contribution is qualitative sharpness of the logarithm-squared growth bound after simultaneously imposing crossing and exact elastic unitarity. Existing constructions establish these requirements separately from the desired growth. An admissible example would therefore settle a substantive gap in the extremal theory of analytic scattering amplitudes, rather than merely certify one numerical model. The theorem concerns an analytic function of two complex variables with prescribed boundary behavior and controlled asymptotics. A general QFT existence theorem or a classification of all such amplitudes would be additional results.

**Cross-field contribution.** Complex analyticity and nonlinear partial-wave constraints would give an exact existence statement for a physically interpreted high-energy cross section. The bridge is direct at the level of four-point scattering data; the relation to a complete theory remains an additional question.

**Plausible range and confidence.** Physics: Tier 2 lower–upper, medium confidence. Mathematics: Tier 2 lower–upper, medium confidence. These assessments concern an affirmative construction or existence proof. A negative answer would need separate evaluation according to the obstruction proved: failure of the specific two-sided-growth target alone does not imply a universal $o((\log s)^2)$ upper bound, because growth along selected energy sequences remains logically possible.

## Well-posedness and open-status check

**Verdict: precision A; supported open through 2026-10-09.** The check fixed local boundary regularity, the first production threshold and all-spin/all-energy quantifiers, then compared the intended existence theorem with classical and recent proposed saturating amplitudes.

- **Boundary regularity:** compact-dependent Hölder constants permit polynomial growth at large energy. Requiring one global unweighted constant would change the problem and contradict the intended forward growth. The bounded boundary class also excludes threshold poles.
- **Qualitative versus coefficient saturation:** the conclusion is $\Theta((\log s)^2)$ for all sufficiently large $s$. A positive finite ordinary limit is a stronger adjacent problem. Saturation of the optimal numerical coefficient is another separate problem.
- **The Gribov obstruction:** the theorem reviewed in Kupsch §3.3 excludes certain factorized asymptotics throughout a momentum-transfer interval. It does not disprove the forward-only growth target above.
- **The recent Froissart amplitude:** [Correia–Georgoudis–Guerrieri, 2506.04313v1, §III, equations (14)–(16), and Appendix G.2 after equation (64)](https://arxiv.org/html/2506.04313v1) imposes numerical inequality unitarity at finitely many spins with extra tail constraints. Each finite-ansatz amplitude tends to a constant at fixed momentum transfer; the proposed asymptotic growth needs an infinite-cutoff limit. The limiting threshold spin-2 state also requires a separate comparison with the regular boundary class here. This is not an exact solution of the stated proposition.
- **No full-theory inference:** satisfying a four-point inequality only specifies the norm available for omitted channels. It does not construct their amplitudes or enforce every multiparticle unitarity equation.

Targeted searches on 2026-10-09 included “Froissart amplitude proof”, “2506.04313 2026”, “saturate Froissart elastic unitarity”, and “Froissart existence 2025”. No reviewed source supplied a matching solution or no-go theorem. The pinned OpenAI-release catalog used in the preceding atlas review contained no relevant Froissart, Aks or Mandelstam entry. “Supported open” records these source checks, not a certificate that no solution exists elsewhere.

The existing amplitude entries concern perturbative identities, positive geometry or special planar observables; none contains this nonperturbative scattering-existence problem. The newer universal-optimizer conjecture and quantitative particle-production bounds remain separate candidate directions rather than extra conclusions of this entry.
