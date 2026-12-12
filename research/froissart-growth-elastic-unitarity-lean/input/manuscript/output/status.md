# Froissart growth with exact elastic unitarity

Status on 2026-11-15: **affirmative construction assembled; independent review outstanding**. The result concerns exactly the supplied [class and proposition](../input/61-froissart-growth-elastic-unitarity.md). The main proof, its parameter choices, the order of the small-coupling restrictions, and a requirement-by-requirement audit are in [existence-proof.md](existence-proof.md).

## Conclusion

The assembled argument constructs an identical-scalar amplitude with the required analytic domain, Hermitian analyticity, full crossing, global polynomial bound, locally Hölder finite bank values, exact elastic unitarity below 16, and every partial-wave inelastic inequality above 16. It has the stronger asymptotic property

$$
\lim_{s\to\infty}\frac{\sigma_A(s)}{(\log s)^2}=\varepsilon c_B>0.
$$

The amplitude is actually elastic through 17. This is compatible with the formal question's non-strict inequalities above 16; no strictly positive production probability immediately above 16 is required. The heavy double spectral compensator is signed. No full multiparticle S-matrix, sharp Froissart coefficient, or local-QFT reconstruction is claimed.

The conclusion is based on the recorded analytic derivations. It has not been independently reviewed or formally verified. The proof's most review-sensitive steps are the mixed weighted operator estimate, the integrated contour estimate, and preservation of the phase cone under the full coupled map.

## Construction

The amplitude has the form

$$
A=\varepsilon B+C_2(q_\varepsilon)+U(q_\varepsilon).
$$

Here $B$ is an explicit delayed-threshold Froissart seed, $q_\varepsilon$ is the fixed point of the Mandelstam quadratic map with an energy-dependent spectral filter, $C_2$ is a twice-subtracted crossing reconstruction, and $U$ is a compact single-spectral lift solving the S-wave equation inside the map.

The decisive correction to the earlier assembly was to use a fixed positive majorant and buffer sized for the whole small ball. A buffer proportional to the norm of each unknown row need not be Lipschitz in the mixed energy Hölder topology. The fixed choice retains the phase estimate and makes the coupled contraction well defined.

The concrete geometry is

$$
T=17,\quad H=17.5,\quad L=18,\quad
[R_1,R_2]=[18.5,20],\quad Y=144/7.
$$

With $q_0=0.98$, $\kappa=0.1$, $\mu=1/8$, logarithmic weight exponent 2, and filter baseline at least 6, the heavy spectral growth exponent is about $1.37380<3/2$. This permits a global two-subtraction construction, leaving only the S-wave identity outside the double spectral equation.

## Proof component

| Component | Established role | Detailed derivation |
| --- | --- | --- |
| Delayed seed | Positive Froissart coefficient, bounded high-energy waves, and absorptive positivity at every energy above 17 | [Seed](../work/delayed-seed.md), [finite-energy extension](../work/seed-finite-energy.md) |
| Elastic kernel | Bilinear size control and mixed Hölder estimates, including the moving Landau threshold | [Full kernel](../work/full-kernel-norm.md), [weighted regularity](../work/weighted-regularity.md) |
| Signed filter | Preserves core spectral data, suppresses physical transfer growth, and preserves absorptive partial-wave positivity | [Conformal filter](../work/conformal-spectral-filter.md) |
| Crossing reconstruction | Global holomorphy, prescribed discontinuities, subleading forward correction, and exact feedback formulas | [Reconstruction](../work/filtered-reconstruction.md) |
| Scalar completion | Solves the missing S wave, including the existing background absorption and the prescribed positive defect above 17 | [S-wave lift](../work/elastic-low-wave.md), [finite-energy margin](../work/finite-energy-margin.md) |
| Coupled contraction | Constructs the fixed point, preserves the positive core, and proves exact elasticity through 17 | [Coupled map](../work/coupled-map.md), [phase mechanism](../work/elastic-phase.md) |
| High-energy inequality | Covers low, intermediate, and far-spin ranges with constants uniform in a preliminary coupling interval | [Initial margin](../work/high-energy-margin.md), [integrated upper bound](../work/intermediate-spin-upper.md), [uniform lower bound](../work/intermediate-spin-lower.md) |
| Finite-energy bridge | Covers the delayed threshold, signed heavy band, and any fixed interval before the asymptotic onset | [Finite-energy margin](../work/finite-energy-margin.md) |

## Intermediate-spin resolution

The last high-energy gap is closed by retaining the exact $1/s$ factor in the Legendre contour projection and optimizing the positive Laplace lower bound over filter degrees beyond the first retained degree. For $\lambda=\ell/(\sqrt s\log s)$, the relevant rates are

$$
\mathcal U_2(\lambda)=\inf_{0\le t\le2}[p(t)-2\lambda\sqrt t],
$$

$$
\mathcal L_b(\lambda)=1+\inf_{0\le t\le b}
\left[\kappa\log\frac{r(t)}{r(b)}-2\lambda\sqrt t\right],
\qquad b=4.1.
$$

Their quadratic gap obeys $2\mathcal U_2-\mathcal L_b-1\le-\Delta$ with $\Delta\simeq0.016026>0$. The nonlinear seed forces the required positive light-strip floor. This joins the earlier low-spin and far-tail estimates. Upper size bounds and absorptive positivity alone would not suffice, as the recorded counterexample demonstrates.

The asymptotic onset is selected uniformly for all couplings in an initial small interval. A compact-energy argument is then applied before making the final coupling smaller. This order avoids leaving an uncovered energy interval or making a circular smallness choice.

## Requirement audit

The [main proof's audit](existence-proof.md#requirement-audit) covers all five numbered conditions, both threshold limits, and the uniform high-energy quantifiers. Every spin is covered: odd waves vanish; the S wave is solved explicitly; higher elastic waves follow from the Mandelstam product identity; and the inelastic proof partitions all energies and all remaining spin ranges. The ordinary positive limit supplies finite $c_-,c_+$ and one finite $s_*>16$ as required.

No finite numerical grid is used as evidence for these universal statements. Scalar evaluations displayed the strict parameter margins, and local file-link and whitespace checks verified the research record's organization; those checks do not certify the mathematics.

## Record and review

The earlier necessary bounds, failed fixed-profile cancellations, and compactness alternative remain available in [the obstruction note](../work/obstruction-route.md), [the cancellation note](../work/spectral-cancellation.md), and [the compactness note](../work/compactness-route.md). [The source update](../work/source-update.md) records the limited literature check. The pinned input and `ENTRY.md` were left unchanged.

The exploration objective has an affirmative answer in the assembled argument. Independent review is the next appropriate task; it was deliberately not expanded into a separate review campaign during this exploration, in accordance with the entry's instruction to prioritize research.
