# Search log

> This package omits the external script described here.

Claim: The sharp impulse threshold for real two-tap convolution at unlimited depth
Role: novelty.
Written with the external script (the literature-search skill).

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-27T15:42:02Z | oeis |  |  | 0,5,6,1,7,3,4,0 | 0 | 0 | records/20261227T154202Z-oeis-0-5-6-1-7-3-4-0.json |
| 2026-12-27T15:42:02Z | arxiv |  |  | all:"linear convolutional networks" AND all:"real roots" | 0 | 0 | records/20261227T154202Z-arxiv-all-linear-convolutional-networks-and-al.json |
| 2026-12-27T15:42:02Z | hexagon |  |  | two-tap convolution impulse response sparse approximation real rooted polynomial | 0 | 0 | records/20261227T154202Z-hexagon-two-tap-convolution-impulse-response-spa.json |
| 2026-12-27T15:42:12Z | scholar |  | novelty | "real-rooted polynomials" sparse coefficient bounds Euclidean distance hyperbolic polynomials |  | 6 | records/20261227T154212Z-scholar-real-rooted-polynomials-sparse-coefficie.json |
| 2026-12-27T15:42:02Z | datacite |  |  | Kohn AND (conjecture OR convolutional) | 112 | 10 | records/20261227T154202Z-datacite-kohn-and-conjecture-or-convolutional.json |
| 2026-12-27T15:42:12Z | core |  | novelty | separated frequencies Fourier coefficients concentration inequalities trigonometric polynomials | 6625244 | 10 | records/20261227T154212Z-core-separated-frequencies-fourier-coefficien.json |
| 2026-12-27T15:43:07Z | hexagon |  |  | Krawtchouk polynomials | 4 | 4 | records/20261227T154307Z-hexagon-krawtchouk-polynomials.json |
| 2026-12-27T15:43:07Z | arxiv |  |  | ti:"linear convolutional networks" | 7 | 7 | records/20261227T154307Z-arxiv-ti-linear-convolutional-networks.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | arxiv | https://arxiv.org/abs/2108.01538 | Geometry of Linear Convolutional Networks | relative | Lemma 4.2, p. 9: “at least e := \|{ki: ki is even}\| real roots (counted with multiplicity)” [notation normalized]. Lemma 6.3, p. 24: “equivalent to the Euclidean distance between w and u”. |
| C2 | arxiv | https://arxiv.org/abs/2304.05752 | Function Space and Critical Points of Linear Convolutional Networks | relative | Theorem 2.11, p. 10: “critical values w correspond to polynomials π1(w) in the discriminant hypersurface” |
| C3 | arxiv | https://arxiv.org/abs/2401.16613 | Algebraic Complexity and Neurovariety of Linear Convolutional Networks | relative | Abstract: “the number of all complex critical points in the optimization of such a network is equal to the generic Euclidean distance degree” |
| C4 | web | https://arxiv.org/abs/2004.03701 | Optimal periodicity searching: Revisiting the Fast Folding Algorithm for large-scale pulsar surveys | relative | Appendix A3, p. 19, (A10): E(u) = (π/u²)^(1/4) erf(u/√2). “We find numerically that E reaches its maximum” at 1.40. |
| C5 | web | https://dlmf.nist.gov/18.23#E3 | DLMF §18.23 Hahn Class: Generating Functions | relative | (18.23.3) “(1−((1−p)/p)z)^x(1+z)^(N−x) = ∑_{n=0}^N binom(N,n) K_n(x;p,N) z^n” [linearized] |
| C6 | web | https://arxiv.org/abs/math/0501042 | Asymptotic analysis of the Krawtchouk polynomials by the WKB method | relative | Abstract: “We obtain asymptotic approximations valid in the whole domain [0, N] × [0, N]” |
| C7 | web | https://www.sciencedirect.com/science/article/pii/S0377042798001836 | Strong asymptotics for Krawtchouk polynomials | relative | Abstract: “We show how our strong asymptotics describes the limiting distribution of the zeros of the Krawtchouk polynomials.” |
| C8 | web | https://doi.org/10.1007/BF01158428 | Asymptotic properties of Krawtchouk polynomials | relative | MaRDI Q1120710 review: “a new uniform asymptotic form” as n=O(N^(1/3))→∞. |
| C9 | web | https://arxiv.org/abs/0707.3023 | Integral concentration of idempotent trigonometric polynomials with gaps | relative | Theorem 7, p. 5: “for p = 2 requiring arbitrarily large gaps would decrease the level of concentration to 0.” |
| C10 | web | https://arxiv.org/abs/0811.4576 | Concentration of the integral norm of idempotents | relative | Abstract: “New results of the present work concern L¹ concentration” |
| C11 | web | https://arxiv.org/abs/2012.03530 | An Inequality for Coefficients of the Real-rooted Polynomials | relative | Abstract: “is a polynomial with real zeros only” with coefficients binom(n,k) a_k. Display bounds the ratio of successive Turán differences. |
| C12 | core | https://core.ac.uk/works/2790954 | A note on some extremal problems for trigonometric polynomials | irrelevant | Dortmund abstract: “minimal sup-norm on the interval [−π,π], where one coefficient in the polynomial” has been fixed. |

## Unavailable

## Not searched

- Unindexed seminar notes, private manuscripts and print-only books were outside this screen. EconStor served a bot challenge for C12. The Dortmund abstract was accessible. Search results were ranked samples, including only ten CORE and ten DataCite records.

<!-- every source not reached: books in print, paywalled sources, sites that refused -->

## Restatements

A. Approximation theory of real-rooted polynomials. For integers d ≥ 4, K ≥ 2 take every nonzero real polynomial of finite degree with only real zeros (constants allowed), padded to any degree bound L ≥ max(1, degree). T restricts the rays to z^s(1+z)^a(1−z)^b for nonnegative integer s,a,b. These classes follow by factoring over the reals or listing the nonzero ternary factors. On K indices in [0,L] with successive gaps ≥ d maximize the sum of absolute coefficients divided by the Euclidean norm of all coefficients. The square of this supremum is G by optimizing signs and scalar projection. Search for sparse coefficient inequalities or distance to the hyperbolic locus.

B. Fourier analysis. On the circle with measure dθ/(2π), take H(e^{iθ}) as in the question, nonzero, all finite L ≥ 1. G is the supremum of squared absolute inner product with a signed sum of K exponentials at frequencies in {0,…,L} separated by ≥ d, divided by the integral of |H|² (no K divisor). Parseval gives the projection formula. Pushing normalized spectral energy through x=cos θ gives p with t=2ab/(a²+b²) per tap, dropping zero t and grouping repetitions. T permits only ±1 for nonzero t. The energy alone does not specify phase. Search leads include separated Fourier sampling bounds and concentration of square roots of spectral densities.

For both formulations seek finite first K with G>1 at each d, limiting first K/d equal to C, and G→max(1,ρ/C) for every K/d→ρ>0 with eventual equality to one below C. Real C=1/(2R), R the supremum of squared integral of √p over E divided by Lebesgue length of E, initially all finite products and measurable E of positive length in (−1,1). Seek reduction to nine distinct nonzero t and three intervals, also attainment and reduction at every fixed total multiplicity cap N≥0. T has C=1/sup_{u>0}(√(2π) erf(u)²/u). Compare strict real bounds (0.5,0.503874), T bounds (0.5617340,0.5617341) and ratio >1.1148.

- A on Scholar, query `"real-rooted polynomials" sparse coefficient bounds Euclidean distance hyperbolic polynomials`, returned six tangential results on topics including integer polynomials and sparsification. Web query `"real-rooted polynomials" sparse coefficients norm inequalities separated indices` led to C11. The arXiv title search in the table led to C1–C3.
- B on CORE, query `separated frequencies Fourier coefficients concentration inequalities trigonometric polynomials`, returned ten broadly matched results including C12 and repeated elementary trigonometric inequalities. Web query `site:arxiv.org Fourier concentration idempotents gaps measurable sets L2` located C9–C10.

## Additional web screening

- `"two-tap" convolution "impulse" sparse approximation ternary threshold 0.561734`, `"0.561734" erf Gaussian threshold convolution "0.503874"` and `"impulse threshold" "two-tap" convolution spikes ternary site:hexagonmath.org OR site:arxiv.org OR site:github.com` produced no matching theorem.
- `site:arxiv.org Gaussian pulse "boxcar" optimum width S/N 0.94` led to C4.
- `Krawtchouk polynomials generating function site:dlmf.nist.gov 18.23`, `site:arxiv.org Krawtchouk ray method asymptotic analysis Dominici polynomials entire domain` and `"Krawtchouk" "asymptotics" strong uniform estimates discrete polynomials Lp norms asymptotic analysis Dominici` led to C5–C8.
- `"Krawtchouk" "separated" maximum sum absolute values coefficients binomial difference norm gaps` found no corresponding sampling result.
- `"Hellinger" closest uniform distribution polynomial density arcsine optimal interval log concave extremal` and `"real-rooted" "arcsine measure" extremal polynomials ratio L1 L2 polynomial products interval` returned density estimation and zero distribution work. No matching finite-factor reduction surfaced.
- C12 abstract via `"A note on some extremal problems for trigonometric polynomials" Dette maximization` at https://eldorado.tu-dortmund.de/server/api/core/bitstreams/4f267e2e-134a-4473-a219-f6fa453b6a9e/content

## Specialization and implication checks

Targeted theorem, formula and abstract screening. The comparisons include the relevant results cited in the inspected passages. No full-text coverage of every reference is assumed.

- C1 with L filters of size two has e=L real projective roots in degree L. Roots at infinity permit padding. White input covariance in Lemma 6.3 gives Euclidean filter loss up to scale. This identifies the feasible set and objective for each architecture. C2 at unit strides detects zero layers or shared roots, and C3 counts complex critical points. These give no optimal distance values for signed separated targets. Even a critical point count leaves selection and uniform estimates across L open.
- In C4 write v=w/(2σ). Equation A10 gives E(v)²=√π erf(v/√2)²/v. With v=√2 u the supremum is 1/(2τ). The continuous Gaussian calculation is prior. It assumes the pulse shape and a contiguous boxcar. It gives no uniform bound over mixed ternary products and arbitrary separated samples or exact subcritical equality.
- C5 with p=1/2, x=b and N=a+b yields the coefficient binom(N,j) K_j(b;1/2,N) up to sign and delay. N=0 is a pure delay. C6–C8 describe polynomial asymptotics or zeros, including a restricted degree range in C8. Pointwise profiles do not directly optimize sums on movable separated indices relative to the full coefficient norm, including near single delays.
- C9 Theorem 7 concerns the share of an idempotent's own integral on a set. Even for positive spike signs its p=2 gap exception addresses a different quantity from correlation with a second polynomial. C10 develops the L¹ case. C11 bounds adjacent binomially rescaled differences with denominators requiring care at zeros. It gives no global sparse norm estimate. C12 fixes one coefficient and minimizes a supremum norm without a real-root constraint.
- The density objective is squared Hellinger affinity to the uniform law on E. No candidate supplied a reduction of this joint optimization to nine distinct tilts and three intervals, including under every total multiplicity cap. The cited ingredients do not directly establish the limiting gain curves or strict threshold comparison. The supplied local screen reported zero hits in eleven repositories.
