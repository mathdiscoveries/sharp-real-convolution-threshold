# The sharp real convolution threshold

This Lean 4 development studies finite products of real or ternary two-tap
filters and a related optimization over densities. **All eight compared
statements are proved**, without external hypotheses.

## What the library proves

At a positive integer depth \(L\), write the response as
\(\prod_i(a_i+b_i X)=\sum_{j=0}^L h_j X^j\). For a gap \(d\ge4\) and count
\(k\ge2\), choose exactly \(k\) indices in that range at pairwise distances
at least \(d\). Choose the signs of the unit impulses and the final real scale
freely. The gain is the supremum of \(k\) minus the squared error over all
these choices, all depths and all admissible taps.

* `strict_win_iff` characterizes gain above one for any tap alphabet by the
  existence of an admissible response and support \(S\) satisfying
  \((\sum_{j\in S}|h_j|)^2>\sum_{j=0}^L h_j^2\).
* `thresholds_finite` proves that for each such gap both real taps and taps
  in \(\{-1,0,1\}\) have a least winning count from two onwards. The proof
  uses one residue class of the binomial row at depth \(d^4\).

For a finite list of tilts in \([-1,1]\), normalize
\(\prod_i(1+t_i x)/\sqrt{1-x^2}\) to a probability density \(p\) on
\((-1,1)\). The objective for a positive-length Lebesgue measurable subset
\(E\) is \((\int_E\sqrt p)^2/|E|\).

* `density_reduction` proves that the supremum is unchanged by using at most
  nine distinct nonzero tilts of arbitrary positive integer multiplicity and
  a union of at most three intervals.
* `bounded_density_maximum` proves that the two families have a common
  maximum under each nonnegative integer bound on total multiplicity,
  including the empty product at budget zero.

Writing \(R\) for the unrestricted supremum and \(\gamma=1/(2R)\),
`Gap.lean` proves \(0<R\le 1-10^{-66}/4\) together with the positivity
result in `Constants.lean`. Thus \(\gamma>1/2\) even with unbounded
multiplicities.

`Symmetric.lean` proves \(\gamma<0.503874\) by integrating twelve polynomial
lower bounds for a fixed symmetric pair of tilts. It also proves
\(\tau/\gamma>1.1148\).

The separate Gaussian calculation in `Tau.lean` proves
\(0.5617340<\tau<0.5617341\) for the reciprocal supremum defined in
`Definitions.lean`.

* `gain_limits` treats counts \(K(d)\) that are at least two for all integer
  gaps \(d\ge4\) and have \(K(d)/d\to\rho\) for a positive finite \(\rho\). The
  gain tends to \(\max(1,\rho/\gamma)\) for real taps and to
  \(\max(1,\rho/\tau)\) for ternary taps. It equals one for all sufficiently
  large gaps if \(\rho<\gamma\) or \(\rho<\tau\), respectively.
* `sharp_thresholds` proves that the least winning count divided by the gap
  tends to \(\gamma\) for real taps and to \(\tau\) for ternary taps, with
  \(1/2<\gamma<0.503874<0.51<\tau\).
* `threshold_ratio` proves that the ratio of the ternary to the real least
  winning count tends to \(\tau/\gamma\), which exceeds \(1.1148\).
* `real_impulse_limit` states the real threshold limit directly in terms of
  coefficients, with all finite products and Borel sets in the formula for the
  constant.

## Files and build

The source statements and mathematical argument are in [the target](sources/target.md)
and [the proof](sources/proof.md). The [proof map](sources/lean-proof.md)
names the theorem for each step and describes the alternative arguments.

The project uses Lean and Mathlib v4.35.0. From this directory,
`lake build` builds the default targets. The module
`SharpImpulseThresholdRealTwoTapConvolution.Verify` prints the axioms of the
proved declarations. The proved library uses only `propext`, `Classical.choice`
and `Quot.sound`.

`Challenge.lean` contains the comparison statements with proof placeholders.
`Solution.lean` imports the library, which proves the same eight statements.
[BARRIERS.md](BARRIERS.md) lists the file of each proof.

## Attribution

Tyler B. Hughes designed and operated the research system. AI systems
developed the mathematical argument. AI systems generated and checked the
Lean proofs. No human mathematician has yet refereed the proof. The software
is distributed under the Apache License 2.0.

## Prior Work and Antecedents

- Aline Bonami and Szilárd Gy. Révész, *Integral concentration of idempotent trigonometric polynomials with gaps*, [arXiv:0707.3023](https://arxiv.org/abs/0707.3023). Concerns the share of the integral of an idempotent trigonometric polynomial on a set when its frequencies have large gaps. It does not treat correlation with a real two-tap response, the quantity in `real_impulse_limit`.
- Aline Bonami and Szilárd Gy. Révész, *Concentration of the integral norm of idempotents*, [arXiv:0811.4576](https://arxiv.org/abs/0811.4576). Concerns concentration of the L¹ norm of idempotent trigonometric polynomials. Related to the separated frequencies in `gain_limits`.
- V. Morello, E. D. Barr, B. W. Stappers, E. F. Keane, and A. G. Lyne, *Optimal periodicity searching: Revisiting the Fast Folding Algorithm for large-scale pulsar surveys*, [arXiv:2004.03701](https://arxiv.org/abs/2004.03701). Gives the signal-to-noise ratio of a Gaussian pulse in a contiguous window, with a numerical maximum. Up to scaling its square is the function whose supremum defines `tau` in `sharp_thresholds`.
- Jeremy J. F. Guo, *An Inequality for Coefficients of the Real-rooted Polynomials*, [arXiv:2012.03530](https://arxiv.org/abs/2012.03530). Bounds coefficients of polynomials with only real zeros. Related to the response polynomials in `strict_win_iff`.
- Kathlén Kohn, Thomas Merkh, Guido Montúfar, and Matthew Trager, *Geometry of Linear Convolutional Networks*, [arXiv:2108.01538](https://arxiv.org/abs/2108.01538). Describes the functions and squared-error objectives of linear convolutional networks through polynomial factorization. This is the setting of `strict_win_iff`.
- Kathlén Kohn, Guido Montúfar, Vahid Shahverdi, and Matthew Trager, *Function Space and Critical Points of Linear Convolutional Networks*, [arXiv:2304.05752](https://arxiv.org/abs/2304.05752). Characterizes critical points of linear convolutional networks. Related to the optimization in `gain_limits`.
- Vahid Shahverdi, *Algebraic Complexity and Neurovariety of Linear Convolutional Networks*, [arXiv:2401.16613](https://arxiv.org/abs/2401.16613). Counts the complex critical points in optimization of linear convolutional networks. Related to the optimization in `gain_limits`.
- Roelof Koekoek and René F. Swarttouw, *The Askey-scheme of hypergeometric orthogonal polynomials and its q-analogue*, [arXiv:math/9602214](https://arxiv.org/abs/math/9602214). The finite generating function at parameter one half identifies the coefficients of the signed binomial products in gain_limits.
- Diego Dominici, *Asymptotic analysis of the Krawtchouk polynomials by the WKB method*, [arXiv:math/0501042](https://arxiv.org/abs/math/0501042). Gives asymptotic approximations of Krawtchouk polynomials. At p=q=1/2, the coefficient of z^j in (1+z)^a(1−z)^b is (−2)^j times Dominici’s K_j(b) with N=a+b, by his equation (1). Account separately for any overall sign or delay.
- I. I. Sharapudinov, *Asymptotic properties of Krawtchouk polynomials*, [doi:10.1007/bf01158428](https://doi.org/10.1007/bf01158428). The bibliographic record and review abstract describe uniform asymptotics in a restricted range of degrees. Related to the ternary part of `gain_limits`.

- Mourad E. H. Ismail, Plamen Simeonov, *Strong asymptotics for Krawtchouk polynomials*, [source](https://doi.org/10.1016/S0377-0427(98)00183-6). The published abstract describes strong asymptotics and zeros. The gain problem optimizes separated sites.

- El Mehdi Achour, Kathlén Kohn, Holger Rauhut, *The Riemannian Geometry Associated to Gradient Flows of Linear Convolutional Networks*, [source](https://arxiv.org/abs/2507.06367). Studies the geometry of learning dynamics in linear convolutional networks.

- Aleksei Minabutdinov, *The higher order asymptotic expansion of the Krawtchouk polynomials*, [source](https://arxiv.org/abs/1508.07421). The bounded central variable and fixed degree in the Hermite expansion differ from arbitrary varying rows.

- Naomi Kirshner, Alex Samorodnitsky, *A moment ratio bound for polynomials and some extremal properties of Krawchouk polynomials and Hamming spheres*, [source](https://arxiv.org/abs/1909.11929). Compares moments on the Boolean cube, which weights levels by multiplicity.

- Jean-Bernard Baillon, Roberto Cominetti, José Vaisman, *A sharp uniform bound for the distribution of sums of Bernoulli trials*, [source](https://arxiv.org/abs/0806.2350). The binomial atom bound is related to the collision estimate for thresholds_finite.

- Persi Diaconis, Laurent Saloff-Coste, *Convolution powers of complex functions on Z*, [source](https://arxiv.org/abs/1205.6490). Parity in the Bernoulli walk gives the even lattice mechanism of the lower construction for gain_limits.

- Evan Randles, Laurent Saloff-Coste, *On the convolution powers of complex functions on Z*, [source](https://arxiv.org/abs/1212.4700). Studies local behavior of repeated convolution of a fixed complex sequence.

- Evan Randles, *Local Limit Theorems for Complex Functions on Z^d*, [source](https://arxiv.org/abs/2201.01319). Gives local limits for convolution powers under conditions on Fourier maxima.

- Pedro H. Alves, Evan Randles, José M. Valdovinos, *Generalized Gaussian Estimates and Local Limit Theorems for Discrete Convolution Powers of Complex Functions: The d-dimensional case*, [source](https://arxiv.org/abs/2602.13437). Higher order Gaussian estimates for a fixed kernel provide context for gain_limits with varying taps.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
