# Correspondence with the written proof

The directory and namespace are `SharpImpulseThresholdRealTwoTapConvolution`.
The section and equation numbers refer to `proof.md`. An entry marked as replaced
names the Lean argument used in place of the written one.

| Section | Argument | Lean proof |
|---|---|---|
| 1 | Scalar projection, choice of signs, zero response and strict win in (1) | `expand_gain`, `sum_abs_zero`, `scale_upper`, `optimal_scale`, `projection_le_gain`, `lt_gain_iff` and `strict_win_iff`. The matching signs and optimal scale attain the quotient, including the zero convention. |
| 1 | Translation, padding, monotonicity in the count and pure delay | `response_degree`, `energy_pad`, `pad_sites`, `pad_response`, `pad_gain`, `gain_mono` and `delay_gain` for alphabets containing zero and one, positive gaps and, for the baseline, positive counts. For the same alphabets `delay_response` realizes multiplication by any natural power of the indeterminate. |
| 1 | Tap parameters, their realization, circle inversion and energy in (2) | `tap_circle` and `realize_tilt` prove the parameter identity and converse. `circle_sum`, `half_cos`, `half_inversion` and `half_energy` give the unnormalized formulas on the half-circle. `arcsine_substitution`, `tap_energy`, `response_energy`, `response_normalization` and `normalized_spectrum` give the squared energy formula for nonzero tap pairs. |
| 1 | Phase derivative in (3) | `phase_fraction` gives the algebraic simplification with nonzero denominators. Replaced the argument derivative by the imaginary logarithmic derivative in `factor_nonzero`, `factor_deriv`, `factor_velocity` and `response_velocity` on the open half-circle for nonzero tap pairs. |
| 2 | Cauchy–Schwarz bound and affine change of density | `sqrt_average_bound`, `overlap_le_one`, `allValues_le_one` give the upper bound for the interval model. `affine_measurable`, `affine_integral`, `affine_overlap` and `affine_values` prove affine invariance for nonzero scales of either sign, including the Lebesgue completion. Positive real measure excludes infinite measure. |
| 2 | Poles and zeros of the logarithmic derivative, level cardinalities | Replaced by `slope_deriv`, `curvature_deriv`, `curvature_second`, `endpoint_slope`, `slope_cover`, `logProfile_eq`, `logProfile_deriv` and `level_cover`, using `rolle_cover`. This counts at most four points at each level of the unnormalized weight. |
| 2 | Upper level sets of prescribed length and reduction to three intervals | Replaced by `overlap_le_score`, `score_le_overlap`, `three_intervals` and `score_intervals`. The length is free. These give a cutoff of positive length for each positive score and a union of three intervals agreeing almost everywhere. |
| 2 | Continuity in the parameters and endpoints, including zero length, and compact maximization | Replaced by `arcsine_integrable`, `weight_bound`, `weight_integrable`, `root_integrable`, `weight_total_pos`, `overlap_weight`, `positive_full_overlap`, `benefit_continuous`, `score_continuous`, `score_maximum`, `exact_size_maximum` and `allValues_maximum`. Compactness is applied to the scalar cutoff and a fixed number of tilts. |
| 2 | First variation, sign changes, rational span and reduction to nine tilts | Replaced by `root_tangent`, `variation_bound`, `quadratic_test`, `variation_zero`, `weight_update`, `residual_zero`, `residual_moment`, `residual_sign`, `level_same_side`, `residual_cuts`, `consume_direction`, `merge_cut`, `moment_count`, `interior_count` and `nine_tilts`. These concern positive maxima over the tilt box and nonnegative scalars at a fixed list length. |
| 2 | Comparison of the two families, including the Lebesgue completion and budgets | `overlap_congr`, `borel_values`, `reduced_subset`, `group_tilts`, `reduced_dominates`, `density_reduction`, `bounded_density_maximum` and `gamma_borel`. |
| 2 | Gaussian comparison, centered intervals, error function and product approximation in (4) | `gaussian_normalized`, `gaussian_root`, `symmetric_gaussian`, `center_gaussian`, `gaussian_center_width`, `gaussian_width_bound` and `gaussian_overlap` give (4) and attainment over Lebesgue measurable sets of positive finite length. The product approximation is replaced by `gaussian_comparison`, which proves strict comparison using the two numerical certificates. |
| 3 | Superlevel scaling, logarithmic estimates and complex growth in (5) | Replaced the full length by the greatest distance from a chosen maximum to a superlevel point. `peak_exists`, `peak_positive`, `segment_log`, `log_cost`, `directional_sum`, `scaled_tilt_bounds` and `peak_tilts` bound the absolute signed sum by 2 and the sum of squares by 36. `segment_concavity` and `peak_tail` give exponential decay beyond that radius. `peak_complex` gives the complex bound for the rescaled product. |
| 3 | Cosine comparison, normalization and exponential tails in (6)–(7) | `endpoint_sine`, `cosine_distance`, `angular_size`, `scaled_distance`, `angular_decay`, `exponential_area`, `angular_upper`, `peak_segment`, `angular_lower` and `angular_peak`. Replaced the two scaled integral representations of the mass by bounds in the original angular coordinate. |
| 3 | Entire limit, limiting domains, simple roots and convergence of scaled densities | Replaced by a finite-scale argument using `reflected_factor`, `reflected_weight`, `extrapolate`, `reflected_extrapolate`, `band_comparison`, `reflected_approx`, `radius_difference`, `small_radius_side` and `flat_center`. |
| 3 | Exclusion of a uniform limit density and the strict gap below one | `score_lt_one`, `overlap_strict` and `bounded_sup_strict` give strictness for individual values and every finite budget. Replaced the limiting density argument by `extended_sum`, `extended_mass`, `band_diameter`, `band_length`, `off_band`, `score_gap`, `uniform_density_gap` and `gamma_lower`. |
| 4 | Exact tangent remainder and its bound in (8) | `phase_remainder`, `phase_square` and `phase_bound` give the individual algebraic identities and denominator estimate. With the moment bound from `peak_tilts`, `phase_error` bounds the absolute sum of the signed residuals times the sine by 18 times the squared scaled displacement. |
| 4 | Dyadic partition, amplitude variation and oscillatory estimates in (10) | The local integral estimates are replaced by a reciprocal envelope. `monotone_amplitude`, `phase_primitive`, `phase_first`, `clamped_zero` and `phase_second` control primitives. `amplitude_bound`, `phase_trivial`, `curvature_slope`, `primitive_local`, `primitive_far` and `interval_envelope` treat differentiable complex amplitudes with integrable derivative, under the stated two-sided slope bounds. For the amplitude of a strict win `polynomial_decay`, `side_variation` and `amplitude_controlled` bound the supremum plus variation on intervals no longer than their distance to either endpoint, with exponential decay in the scaled distance to the peak. `piece_samples` applies the envelope to one such interval. |
| 4 | Separated summation in (11) and cutoff error in (9) | Replaced (11) by summation of the reciprocal envelope. `log_step`, `ray_sum`, `ray_sum_le`, `ray_tail`, `sample_tail`, `log_sqrt`, `log_fourth`, `weighted_log_bounds`, `reciprocal_bound` and `separated_samples` give the discrete estimates. `interval_samples` sums the local integral bound. The dyadic partition near the endpoints is replaced by the recursion on halved lengths in `halving` and `edge_short`, and the unit steps by an induction in `edge_split` and `edge_long`. `step_derivative`, `smooth_cutoff`, `left_cut`, `reflected_derivative`, `reflected_control`, `reflected_integral` and `window_cut` give (9) with both cutoff parameters tied to one number \(T\) and error \(e^{-T/64}+T^{-1/2}\). |
| 4 | Interior bounds in (12), coefficient bounds in (13) and spread alternatives | `narrow_exclusion` excludes wins for sufficiently small width relative to the gap squared and a sufficiently small reciprocal tail as quantified there. `narrow_limit` treats the fourth-root factor along sequences. For constant phase velocity, `between_peak`, `spectral_unimodal`, `linear_inversion`, `linear_primitive`, `linear_decay`, `root_tail`, `peak_coefficient` and `reciprocal_peak` replace the cutoff by a whole half-circle estimate. For general real filters `win_wave` collects the scales of a strict win. `Wave.scales`, `Wave.distance`, `Wave.height`, `Wave.decay`, `Wave.phase_velocity`, `Wave.controlled`, `Wave.sine_bounds`, `Wave.factor_bound`, `Wave.slope_bound`, `Wave.radial` and `Wave.interior` give (12) and the derivative bounds. `amplitude_coefficient`, `wave_window` and `window_decay` replace (13) by one reciprocal envelope. The alternatives for the spread are replaced by the lower bound in `wide_win`. Spreads much larger than the squared gap need no separate case. |
| 5 | Near-unit coefficients, spectral convergence and small tilts in (14) | Replaced by `delay_defect`, `reflected_test`, `reflected_ratio`, `reflected_energy`, `flat_ratio` and `flat_tilts`. Only the quadratic tilt sum is needed. See the direct exclusion argument below. |
| 5 | Laurent normalization, limiting phase and exclusion of nonzero phase slope | Replaced by the centered recurrence and its residual estimate in `ratio_tilt`, `remove_one`, `centered_recurrence`, `removed_bound`, `three_sites` and `signed_bound`. The finite argument avoids taking a limit of the phase. |
| 5 | Nearby coefficients, two-radius tail bounds and impossibility of bounded-spread wins | Replaced by `mass_shift`, `mass_remove`, `mass_derivative`, `mass_residual`, `mass_bound`, `tail_radius`, `short_block`, `far_block`, `localized_samples`, `off_center`, `delay_exclusion_pos` and `delay_exclusion`. At gaps at least twelve a strict win forces the full energy to exceed every single squared coefficient times 1 + 10⁻³². `coefficient_deficit` normalizes this bound and `wide_win` applies it to every spread below a small multiple of the squared gap, so bounded spreads are not treated separately. |
| 6 | Uniform stationary phase, damped Fresnel integral and envelope in (15) | `damping_decomposition`, `quadratic_primitive`, `damped_tail`, `damped_remainder`, `damping_limit` and `fresnel_constant` give the quadratic integral as a limit with modulus \(\sqrt{2\pi}\) and tail error \(4/R\). Its argument is not computed. `sine_cubic`, `phase_zoom`, `phase_zoom_limit`, `stationary_core`, `stationary_slope`, `stationary_tail`, `moving_tail`, `radius_limit` and `stationary_phase` replace the removed radius \(\lambda^{-2/5}\) by a fixed radius at the critical scale that is sent to infinity afterwards. `critical_limit` applies this to windows and `Window.missed` treats phases with no critical angle in the window. `phase_uniform` and `coefficient_uniform` give (15) uniformly by contradiction and compactness. |
| 6 | Sample intervals and the unrestricted density bound | `sample_integral_bound`, `envelope_integral` and `cosine_samples` work directly in the original cosine coordinate with half-open intervals extending to the right. The finite bound requires a continuous Lipschitz minorant of the square root density, zero off the open interval, that bounds the coefficients after scaling and adding the stated error. `window_envelope_deriv`, `Window.envelope_lipschitz`, `Window.envelope_continuous`, `Window.envelope_outside`, `Wave.total` and `Wave.envelope_le` show that the envelope of a truncated win has these properties. `wave_quality` and `large_phase` give the limiting bound on the sampled sum for all wins with sufficiently large phase variation. |
| 7 | Endpoint reflection, successive differences and block averages in (16) | `difference_energy`, `block_sum`, `block_variation`, `endpoint_bound` and `endpoint_integral_bound` give the zero-endpoint finite estimate for normalized or subunit energy from an integral bound. Replaced reflection by `signed_energy` and `signed_integral_bound`. The bound for either endpoint follows from `exponential_moment`, `endpoint_sign`, `endpoint_moment` and `endpoint_samples` for nonzero tap pairs and total squared coefficient norm at most one. `endpoint_scale_limit` and `endpoint_ceiling` give an eventual upper bound by every number above the positive limiting count-to-gap ratio when gaps diverge, the product of angular scale, count and gap is bounded above and the sine of the peak angle is bounded by a fixed multiple of the scale. The sequence argument assumes the finite bound for nonnegative sample sums. |
| 7 | Interior Gaussian limit, quadratic phase and Fourier approximation in (17) | `cos_error`, `interior_window`, `local_cos_limit`, `tilt_small`, `interior_sum`, `log_cubic`, `log_expansion`, `tilt_ratio` and `interior_limit` prove convergence of the squared modulus relative to its peak when the scaled second moment converges and the sine of the peak angle divided by the angular scale tends to infinity. `profile_point`, `profile_bound`, `profile_energy`, `profile_integrable`, `profile_dct` and `profile_error` give a uniform Fourier approximation for the rescaled modulus along subsequences with convergent rescaled peak height. For the quadratic phase, `Wave.unit_change` bounds the change of the residual argument, `Wave.phase_change` expands the tangent phase, and `phase_profile_split` and `chirp_point` give the pointwise limit of the complex amplitude. `complex_dct` and `transform_error` pass to the Fourier transform. |
| 7 | Transformed Gaussian density and disjoint sample intervals | `raw_gaussian_transform`, `gaussian_scale` and `gaussian_transform` give the normalized squared modulus for every complex quadratic coefficient with positive real part in the negative exponent. `normal_variation`, `normal_integral_bound` and `normal_samples` give the finite sampling estimate given a Gaussian envelope with an additive error. For linear phase, `profile_inversion`, `profile_gaussian`, `model_samples`, `sample_limit` and `interior_ceiling` give the envelope and the eventual bound along those subsequences, assuming the product of angular scale, count and gap stays bounded and the count per gap tends to a positive finite limit as gaps diverge. For quadratic phase `phase_profile_inversion`, `chirp_gaussian` and `chirp_samples` replace the first three. |
| 7 | Ternary phase, subsequence alternatives and strict-win bound in (18) | `ternary_velocity` gives constant phase velocity for ternary filters with each tap pair nonzero, directly from the logarithmic derivative. `response_regular`, `unit_derivative`, `constant_velocity`, `normalize_win`, `peak_bound`, `scaled_peak`, `width_arithmetic`, `linear_win_width`, `ternary_data`, `peak_endpoint`, `force_interior` and `ternary_upper` prove the ternary bound. For real filters `bounded_phase` excludes wins above the Gaussian ceiling when the phase variation stays bounded, and `real_upper` combines this with `large_phase` and `wide_win`. The refinement by limits of the spread is replaced by one threshold for the phase variation. |
| 8 | Approximation by separated closed intervals and by delayed real products | `delayed_response`, `modulation_eq`, `modulation_limit`, `euler_norm`, `modulation_bound`, `demodulate`, `modulation_integral`, `delayed_energy`, `delayed_coefficient`, `shift_selection` and `modulation_gain` replace uniform convergence by pointwise convergence and domination. Approximation by closed intervals is replaced by `borel_values`, and any Borel set of positive length is used directly in `real_window_lower`. |
| 8 | Interior asymptotics in (19), window spacing and irrational phase sampling | `fixed_amplitude`, `fixed_variation`, `fixed_phase_limit` and `phase_coefficient_re` give (19) at moving frequencies, up to a constant unit factor. `window_separation` and `window_max` choose one site in each window. `irrational_angles`, `dense_offset`, `align_offsets` and `window_envelope` replace the finite net of offsets by one offset for each strict lower test along a subsequence. |
| 8 | Fatou lower bound and optimization for the real gain | `weighted_choice` and `grid_choice` round the fractional weights \(|E\cap[i\Delta,(i+1)\Delta)|/\Delta\) (for measurable \(E\subseteq(-1,1)\), \(\Delta>0\) and \(|E|\le K\Delta\)) to a choice of at most \(K\) indices on a fixed grid, which replaces the count of windows in each component. `window_gain`, `envelope_eq`, `phase_coefficient_bound` and `real_window_lower` bound the gain from below for a fixed product and Borel set. Fatou's lemma is replaced by dominated convergence for the minimum with the limiting envelope. `real_lower` takes the supremum. |
| 9 | Even-site grid, Gaussian sums and ternary lower bound | Replaced by `even_taps`, `even_coeff`, `even_energy`, `even_selection`, `row_grid`, `wallis_central`, `wallis_bounds`, `central_ratio`, `row_step`, `row_lower`, `gaussian_grid`, `grid_mass`, `grid_depth`, `grid_gain`, `half_grid_limit`, `grid_limits`, `optimal_grid` and `ternary_lower`. The proof uses direct binomial estimates at the maximizing Gaussian width. |
| 9 | Supremum limits, subcritical equality, threshold squeeze and all-gap finiteness | `gain_curve_of_samples` gives the limit and subcritical equality assuming the indicated eventual upper bounds on strict wins and lower witnesses. `test_count_limit`, `threshold_squeeze` and `threshold_of_gain_curve` give the squeeze. `ternary_gain_limit` and `ternary_threshold_limit` finish the ternary argument. `real_gain_limit` and `real_threshold_limit` in `Main.lean` finish the real argument from `real_upper` and `real_lower`. `ternary_threshold_upper` gives eventual strict upper bounds on the ternary threshold per gap by every real number above τ. Finiteness is replaced by `central_decay`, `binomial_energy`, `residue_support`, `win_card`, `binomial_win` and `thresholds_finite`. |
| 10 | Machin identity and rational bounds on π | Replaced by Mathlib’s `Real.pi_gt_d20` and `Real.pi_lt_d20` in `tau_bounds`. |
| 10 | Unique positive maximizer, alternating bounds and enclosure of τ | `gaussianU_deriv`, `gaussianU_mono`, `gaussianH_deriv`, `gaussianH_decreases`, `gaussianH_before`, `gaussian_quotient_deriv`, `gaussian_maximizer`, `tau_at_max`, `tau_sq_bracket` and `tau_bounds`. Alternating estimates replaced by `gaussian_exp_error`, `gaussian_term`, `gaussian_int_error`, `gaussian_left` and `gaussian_right`. |
| 10 | Symmetric pair, moment recurrence, binomial bounds and enclosure of γ | `pair_admissible`, `pair_weight`, `pair_total`, `smooth_substitution`, `pair_root_lower`, `gamma_upper`. The moment and binomial calculations are replaced by the polynomial certificate below. The strict lower bound follows from `gamma_lower`. |
| 10 | Strict comparison and threshold ratio | `ratio_of_limits` proves the quotient limit and strict ratio bound from two limits and three bounds. `sharp_thresholds` and `threshold_ratio` in `Main.lean` supply them. `ratio_lower` gives the comparison of the constants alone. |
| Supplement | Rational tap tests of (3) and (8) | `tap_circle`, `phase_fraction`, `phase_square` and `phase_remainder` prove the general algebraic identities under their stated denominator and circle conditions. |
| Supplement | Fixed gap-four product and three-site win | `Sanity.ten_taps` expands the product. `Sanity.gain_at_four` gives the lower bound \(64/63\) for the ternary supremum at gap four and count three. |
| Supplement | Prefix recurrence, exact gap-four optima and gap-eight bounds for the specified products | Replaced by `prefix_bound`, `product_equation`, `product_coefficients`, `table_energy`, `table_optimal`, `check_prefix`, `fixed_four`, `fixed_eight`, `fixed_gain` and `fixed_eight_bounds`. The optima use exactly the specified counts. |

## Direct proof of finiteness

For a gap \(d\ge4\), set \(n=d^4\) and use \((1+X)^n\). The squared coefficient
norm is \(\binom{2n}{n}\) by `Nat.sum_range_choose_sq`. The recurrence
`Nat.succ_mul_centralBinom_succ` gives
\((n+1)\binom{2n}{n}^2\le16^n\) by induction. Hence
\(d^2\binom{2n}{n}<4^n\). One residue class modulo \(d\) has coefficient sum at
least \(2^n/d\). Its squared sum beats the norm squared, so it has at least two
sites. This proves finiteness for the two alphabets before any limits are taken.

## A scalar optimization for the density problem

Write \(w=F/\sqrt{1-x^2}\), \(Z=\int_{-1}^1 w\) and use the open interval as
the integration domain. At any fixed list length, including zero, the score is

\[
  Z^{-1}\int \max(0,2c\sqrt w-c^2).
\]

Testing \(c=\int_E\sqrt w/|E|\) bounds each positive-length measurable set's
overlap by a score. Conversely a positive score is bounded by the overlap of
the set where the expression inside the positive part is positive. This follows
by completing the square. For the forward test the indicator of the set may be
discarded after taking the positive part. To compactify the scalar range use
\(c=1/s-1\) for \(0<s\le1\). At zero Lean's inverse convention gives \(c=-1\)
and zero benefit. Near zero the benefit is identically zero locally in the
weight. Both integrands are bounded on the open interval by
\(2^n/\sqrt{1-x^2}\) for lists of length \(n\) with tilts in \([-1,1]\).
Dominated convergence and compactness give a maximum, positive by testing the
full interval. Taking the largest of the maxima for lengths zero through
\(N\) gives attainment under a budget.

### The number of crossings

Put \(H=(1-x^2)(\log w)'\). On the open interval,

\[
 H'=1+\sum_i\left(\frac{1-t_i^2}{(1+t_i x)^2}-1\right),\qquad
 H'''=\sum_i\frac{6t_i^2(1-t_i^2)}{(1+t_i x)^4}.
\]

If a tilt is nonzero and interior then \(H'''>0\), so repeated interleaving
via Rolle's theorem bounds the zeros of \(H\) by three. With only endpoint and
zero tilts, \(H'\) is constant. When this constant vanishes there is just one
nonzero tilt and \(H\) has no zeros. One more Rolle step bounds every level of
\(w\) by four points. For a given cutoff, index points above it by half the
number of level points to their left, rounded down. This gives three indices.
A dip strictly below the level between two points of the same index would force
two additional crossings, a contradiction. Filling each group's interval thus
changes the set by at most a finite set.

### Why seven interior tilts suffice

At a positive score maximum \(B\) and its optimizing scalar \(c>0\), the residual is
\(D=\mathbf1_{\sqrt w>c/2}c\sqrt w-Bw\).
For \(1+y\ge0\), the inequality \(2\sqrt{1+y}\ge2+y-y^2\) gives a lower bound
on the perturbed objective after clearing its positive denominator. With
\(y=e v(x)\), \(|v|\le M\), the increment in the integrand of benefit minus
\(B\) times weight is at least
\(e Dv-e^2 M^2 c\sqrt w\). For \(v=1\) one can absorb the rescaling into the
free scalar. For \(v=x/(1+t_i x)\) with \(|t_i|<1\), add \(e\) to tilt \(i\).
Both perturbations are admissible for sufficiently small \(|e|\). The resulting
quadratic minorant has a local maximum at zero, giving \(\int Dv=0\).

The only cuts needed for the sign of \(D\) are at the two weight levels
\((c/2)^2\) and \((c/B)^2\), at most eight points altogether. Ignore these
points. Remove the leftmost cut \(r\) successively. If the adjacent signs differ,
multiply the residual by \((x-r)/(1+a x)\) for one available interior tilt
\(a\). Partial fractions show that the mean stays zero and all remaining
distinct interior moment tests still vanish. If the signs agree, simply remove
the cut. With at least as many tests as cuts this would produce a zero-mean
function of constant strict sign almost everywhere on the interval. Thus there
are at most seven distinct interior tilts. Including the endpoints and grouping
copies of each nonzero tilt gives the claimed nine.

## Uniform gap by reflection

Write \(Z=\int w\) for the integral on the open interval and suppose the
scalar score is positive, so \(c>0\). Put \(C=c^2\), \(\epsilon=10^{-32}\)
and \(h=Z/(400C)\). Consider the band \((1-\epsilon)C<w<(1+\epsilon)C\).
Any closed interval inside it of length at least \(6h\) would contain
\([x-2h,x+2h]\) with \(|x|\ge h\). Define
\[
 A=(h/(1+x))^2,\quad B=(h/(1-x))^2,\quad U_i=(t_i h/(1+t_i x))^2,
 \quad P(k)=\prod_i(1-k^2 U_i).
\]
Where both reflected arguments are interior, the exact identity is
\[
 w(x+kh)w(x-kh)\sqrt{(1-k^2 A)(1-k^2 B)}=w(x)^2P(k).
\]
For \(k\ge1\) with \(x\pm kh\in(-1,1)\), induction on the factors gives \(P(k)\ge1-k^2(1-P(1))\).
For \(k=1,2\), the band condition gives absolute error at most \(10^{-30}\)
when replacing \(P(k)\) by the radical. Thus, for \(p=\sqrt{(1-A)(1-B)}\)
and \(q=\sqrt{(1-4A)(1-4B)}\), one has \(4p-3\le q+5\cdot10^{-30}\).
Squaring and using \((4p-3)^2-q^2=12(2-A-B-2p)\) bounds the difference
between the arithmetic and geometric means. A second squaring gives
\(|A-B|<10^{-13}\). The endpoint distances differ by at least \(2h\),
so both \(A,B<10^{-8}\). This leaves room for \(1000h\) on either side
and implies \(P(1)\ge0.9999999\).

For \(1\le k\le1000\), extrapolation now gives \(P(k)\ge0.9\), so the
two reflected weights sum to at least \(C\). Integrating in \(kh\) gives
\(999hC\le2Z\), a contradiction. Rank the band points by the number of
crossings of either boundary to their left, using finite covers of the
two levels. There are at most nine ranks. Between two points of equal rank
the weight remains in the band by continuity. Each nonempty rank therefore
fits inside an interval of radius \(6h\) about any one of its points.
The total band length is at most \(108h\).

Outside the band the loss from the positive-part score integrand is at
least \(10^{-66} w\), by comparing \(\sqrt w\) to \(c\). Inside it the
loss is nonnegative and \(w\le 2C\). Since \(216hC=0.54Z\), this gives
a normalized loss of at least \(10^{-66}/4\), uniformly over all lists.
The overlap bound follows by testing the mean scalar as before.

## Gaussian certificate

For \(0\le x\le1\), `Real.exp_bound` with 16 terms gives absolute error at
most \(6\cdot10^{-14}\) for the polynomial in \(-x^2\). Termwise integration
from zero to \(x\) gives the same error bound for the primitive \(U\).
The two endpoints in Section 10 give opposite signs of
\(2x\exp(-x^2)-U(x)\). Its derivative has the sign of \(1-4x^2\), so the
enclosed zero \(b\) gives the unique positive maximum of \(U(x)^2/x\).
Monotonicity of \(U\) gives
\(0.74308556647<U(b)<0.74308556648\). Substitution into
\(\tau^2=\pi b^2/(32U(b)^4)\) proves the stated strict bounds.

## Real upper bound by polynomial integration

Use the same pair of tilts and the same full interval as in Section 10.
The integral of the unnormalized weight is evaluated by cosine substitution.
On the positive half of the interval set \(x=1-v^4\). The square root integral
becomes the integral on \([0,1]\) of \(4v^2 f(v)\), where
\[
 f(v)=\sqrt{\frac{1-0.8671(1-v^4)^2}{\sqrt{2-v^4}}}.
\]
This is the substitution in `smooth_substitution`. The following names are
relative to the namespace `Certificate`.

On cell \(i=0,\ldots,11\), write \(v=(c+y)/24\), \(c=2i+1\) and \(-1\le y\le1\).
Use the integer polynomial \(P\) given in increasing order of degree in
`cell_0` through `cell_11`. The coefficients were selected by numerical
approximation. Their validity depends only on exact integer inequalities.
With \(R=(c+y)^4\) and \(A=10000\cdot24^8-8671(24^4-R)^2\), the polynomial
\[
  10^{48}A^2-10000^2\,24^{12}P^4(2\cdot24^4-R)
\]
has constant term at least the sum of the absolute values of all other
coefficients. The twelve integer comparisons are proved by kernel reduction.
`value_plus`, `value_map`, `value_times`, `value_minus`, `value_bound` and
`value_nonneg` justify the operations on coefficient lists and the comparison
on the reference interval. `cleared` and `pointwise` give \(P/10^{12}\le f(v)\).
`moment_eq`, `cell_evaluation` and `cell_lower` integrate the minorant with its
weight and Jacobian. `smooth_integral_lower` sums the twelve contributions,
giving a strict lower bound of \(0.9396471\). The proof of `gamma_upper` uses
this full-interval witness and `Real.pi_lt_d20`.

## Fixed-product certificates

For the supplementary products write \(H=(1+X)^P(1-X)^R\) with both
exponents positive. The identity
\((1-X^2)H'=((P-R)-(P+R)X)H\) gives a second-order recurrence.
The kernel checks each listed integer coefficient against that recurrence
and the initial values, then sums its square for the energy.

For an integer charge \(q\ge0\) per site and weights \(w_j=|H_j|\),
the prefix certificate has nonnegative entries \(p_j\) with
\[
 p_{j+1}\ge p_j,\qquad
 p_{j+1}+q\ge w_j+p_{\max(0,j+1-d)}.
\]
Induction on the prefix length gives an upper bound of \(p_N+kq\)
for every separated selection of at most \(k\) sites from the first
\(N\) entries. The proof uses the exact count of the selected set in the
bound. Nonnegativity of the charge allows a larger budget. For each of the
four tests an explicit set with the specified count attains the bound.
The gap-eight gain comparisons then follow by exact rational arithmetic.

## Phase approximation at a fixed frequency scale

For each fixed real \(N\) and real response polynomial \(P\), the added factors
in `delayed` at positive integer \(m\) are
\((1+Nz/(2m))^m(z-N/(2m))^m\). Removing \(z^m\) on the circle gives two
Euler approximants. Each is bounded by \(\exp(|N|/2)\) and the product
converges pointwise to \(\exp(iN\sin\theta)\). Dominated convergence for
continuous functions of angle and modulation on the closed half-circle
suffices for both the energy and any fixed Fourier mode. The energy tends
to the energy of \(P\), without a normalization assumption. Each chosen
integer mode \(j\) becomes the site \(j+m\) for sufficiently large \(m\).
For any positive integer gap and any finite selection of separated modes
with size at most the budget, `modulation_gain` bounds the squared sum of
the selected absolute limiting coefficients divided by the original energy
by the real gain. At zero energy Lean's division convention gives zero.

## Angular normalization and the endpoint bound

For a finite tilt list in the unit box, let \(F\) be the product of the
linear factors. Take any maximum \(a=\cos y\) on the closed interval and
a farthest point \(b\) with \(F(b)\ge F(a)/e\). Use \(\delta=|b-a|\),
\(s^2=1-a^2+\delta\) with \(s>0\), and \(h=\delta/s\). A point in the
superlevel set different from the center exists by continuity. The bound
on the quadratic mass uses
\((\sqrt{1+w}-1)^2\le w-\log(1+w)\) for \(w>-1\).
The angular estimate for \(x,y\in[0,\pi]\) is
\[
 \frac{|x-y|(\sin y+|x-y|)}{16}
 \le |\cos x-\cos y|\le |x-y|(\sin y+|x-y|/2).
\]
It gives angular distance at least \(h/2\) to the selected superlevel
point. On the intervening arc the product is at least \(F(a)/e\).
The global majorant \(F(a)\exp(1-|x-y|/(16h))\) gives an integral at
most \(32ehF(a)\) on the half-circle. These are the bounds on the
unnormalized integral in `angular_peak`.

For positive spacing \(d\) and a support of size \(k\), `endpoint_samples`
bounds the sum of absolute coefficients of a real two-tap chain with
nonzero tap pairs and squared norm at most one. For its choice of peak,
the bound is
\[
 \sqrt{k/d}+\sqrt{kd\bigl(2\min(y,\pi-y)^2+1048576 e^2 h^2\bigr)}.
\]
Using the nearer endpoint determines the sign in the difference factor.
The successive differences of absolute values are bounded by either
signed difference in modulus. This permits one proof for both endpoints.

## Direct ternary construction

Fix the maximizing width \(u\) given by the Gaussian certificate, so
\(0<u\le1\) and \(1/\tau=4\sqrt{2/\pi}\,U(u)^2/u\) with
\(U(u)=\int_0^u e^{-x^2}\,dx\). For positive integer gaps and counts
\(K\ge2\), put \(l=\lfloor K/2\rfloor\), \(D=\lfloor d/2\rfloor+1\),
\(t=lD/u\) and \(m=\lceil lD+t^2\rceil\). Use \((X^2-1)^{2m}\) with
the sites \(2(m\pm iD)\) for \(1\le i\le l\). Padding allows the odd
counts. These sites lie in the output range and have separation at least
\(2D\). The squared norm is \(B_{2m}\), where \(B_m=\binom{2m}{m}\).

For offsets \(j\ge0\) with \(j+t^2\le m\), the ratio of the next
binomial coefficient to the current one is
\((m-j)/(m+j+1)\ge\exp(-(2j+1)/t^2)\), by \(1+x\le e^x\).
Multiplication gives the bound \(B_m\exp(-(j/t)^2)\) from below
at all the selected offsets. A right sum for the decreasing Gaussian
underestimates its integral by at most the mesh \(u/l\). Thus each
side contributes at least \(B_m(l/u)(U(u)-u/l)\).

The two Wallis product inequalities in Mathlib give
\(\pi m B_m^2\le16^m\le\pi(m+1) B_m^2\). Applying them at \(m,2m\)
gives \(B_m^2/B_{2m}\ge\sqrt{2/\pi}/(\sqrt m+1)\) for \(m>0\).
The chosen depth satisfies \(\sqrt m+1\le t(1+3/l)\).
Whenever \(U(u)\ge u/l\), the gain is therefore at least
\[
 \frac{4\sqrt{2/\pi}(l/D)(U(u)-u/l)^2}{u(1+3/l)}.
\]
As \(K/d\to\rho>0\), one has \(l\to\infty\) and \(l/D\to\rho\).
The lower bound tends to \(\rho/\tau\). This proves the lower direction
in the ternary gain limit together with the pure delay test.

## Direct exclusion near a delay

Let \(H=|h_c|>0\) at any site \(0\le c\le L\), and write the full squared
norm as \(H^2(1+e^2)\). Suppose \(0<e\le 10^{-16}\). Half-circle inversion
and the energy identity give
\[
 \int_0^\pi (|P(e^{ix})|-H)^2\,dx\le\pi H^2 e^2 .
\]
In each of the intervals \([0,1/4]\) and \([\pi/2,\pi/2+1/4]\), there
is an angle at which both the error and the error at its reflection about
\(\pi/2\) have absolute value at most \(8He\). Write \(x,y\) for the
cosines at these two angles, respectively. Then \(x^2-y^2\ge1/2\).
The product of the two reflected squared magnitudes at cosine \(x\) is
a fixed positive scalar times \(D(x)=\prod_i(1-t_i^2 x^2)\). Multiplying
the factor inequalities gives
\[
 (1+\tfrac12\textstyle\sum_i t_i^2)D(x)\le D(y).
\]
The measured magnitudes therefore give \(\sum_i t_i^2\le400e\).

Index the row on the integers about \(c\), writing \(h(x)=h_{c+x}\)
with zero extension. Remove the weaker tap of each pair in turn, leaving
a scaled and possibly shifted product row \(r_i\) with
\(h(x)=r_i(x)+q_i r_i(x-s_i)\), \(s_i=\pm1\), \(|q_i|\le |t_i|\).
Applying the polynomial Euler derivative and substituting this identity
once gives real numbers \(A,U,V\) with
\[
 xh(x)=Ah(x)+Uh(x-1)+Vh(x+1)-\sum_i s_i q_i^2 r_i(x-2s_i).
\]
The maximum absolute value in each removed row is at most \(2H\) since
\(|q_i|\le 1/2\). Thus the residual is bounded by \(800eH\).
Testing at \(0,1,-1\) and using \(|h(x)|\le eH\) off the center gives
\(|A|+|U|+|V|\le3000e\).

With \(R^2=1/(10000e)\) and \(R>0\), use the weighted sum
\(M(h)=\sum_x R^{|x|}|h(x)|\). A shift by one costs at most \(R\).
Since \(R|q_i|\le1/2\), \(M(r_i)\le2M(h)\). The residual thus costs at most
\(800eR^2 M(h)\). The linear terms cost at most \(3000eR^2 M(h)\).
The left side costs at least \(M(h)-H\), hence \(M(h)\le2H\).
At gap at least twelve at most one selected site has \(|x|<6\).
All more distant sites together contribute at most
\(2H/R^6\le H e^2/4\). The squared sum is at most the full energy.
The case \(e=0\) follows from vanishing off the center. This argument uses
no bound on the phase slope, the count or the depth.

## The amplitude of a strict win

A strict win has a nonzero response, so normalize its squared coefficient norm to
one. Use the peak angle \(y\), the scales \(\delta,s,h\) with \(\delta=hs\), and
the tangent \(A+M\cos x\) to the phase velocity at the peak. The structure
`Wave` records these with the bounds of §3. The amplitude is
\[
 f(x)=P(e^{ix})e^{-i(Ax+M\sin x)} .
\]
Its modulus is unimodal with maximum at \(y\), and on the open half-circle the
imaginary part of its logarithmic derivative times \(\sin x\) has absolute value
at most \(18(|\cos x-\cos y|/\delta)^2\). The exponential decay absorbs this
polynomial factor. Hence on an interval no longer than its distance to either
endpoint, and at distance at least \(Dh\) from \(y\) with \(D\ge0\), the modulus
of \(f\) at any point plus its variation is at most \(Ge^{-D/64}\), where \(G\)
is an absolute multiple of \(|f(y)|\).

Let \(\Sigma(z)\) be the sum over the selected sites \(j\) of the modulus of the
integral over \([0,z]\) of \(f\) times the oscillating factor at \(j\). The
estimate for one interval gives
\(\Sigma(z)\le\Sigma(z/2)+C\sqrt{z/2}\) near the endpoint, with
\(\Sigma(z)=O(z)\) for fixed data. Iterating gives
\(\Sigma(z)\le4C\sqrt z\). Continuing by steps of length \(h/2\) toward the peak
preserves a bound proportional to \(e^{-(y-z)/(64h)}\). Reflection about
\(\pi/2\) and conjugation handle the other side. A smooth cutoff supported at
distance at least \(h/(2T)\) from the endpoints and at most \(2Th\) from \(y\)
therefore changes the sum over the sites by at most a constant times
\(e^{-T/64}+T^{-1/2}\), for \(T\ge1\). The constant depends only on an upper
bound for the count per gap.

## The spread of a strict win

Fix an upper bound on the count per gap. `wide_win` finds \(c>0\) such that every
strict win at a gap \(d\ge12\) has
\[
 \frac{1+|M|\delta h}{h}\ge c d^2 .
\]
Choose \(T\) so large that the cutoff error is at most \(10^{-34}\). For this
fixed \(T\) the truncated coefficients have the reciprocal envelope of (13) with
a spread \(W\) at most \((1+|M|\delta h)/h\). If the displayed bound failed for a
sufficiently small \(c\), `separated_samples` and `weighted_log_bounds` would
bound the sum of their absolute values by the greatest one plus \(10^{-34}\).
The deficit in `delay_exclusion` bounds each normalized coefficient by
\(1-3\cdot10^{-33}\). The total would be less than one, contrary to a strict win.
This single estimate covers the bounded spreads of §5 and the spreads in §4 that
tend to infinity more slowly than the squared gap.

## Sampling at large phase variation

After truncation the amplitude \(g\) satisfies the bounds recorded in `Window`
with one quality constant \(q\) depending only on \(T\). Put
\[
 e_g(x)=\frac{|g(\arccos x)|}{\sqrt{\pi\sqrt{1-x^2}}}
\]
for \(-1<x<1\), and \(e_g(x)=0\) elsewhere.
`coefficient_uniform` states that for every \(\varepsilon>0\) there is a
threshold such that, once \(|M|\delta h\) exceeds it, every truncated coefficient
at a real frequency \(j\) is at most
\[
 \sqrt{2/|M|}\,e_g((j-A)/M)+\varepsilon/\sqrt{|M|\delta}
\]
in absolute value. If no angle of the window is critical, split off a piece of
length at most \(\eta h\) at the endpoint minimizing the absolute phase
derivative. The amplitude
vanishes at that end, so this piece costs \(O(\sqrt h\,\eta^2)\) and the rest
costs \(O(\sqrt h/(|M|\delta h\,\eta))\). Take
\(\eta=(|M|\delta h)^{-1/3}\). If the estimate failed at critical angles for
arbitrarily large \(|M|\delta h\), a subsequence of the rescaled amplitudes at
these angles would converge, and `stationary_phase` would give the leading term
with an error tending to zero. A negative \(M\) is treated by conjugation.

The envelope is bounded by the square root of the density \(p\) and has a
Lipschitz constant \(O_q(\delta^{-3/2})\). As \(|M|\delta\) is at least a fixed
multiple of \(d^2\), `cosine_samples` bounds the sampled sum by
\(\sqrt{(K/d)/\gamma}\) with errors that are small for large \(d\).

## Sampling at bounded phase variation

By the bound on the spread, \(K d h\) stays bounded. `force_interior` shows that
\(\sin y/h\to\infty\) along wins above the claimed ceiling, using
\(\rho/\tau<\rho/\gamma\). Pass to a subsequence on which the scaled quadratic
tilt sum, the peak height times \(\sqrt h\), the signed phase variation
\(M\delta h\to\mu\) and the unit factor at the peak converge. The complex
amplitude in the variable \(v=(x-y)/h\), with the linear phase removed, converges
pointwise to a unit constant times \(m e^{-(b/4+i\mu/2)v^2}\), where \(b\) is
the limit of the tilt sum. A common exponential majorant gives convergence in
\(L^1\), and conservation of the \(L^2\) norm forces the real part of the
exponent to be negative. The transform modulus is a scaled Gaussian, so
`normal_samples` bounds the sum by \(\sqrt{(K/d)/\tau}\) up to an error tending
to zero. This contradicts the choice of wins above \(\rho/\gamma\).

## Real construction from windows

Fix a product with response polynomial \(P\) and a Borel set
\(E\subseteq(-1,1)\) of length \(l>0\). For the gap \(d\) take
\(w=\lfloor\sqrt d\rfloor\), \(N=(d+w)K/l\) and \(\Delta=l/K\). In the window of
integers from \(i(d+w)\) through \(i(d+w)+w\) choose a site \(j_i\) with the
greatest modulated coefficient in absolute value. Distinct choices are at least
\(d\) apart. Rounding the fractional cell weights \(|E\cap[i\Delta,(i+1)\Delta)|/\Delta\)
chooses at most \(K\) cell indices \(i\) for which \(\Delta\) times the sum of
\(\sqrt N\,|c_{j_i}(N)|\) dominates \(\int_E\sqrt N\,|c_{j(x)}(N)|\,dx\), where
\(j(x)=j_{\lfloor x/\Delta\rfloor}\). This gives
\[
 G_{\mathbb R}(d,K)\ge
 \frac{\left(\int_E\sqrt N\,|c_{j(x)}(N)|\,dx\right)^2}
 {\Delta^2N\,\|P\|_2^2},\qquad j(x)=j_{\lfloor x/\Delta\rfloor},
\]
where \(\|P\|_2^2\) is the sum of the squared coefficients. For almost every
\(x\in E\) the number \(\arccos x/(2\pi)\) is irrational, and its multiples are
dense modulo one. Stationary phase then shows that the lower limit of the
integrand is at least \(\sqrt{2\|P\|_2^2\,p(x)}\). Dominated convergence applies
to the minimum of the two functions. As \(\Delta^2N\to l/\rho\), the lower limit
of the gain is at least \(2\rho(\int_E\sqrt p)^2/l\), and the supremum over
products and sets is \(\rho/\gamma\).
