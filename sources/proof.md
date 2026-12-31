# Proof of the sharp real threshold

## 1. The gain and the two possible sources of spread

For nonzero \(H\) with coefficient vector \(\mathbf h=(h_0,\ldots,h_L)\), write \(b_j=h_j/\|\mathbf h\|_2\), extending by zero on the integer line. The optimal scalar is \(\langle \mathbf h,y\rangle/\|\mathbf h\|_2^2\), so the gain is \(\langle \mathbf h,y\rangle^2/\|\mathbf h\|_2^2\). Choosing signs to match the response gives the best gain on a support \(S\) as
\[
 \left(\sum_{j\in S}|b_j|\right)^2. \tag{1}
\]
We call (1) greater than one a strict win. Zero products give zero. We may translate indices by monomial factors, pad with constant factors and add extra target sites beyond the response at any required spacing. Thus the gain is nondecreasing in \(K\) and at least one. To prove eventual equality to one we must exclude even gains tending to one from above.

We use the two half-circles in Fourier inversion. The localization idea in §§4.1–4.2 of **cheese-cut-4d-law-deepen-8762d751bad4** and the sine and cosine factorization in D2 of **quantized-weight-relu-gram-exponent-law-disprove** motivate the treatment of the paired peaks and the ternary specialization. We derive all estimates here.

Write \(x=\cos\theta\) on \(0<\theta<\pi\). For each nonzero tap pair use
\[
 t_i=\frac{2a_i b_i^{\rm tap}}{a_i^2+(b_i^{\rm tap})^2},
 \qquad e_i=\frac{(b_i^{\rm tap})^2-a_i^2}{a_i^2+(b_i^{\rm tap})^2},
 \qquad e_i^2+t_i^2=1 ,
\]
where the superscript distinguishes the second tap from a normalized coefficient. Put
\[
 F(x)=\prod_i(1+t_i x),\quad
 p(x)=\frac{F(x)}{\sqrt{1-x^2}\int_0^\pi F(\cos u)\,du},
 \quad B(\theta)=H(e^{i\theta})/\|\mathbf h\|_2 .
\]
Conversely each \(t_i\in[-1,1]\) is possible, by taking taps \((\cos u,\sin u)\). Orthogonality and conjugate symmetry give
\[
 |B(\theta)|^2=\pi\sin\theta\,p(x),\qquad
 b_j=\frac1\pi\Re\int_0^\pi B(\theta)e^{-ij\theta}\,d\theta. \tag{2}
\]
In the open half-circle \(B\) never vanishes. Differentiating its argument gives
\[
 \frac{d}{d\theta}\arg B(\theta)=g(x)
 =\frac L2+\frac12\sum_i\frac{e_i}{1+t_i x}. \tag{3}
\]
Indeed each contribution is \(\Re(b_i^{\rm tap}e^{i\theta}/(a_i+b_i^{\rm tap}e^{i\theta}))\), which simplifies to \((1+e_i/(1+t_i x))/2\).

The key is to linearize (3) in \(x\) at a maximum of \(F\). The error in this linearization has bounded integrated size on the main part of the peak, uniformly in depth. A large linear term produces an oscillatory integral with leading phase proportional to \(\sin\theta\). In that case the sampled envelope is given by \(\sqrt p\). When that term is small, a large coefficient spread requires a narrow Fourier peak. Away from the endpoints this gives a Gaussian even with a quadratic phase, and at an endpoint the coefficients vary too slowly to give the optimal gain.

## 2. The variational problem

For a probability density \(p\) extended by zero outside its domain, put
\[
 {\cal R}(p)=\sup_{0<|E|<\infty}
 \frac{(\int_E\sqrt p)^2}{|E|}.
\]
This is at most one by Cauchy–Schwarz and is invariant under affine changes of variable with the corresponding density scaling. We show that \(R\) in the statement is the supremum of this quantity over all finite products in (2).

First the density has at most three stationary points in \((-1,1)\). Its logarithmic derivative is a sum of simple fractions, with residue equal to the multiplicity at each distinct exterior root of \(F\), and residue equal to the root multiplicity minus \(1/2\) at each endpoint. The endpoint residues never vanish. With \(q\) distinct exterior roots the numerator over the common denominator has degree at most \(q+1\) and is nonzero. Between each two consecutive exterior roots on the same side there is a zero, by the positive residues. This accounts for at least \(q-2\) zeros when \(q\ge2\), proving the bound in every case. Each level of \(p\) is therefore finite with at most four points. For a prescribed length in \((0,2)\), a strict upper level set of that length exists by continuity of the distribution of values. It maximizes the integral by swapping smaller values for larger ones. Up to null sets it uses at most three intervals, since at most four crossings are possible. Length two uses the full interval.

Now fix a budget \(N\) and use \(N\) parameters, allowing zeros. The normalized densities are continuous in the parameters in \(L^1\), by domination by a constant depending on \(N\) times \((1-x^2)^{-1/2}\) and compactness with positive normalizing integral. Their square roots are continuous in \(L^2\). The objective on unions of three intervals, parametrized by ordered endpoints in \([-1,1]\), extends continuously by zero at total length zero, by uniform absolute continuity of the integrals of \(p\) and Cauchy–Schwarz. A maximum exists and is positive. Choose its set \(E\) to be a top level set as above.

Let \(I=\int_E\sqrt p\) and \(D=\mathbf1_E\sqrt p/I-p\). Holding \(E\) fixed and varying one interior parameter at a time, differentiation of the logarithm of the objective gives
\[
 \int D=0,\qquad
 \int D(x)\frac{x}{1+t_i x}\,dx=0\quad (|t_i|<1).
\]
Differentiation under the integral is valid since the individual denominator stays bounded away from zero locally in the parameter. The sign of \(D\) can change only at the cutoff level of \(p\) and at \(p=I^{-2}\), hence at most eight times, and \(D\) is nonzero almost everywhere. If there are \(k\) distinct nonzero interior parameters, then \(D\) is orthogonal to every polynomial of degree at most \(k\) divided by the product of the \(k\) distinct linear factors. Indeed the constant and the \(k\) displayed fractions span that space by their distinct poles. If \(k\ge8\), the polynomial with one simple root at each sign change and the appropriate overall sign makes the integrand positive almost everywhere, a contradiction. Thus \(k\le7\), and including \(\pm1\) gives at most nine. This proves both reductions.

A useful comparison value is
\[
 R_G={\cal R}\big(\sqrt{2/\pi}\,e^{-2x^2}\big)
 =\sup_{u>0}\sqrt{\pi/2}\,\frac{\operatorname{erf}(u)^2}{u}
 =\frac1{2\tau}. \tag{4}
\]
Here the best sets are centered intervals. We have \(R\ge R_G\) by taking \(F=(1-x^2)^n\), scaling \(v=\sqrt n\,x\) and observing that \((1-v^2/n)^{n-1/2}\) on \(|v|<\sqrt n\), extended by zero, tends to \(e^{-v^2}\) with majorant \(e^{-v^2/2}\). Normalization and integration on any fixed centered interval give the claim by affine invariance. Section 10 verifies \(2R_G>1\).

## 3. Uniform scales for a real product

Let \(x_0\) maximize \(F\) on \([-1,1]\), using \(0\) in the constant case. Let \(\delta\) be the length of the interval where \(F\ge F(x_0)/e\), an interval by log concavity. Define
\[
 \theta_0=\arccos x_0,\quad s=\sqrt{1-x_0^2+\delta},\quad
 h=\delta/s,\quad v=(\theta-\theta_0)/h,\quad y=(x-x_0)/\delta .
\]
Here and below the unindexed \(h\) in scale estimates denotes this positive angular scale. In particular \(h\le s\), \(h\le\sqrt2\), and \(\sin\theta_0+h\asymp s\). The symbols \(\lesssim,\asymp\) use absolute constants unless a dependence is indicated. On the scaled domain \(J=\{y:|x_0+\delta y|<1\}\), put
\[
 Q(y)=F(x_0+\delta y)/F(x_0)=\prod_i(1+u_i y),
 \quad u_i=\frac{\delta t_i}{1+t_i x_0},
 \quad D_0(y)=\frac{1-(x_0+\delta y)^2}{s^2}.
\]
Then
\[
 \Big|\sum_i u_i\Big|+\sum_i u_i^2\lesssim1,\qquad
 Q(y)\le e^{1-|y|},\qquad
 |Q(z)|\le \exp(C|z|+C|z|^2)\quad(z\in\mathbb C). \tag{5}
\]
In fact a far end \(y_*\) of the scaled superlevel interval has \(1/2\le |y_*|\le1\). We have \(\sum u_i y_*\le0\) by maximality, and
\[
 -1\le\sum\log(1+u_i y_*)\le \sum u_i y_*\le0.
\]
Thus \(\sum(w-\log(1+w))\le1\) for \(w=u_i y_*\). Each summand is nonnegative and its sublevel set at one is compact in \((-1,\infty)\), where it bounds a positive constant times \(w^2\) on that set. This proves the first bound. For \(|y|>1\) in \(J\), log concavity beyond the superlevel interval gives \(\log Q(y)\le-|y|\). The entire bound follows by multiplying \(|1+w|^2\le\exp(2\Re w+|w|^2)\).

The cosine difference formula gives
\[
 |y|\asymp |v|\frac{\sin\theta_0+h|v|}{s},
 \qquad |y|\lesssim |v|+v^2,\qquad |y|\gtrsim |v|\quad(|v|\ge1).
 \tag{6}
\]
Indeed \(\sin((\theta+\theta_0)/2)\) is comparable to \(\sin\theta_0+|\theta-\theta_0|\), by distances to the endpoints of \([0,\pi]\). Consequently
\[
 Z=\int_J Q(y)D_0(y)^{-1/2}\,dy
   =\int Q(y(v))\,dv\asymp1,\qquad
 |B(\theta)|=\sqrt{\pi/(hZ)}\,\sqrt{Q(y)} . \tag{7}
\]
The \(v\) integral runs over the positive half-circle in scaled coordinates. Its upper bound follows from (5)–(6), and the lower bound uses \(D_0\lesssim1\) on the scaled superlevel interval of length one. In particular \(|B|\lesssim h^{-1/2}e^{-c|v|}\).

We next prove the **strict** inequality \(R<1\). For any sequence of products pass to a subsequence where \(Q\) converges locally uniformly on the complex plane to an entire function \(Q_\infty\) with value one at zero. This follows from (5) by Cauchy's estimates and diagonal compactness on disks. Take limits also of \(x_0,\delta,\delta/s^2,Z\) and the two endpoints of \(J\) in the extended line. The limiting open interval \(J_\infty\) has length at least one. The polynomial
\[
 D_0(y)=1-\delta/s^2-2x_0(\delta/s^2)y-\delta(\delta/s^2)y^2
\]
converges to a polynomial \(D_\infty\) positive on \(J_\infty\). Indeed for positive limiting \(\delta\) the endpoints are simple roots. For \(\delta\to0\) and \(\delta/s^2\) tending to a positive number, \(x_0\to\pm1\) and the limit is linear with one simple root at the finite endpoint. Otherwise the limit is one and \(J_\infty=\mathbb R\).

The scaled densities \(q(y)=\delta p(x_0+\delta y)=Q(y)/(Z\sqrt{D_0(y)})\), extended by zero, converge in \(L^1\) to \(q_\infty=Q_\infty/(Z_\infty\sqrt{D_\infty})\) on \(J_\infty\), zero elsewhere. For clarity, the tails are uniformly small by (6)–(7) since \(|y|\) large forces \(|v|\) large. On bounded sets away from limiting endpoints convergence is uniform, and near each finite endpoint the corresponding simple root gives a uniform bound by a constant times inverse square root of distance to the moving endpoint. This proves the assertion.

If the objectives tend to one, with scaled sets \(E_n\) of lengths \(l_n\), then
\[
 \left\|\sqrt{q_n}-\mathbf1_{E_n}/\sqrt{l_n}\right\|_2\to0
\]
by the unit norms and inner product. Hence \(\mathbf1_{E_n}/l_n\to q_\infty\) in \(L^1\) by Cauchy–Schwarz. The lengths cannot tend to zero by absolute continuity, or to infinity by tightness. Extract a positive finite limit \(l\) and almost everywhere convergence. The limiting density must take only the values zero and \(1/l\) almost everywhere. Its continuity on \(J_\infty\) and unit integral force it to equal \(1/l\) there. This is impossible on an infinite interval. On a finite interval it gives the entire identity \(Q_\infty^2=(Z_\infty/l)^2D_\infty\), impossible at a simple root. This proves the strict gap.

## 4. A phase estimate uniform in depth

In the rest of the proof \(d\to\infty\) and \(K/d\to\rho\in(0,\infty)\). All sample sets have at most \(K\) sites at distances at least \(d\). For the phase calculation let \(A\) denote the intercept of the tangent to \(g\) at \(x_0\). We use the parameters
\[
 g_0=g(x_0),\quad M=g'(x_0),\quad A=g_0-Mx_0,\qquad
 \lambda=|M|\delta h,\qquad W=(1+\lambda)/h .
\]
Write \(B(\theta)=|B(\theta)|\exp(i(A\theta+M\sin\theta+r(\theta)))\) on the open half-circle. Expanding each rational fraction exactly through its linear term gives
\[
 r'(\theta)=\frac12\sum_i\frac{e_i u_i^2 y^2}{1+t_i x},
 \qquad |r'(\theta)|\lesssim \frac{y^2}{\sin\theta}. \tag{8}
\]
The bound uses (5) and \((1+t_i x)^2-(1-t_i^2)(1-x^2)=(t_i+x)^2\).

We give details of a truncation estimate because an \(L^2\) error alone need not control (1) on a growing set. For fixed cutoff size \(T>2\), \(0<\epsilon<1/4\), take a smooth cutoff \(0\le\chi\le1\) supported where
\[
 |v|\le 2T,\qquad \min(\theta,\pi-\theta)\ge\epsilon h ,
\]
equal to one where \(|v|\le T\) and the minimum is at least \(2\epsilon h\). Use a product of three monotone transitions (one in \(|v|\) and one at each end), so the variation is absolutely bounded and the \(v\)-derivative bounded in terms of \(T,\epsilon\). Write \(b_j^\chi\) for (2) with the cutoff inserted. Uniformly,
\[
 \sum_{j\in S}|b_j-b_j^\chi|
 \ \lesssim_\rho\ e^{-cT}+\sqrt\epsilon . \tag{9}
\]

To see this, partition the half-circle into intervals of length at most \(h\) on which \(\sin\theta\asymp\sigma\) for some \(\sigma\) at least a constant times the interval length \(\ell\). More explicitly, work from each endpoint to the midpoint, using dyadic intervals of distances \([2^{-k-1}h,2^{-k}h]\), \(k\ge0\), and then intervals of length \(h\) truncated at the midpoint (\(h\le\sqrt2<\pi/2\)). On one such interval let \(m=\inf |v|\). The supremum plus variation of the amplitude
\[
 (1-\chi)|B|e^{ir}
\]
is bounded by \(C e^{-cm}/\sqrt h\), decreasing \(c>0\) if necessary. Indeed \(|B|\) is unimodal by log concavity of \(F\) in \(x\), and the variation of \(r\) is \(O((1+m)^4)\) by (6), (8) and \(\ell\lesssim\sigma\).

Here is the integral estimate we use, also valid for other amplitudes with the same supremum plus variation bound \(U\). On an interval of length \(\ell\) with \(\sin\theta\asymp\sigma\), put
\[
 W_I=1/\ell+|M|\sigma\ell,\qquad j_I=A+M\cos\theta_I
\]
for any point \(\theta_I\) of the interval. The integral with phase \((A-j)\theta+M\sin\theta\) has modulus bounded by
\[
 C U\sqrt{\ell/W_I},\qquad
 \text{and by }\ C U/|j-j_I|\quad\text{if }|j-j_I|>C_0 W_I. \tag{10}
\]
Constants may depend on the comparability in \(\sin\theta\asymp\sigma\). For a monotone phase derivative of modulus at least \(a>0\), integration by parts bounds the integral by \(C U/a\) since the reciprocal has variation at most \(2/a\). This proves the second estimate. For the first, use the trivial bound \(U\ell\) and, if \(M\ne0\), remove the interval where the derivative has modulus at most \(\sqrt{|M|\sigma}\). Its length is \(O(1/\sqrt{|M|\sigma})\) by the second derivative, and the same bound times \(CU\) holds on the remaining pieces by the first derivative estimate.

Summing (10) over the near sites and then the far sites by integral comparison on both sides gives, after division by \(CU\), a bound
\[
 \min(K,1+W_I/d)\sqrt{\ell/W_I}
 +1/W_I+d^{-1}\log(1+Kd/W_I). \tag{11}
\]
This is \(O_\rho(\sqrt\ell)\). For the first term use \(\min(K,W_I/d)\le\sqrt{KW_I/d}\), \(1/W_I\le\ell\le\sqrt2\). For the last use \(\log(1+u)\le C\sqrt u\). Thus each piece costs \(O_\rho(e^{-cm}\sqrt{\ell/h})\). The intervals beyond \(|v|=T\) give an exponentially small sum by unit spacing in \(v\) and the summable dyadic square roots at the ends. Those meeting distances below \(2\epsilon h\) at either endpoint cost \(O_\rho(\sqrt\epsilon)\) by the same geometric series. This proves (9).

On the cutoff support, and with \(2T,\epsilon\) replaced by \(3T,\epsilon/2\), one has
\[
 \sin\theta\asymp_{T,\epsilon}s,\quad |y|\lesssim_T 1,
 \quad \operatorname{dist}(y,\partial J)\gtrsim_{T,\epsilon}1. \tag{12}
\]
For the first comparison, if \(\sin\theta_0\) greatly exceeds \(Th\) use Lipschitz continuity, and otherwise use the endpoint distances and \(\sin\theta_0+h\asymp s\). For the last, \(1-|x|\ge\sin^2\theta/2\) and \(s^2\ge\delta\). On this enlarged interval \(\sqrt h\,|B|\) and \(r\) have bounded first \(v\)-derivatives. Indeed \(dy/dv=-\sin\theta/s\), (8) applies, and
\[
 Q'/Q=\sum u_i-y\sum_i u_i^2/(1+u_i y)
\]
is bounded there by (5). Each denominator is bounded below since its root is outside \(J\) and \(|y|\) is bounded (for small \(|u_i|\) use \(1-|u_i y|\)). These bounds are uniform for fixed \(T,\epsilon\).

We record consequences of (10)–(12) on the main part. Its interval has length at most \(4Th\) with \(\sin\theta\asymp_{T,\epsilon}s\), and the amplitude with cutoff has supremum plus variation \(O_{T,\epsilon}(1/\sqrt h)\). Directly using the trivial and second derivative estimates above, and \(|M(x-x_0)|\lesssim_T |M|\delta\), gives
\[
 |b_j^\chi|\lesssim_{T,\epsilon} W^{-1/2},\qquad
 |b_j^\chi|\lesssim_{T,\epsilon}\frac{1}{\sqrt h\,|j-g_0|}
 \quad(|j-g_0|>C_{T,\epsilon}W). \tag{13}
\]
Consequently if \(W\to\infty\) and \(W/(Kd)\to0\) or \(\infty\), the sampled sum tends to zero. In the latter case use \(K/\sqrt W\). In the former the near sites cost \(O((1+W/d)/\sqrt W)\) and the rest cost
\[
 O\left(W^{-1/2}+\frac{\sqrt W}{d}\log(1+Kd/W)\right)=o(1),
\]
using \(hW\ge1\). Then remove the cutoff by (9). For bounded \(W\), \(h\) is bounded below and all sites except one closest to \(g_0\) cost \(o(1)\) in total, by the second estimate of (13), the harmonic sum \(O(\log(2K)/d)\) and (9).

## 5. Bounded spread cannot give a strict win

Suppose \(W\) stays bounded along a sequence of strict wins. The last conclusion forces a normalized coefficient to approach modulus one. By Parseval the circle functions \(B\) approach signed monomials in \(L^2\) with normalized circle measure, so \(|B|^2\to1\) in \(L^1\). On a subsequence the normalized functions \(F(x)/(\pi^{-1}\int_0^\pi F(\cos u)\,du)\) converge to one for almost every \(x\). This implies
\[
 \sum t_i^2\longrightarrow0,\qquad \sum t_i\longrightarrow0. \tag{14}
\]
Indeed choose any three distinct interior points of convergence. The second derivative of the log of the normalized function is at most \(-\sum t_i^2/4\). Its excess at the middle point above linear interpolation between the others is at least \(\sum t_i^2/8\) times the product of the two adjacent distances. The excess tends to zero. Expanding the log differences at two points now proves the second assertion.

Strip the dominant tap of each factor, removing a common scalar and an integer shift. The remaining Laurent product is
\[
 P(z)=\prod_i(1+q_i z^{\eta_i}),\quad \eta_i\in\{-1,1\},
 \quad |q_i|\le1,\quad t_i=2q_i/(1+q_i^2).
\]
Here \(\eta_i=1\) for a dominant constant tap, and \(-1\) otherwise. Since \(|q_i|\le|t_i|\) and \(|t_i-2q_i|\le 2|q_i|^3\), (14) implies \(V=\sum q_i^2\to0\), \(\sum q_i\to0\). Also \(M\) is bounded since \(W\) is bounded and \(\delta\ge h^2\). As \(e_i=-\eta_i(1-q_i^2)/(1+q_i^2)\), (3) gives \(M=\sum \eta_i q_i+O(V)\). Extract a finite limit \(a\) of \(\sum\eta_i q_i\). Expanding the log on the circle shows \(P(e^{i\theta})\to e^{ia\sin\theta}\) uniformly. This limit must have a Fourier coefficient of modulus one. Indeed convergence is also in coefficient \(\ell^2\), so a sequence of such near-unit coefficients cannot escape to infinity. Equality in the projection bound makes the limit a unit multiple of a monomial. Its argument derivative \(a\cos\theta\) must be constant, giving \(a=0\).

Put \(U_\pm=\sum_{\eta_i=\pm1}q_i\) and \(b=\max(|U_+|,|U_-|,V)\to0\). If \(b=0\) the product is a monomial. Otherwise on the circle
\[
 P(z)=1+U_+z+U_-z^{-1}
 -\tfrac12\sum_i q_i^2 z^{2\eta_i}+O(b^{3/2})
\]
by the log series and \(\max|q_i|\le\sqrt b\). Some coefficient at \(\pm1,\pm2\) has modulus at least \(b/5\) for small \(b\), while the constant coefficient tends to one. On both circles of radii \(b^{1/4}, b^{-1/4}\) the log series is uniformly bounded, since the linear terms after summation cost at most \(2b^{3/4}\) and the higher terms cost \(O(Vb^{-1/2})\). Laurent coefficient bounds give \(|[z^j]P|\le C b^{|j|/4}\). Thus the sum outside \(|j|<d/2\) is \(O(b^{d/8})=o(b^2)\). At most one sampled site is inside, where the largest modulus is the constant coefficient's. The coefficient norm exceeds this modulus by at least a fixed positive multiple of \(b^2\) by the nearby coefficient just found and bounded norm. This contradicts strict success. The argument excludes all sequences of strict wins of bounded \(W\).

## 6. Large phase variation

It remains by subsequences to consider \(W\asymp Kd\). Suppose first that \(\lambda\to\infty\), and put \(W_0=|M|\delta=\lambda/h\sim W\). Let \(Y_j=((j-A)/M-x_0)/\delta\). With \(q(y)=\delta p(x_0+\delta y)\) as in Section 3, we claim
\[
 |b_j^\chi|\le \sqrt{2/W_0}\,a(Y_j)+o(W_0^{-1/2}),\qquad
 a(y)=\chi(\arccos(x_0+\delta y))\sqrt{q(y)} \tag{15}
\]
where \(a\) is zero off \(J\), and we view \(\chi\) as a function of \(\theta\). Both the error uniform in all \(j\) and the uniform Lipschitz bound for \(a\) are for fixed \(T,\epsilon\). The Lipschitz bound follows from (7), (12) and \(D_0=(\sin\theta/s)^2\), whose \(y\)-derivative is bounded.

For the integral in (2) change to \(v\) and pull out \(\sqrt h/\pi\). The amplitude \(\chi\sqrt h\,|B|e^{ir}\) has bounded supremum and first derivative. The remaining phase is \(\lambda\psi(v)=(A-j)\theta+M\sin\theta\), with
\[
 \psi'=\operatorname{sgn}(M)(y-Y_j),\quad
 \psi''=-\operatorname{sgn}(M)\sin\theta/s,\quad |\psi'''|\le h/s\le1 .
\]
On the enlarged interval in (12) the second derivative has modulus bounded above and below by positive constants. There is at most one stationary point. If none lies in the enlarged interval the first derivative is bounded away from zero on the support by its fixed \(v\)-distance from the enlarged boundaries, giving \(O(1/\lambda)\) there. The same estimate applies if the point lies closer than half that margin to the enlarged boundary. Otherwise remove radius \(\eta=\lambda^{-2/5}\) about the point \(v_*\). The two remaining integrals are \(O(1/(\lambda\eta))\) by the monotone derivative estimate. In the removed piece freeze the amplitude and use the quadratic Taylor phase, at cost \(O(\eta^2+\lambda\eta^4)\). Extending the quadratic integral to the line costs \(O(1/(\lambda\eta))\). These are all \(o(\lambda^{-1/2})\). The full integral for curvature \(b=\psi''(v_*)\) is
\[
 \int_{\mathbb R} e^{i\lambda b u^2/2}\,du
 =\sqrt{\frac{2\pi}{\lambda |b|}}\ e^{i\,\operatorname{sgn}(b)\pi/4}.
\]
This follows by inserting \(e^{-\xi u^2}\), using the Gaussian formula continued to the right half-plane, then sending \(\xi\downarrow0\). Integrating by parts on each tail beyond \(T'>0\) with decreasing amplitude \(e^{-\xi u^2}/u\) on the positive tail gives a uniform bound \(C/(\lambda|b|T')\), and reflection handles the other tail. This calculation also proves the corresponding complex leading term before taking real parts. At \(v_*\) one has \(y=Y_j\). Using (2) for \(|B|\) and \(|b|=\sin\theta/s\), the squared modulus of the leading term before taking the real part is
\[
 \frac{h^2}{\pi^2}\chi^2 |B|^2 \frac{2\pi}{\lambda |b|}
 =\frac{2h^2 s}{\lambda}\chi^2 p(x)
 =\frac{2}{W_0}\chi^2 q(Y_j).
\]
The integral error after restoring the prefactor is \(o(\sqrt{h/\lambda})\), proving (15).

The \(Y_j\) have separation at least \(\Delta=d/W_0\asymp1/K\). Center intervals of length \(\Delta\) on them and call their union \(E'\). By the Lipschitz bound,
\[
 \Delta\sum_{j\in S}a(Y_j)
 \le \int_{E'}\sqrt q+O_{T,\epsilon}(K\Delta^2)
 \le \sqrt{RK\Delta}+o(1).
\]
This uses the unrestricted characterization of \(R\) in Section 2. Since \(K/\sqrt{W_0}=O(1)\), (15) gives a limiting upper bound \(\sqrt{2R\rho}\) on the sampled sum. Removing the cutoff by (9) preserves it.

## 7. Bounded phase variation and the Gaussian alternative

Assume \(W\asymp Kd\) and bounded \(\lambda\), so \(h\asymp1/(Kd)\to0\). Pass to a subsequence where \(s/h\) stays bounded or tends to infinity.

If \(s/h\) is bounded, \(\theta_0\) is within \(O(h)\) of one of the endpoints. By reflecting \(H(z)\) to \(H(-z)\) if needed, use the endpoint zero. From (7) and the exponential bound there,
\[
 \sum_j|b_{j+1}-b_j|^2
 =\frac1\pi\int_0^\pi 4\sin^2(\theta/2)|B(\theta)|^2\,d\theta
 =O(h^2).
\]
Here the zero extension is used on both sides. Compare \(|b_j|\) with the average of the absolute values on the block of integers \([j,j+d-1]\). The difference costs at most the sum of absolute successive differences within the block. Disjointness and Cauchy–Schwarz give
\[
 \sum_{j\in S}|b_j|\le\sqrt{K/d}+O(\sqrt{Kd}\,h)=\sqrt\rho+o(1). \tag{16}
\]

If \(s/h\to\infty\), then \(\delta/s^2\to0\), \(\sin\theta_0/s\to1\) and both angular endpoints recede to infinity in \(v\). The maximum is interior eventually. Also
\[
 \sum u_i=0,\qquad \max |u_i|\le\delta/(1-|x_0|)\to0 .
\]
Pass to limits \(b_*=\lim\sum u_i^2\) and \(\mu=\lim M\delta h\). The log expansion gives \(Q(y)\to e^{-b_* y^2/2}\) locally uniformly on the real line, since the cubic remainder is bounded on compacts by \(C\max|u_i|\sum u_i^2\). Here \(b_*>0\) by (5) at \(y=2\), and \(y(v)\to-v\) locally uniformly. Consequently \(Z\to Z_*=\int_{\mathbb R}e^{-b_*v^2/2}\,dv\) by (6)–(7). The phase of \(B\), after subtracting its value at \(\theta_0\) and \(g_0hv\), tends locally uniformly to \(-\mu v^2/2\). Indeed the remaining \(v\)-derivative is \(M\delta h\,y+h r'(\theta)\), with the last term tending to zero locally by (8) and \(h/s\to0\).

Let \(\widehat f(u)=(2\pi)^{-1/2}\int f(v)e^{-iuv}\,dv\), where
\[
 f(v)=Z_*^{-1/2}\exp(-b_*v^2/4-i\mu v^2/2).
\]
Convergence of the scaled complex amplitudes in \(L^1\) follows from the exponential bound in (7). Thus (2) gives, uniformly in \(j\),
\[
 b_j=\sqrt{2h}\,\Re\!\left[
 e^{i(\arg B(\theta_0)-j\theta_0)}\widehat f(h(j-g_0))\right]
 +o(\sqrt h). \tag{17}
\]
The squared modulus of \(\widehat f\) is a centered Gaussian probability density. This follows by the complex Gaussian formula with positive real part and the unit \(L^2\) norm of \(f\), or directly by squaring the formula. The envelope \(|\widehat f|\) is Lipschitz. Repeating the disjoint interval argument after (15) with mesh \(dh\asymp1/K\) and \(R_G\) in place of \(R\) shows
\[
 \limsup\sum_{j\in S}|b_j|\le\sqrt{2R_G\rho}.
\]
The errors sum to \(o(1)\) since \(K\sqrt h=O(1)\).

For ternary filters every factor is up to sign \(1,z,1+z,1-z\), unless the response vanishes. The last two give \(2e^{i\theta/2}\cos(\theta/2)\) and \(-2ie^{i\theta/2}\sin(\theta/2)\) respectively, the centered identity from D2 named in Section 1. Thus \(g\) is constant and \(M=0\), excluding Section 6. As \(1<2R_G\le2R\), Sections 4–7 give the following bound along **any sequence of strict wins** with \(K/d\to\rho\).
\[
 \limsup\left(\sum_{j\in S}|b_j|\right)^2
 \le
 \begin{cases}
 2R\rho & \text{real},\\
 2R_G\rho & \text{ternary}.
 \end{cases} \tag{18}
\]
Indeed a violating subsequence can be refined to bounded \(W\) or \(W\to\infty\), then to a limit of \(W/(Kd)\) in the extended nonnegative line and to the alternatives treated above. A strict win has gain greater than one, so subcritical sequences cannot have infinitely many such wins.

## 8. Real attainment for every spectral shape

Take any fixed finite product realizing the density \(p\) in Section 2 and let its normalized circle function be \(B_0\). Take a finite union \(E\) of disjoint nondegenerate closed subintervals of \((-1,1)\) with positive distances between components and length \(l\). It suffices to use these sets, by the reduction in Section 2 and approximation from within. We may shrink and separate intervals while changing their lengths and integrals arbitrarily little.

For a positive parameter \(N\) use the circle function
\[
 B_0(\theta)e^{iN\sin\theta}.
\]
It has normalized circle norm one. For fixed \(N\) it is a uniform limit, up to a delay and scalar, of real products by multiplying the original polynomial by
\[
 (1+Nz/(2m))^m (z-N/(2m))^m
\]
and removing \(z^m\), then letting the integer \(m\to\infty\). This is the exponential limit on the circle. It gives convergence of coefficient norms by Parseval and of every selected coefficient. Each finite set of at most \(K\) separated integer sites fits after shifting by \(m\) for sufficiently large \(m\). Thus by padding, the gain on any such set for the limiting function is a lower bound for the original supremum at the same \(d,K\).

Write \(c_j(N)\) for its Fourier coefficients. For \(x=j/N\) in a fixed compact subinterval of \((-1,1)\), put \(\beta(x)=\arccos x\), \(\Phi(x)=\sqrt{1-x^2}-x\beta(x)\). The calculation of Section 6 on the positive half-circle gives
\[
 c_j(N)=\sqrt{2p(x)/N}
 \cos\big(N\Phi(x)-\pi/4+\arg B_0(\beta(x))\big)+o(N^{-1/2}). \tag{19}
\]
Indeed the phase is \(\sin\theta-x\theta\) with unique critical point \(\beta(x)\), curvature \(-\sin\beta(x)\), and away from the critical point's fixed neighborhood the monotone derivative is bounded away from zero. The fixed polynomial amplitude is smooth up to the endpoints. The same radius \(N^{-2/5}\) argument applies uniformly. Equation (2) supplies the normalization.

Take \(w=\lfloor\sqrt d\rfloor\), \(D=d+w\), \(N=KD/l\). In each component \([a,b]\) of \(E\) use \(\lfloor K(b-a)/l\rfloor\) windows of integer sites starting at
\[
 j_i=\lceil Na\rceil+iD,\qquad i=0,\ldots,\lfloor K(b-a)/l\rfloor-1 ,
\]
with offsets \(0,\ldots,w\). They lie in \(N[a,b]\), are separated by at least \(d\), including across components for large \(d\), and use at most \(K\) windows. Choose the maximum absolute coefficient in each. For almost every \(u\in(0,(b-a)/l)\), \(i=\lfloor Ku\rfloor\) eventually occurs and \(j_i/N\to x=a+lu\) with \(\beta(x)/\pi\) irrational. For every tolerance \(\eta>0\) some finite set of nonnegative multiples of \(\beta(x)\) is \(\eta\)-dense modulo \(\pi\). In fact two multiples in the same short interval give a positive multiple congruent to a nonzero signed step of size less than \(\eta\), and iterating it through one turn suffices. Since \(\Phi'=-\beta\), the phase changes for those fixed offsets \(k\) are \(-k\beta(x)+o(1)\), including the continuous argument of \(B_0\) locally. Eventually the offsets fit in the window, so (19) gives a lower limit of at least \(\sqrt{2p(x)}\) for \(\sqrt N\) times the window maximum by letting \(\eta\downarrow0\).

Integrate these nonnegative step functions of \(u\) (set unused remainders to zero) and apply Fatou's lemma, summing over components. The lower limit of the sum of the chosen moduli times \(\sqrt N/K\) is at least \(\sqrt2\,\int_E\sqrt p/l\). As \(K^2/N\to\rho l\), (1) and padding give
\[
 \liminf G_{\mathbb R}(d,K)\ge 2\rho\,\frac{(\int_E\sqrt p)^2}{l}.
\]
Taking the supremum proves real attainment in the limit.

## 9. Ternary attainment and passage to the thresholds

Use \(H=(1-z^2)^m\) with \(m\to\infty\). Here \(F=(1-x^2)^m\), \(x_0=0\), \(\delta=2\sqrt{1-e^{-1/m}}\sim2/\sqrt m\), \(h\sim2/\sqrt m\), \(g_0=m\), \(M=0\). In (17) we have \(b_*= \lim 2m\delta^2=8\), \(\mu=0\), and \(B(\pi/2)>0\). The Gaussian transform is positive and the phase factor is real of modulus one on every even site. Given any \(u>0\), choose \(m\) a nearest integer to \((Kd/u)^2\), so \(Kdh\to2u\). Use \(K\) sites at step \(2\lceil d/2\rceil\), starting at the even integer nearest to \(m-(K-1)\lceil d/2\rceil\). They fit in \([0,2m]\) eventually. The scaled sites in (17) form a Riemann grid spanning \([-u,u]\) in the limit with mesh asymptotic to \(dh\). Summing (17) in modulus yields limiting gain
\[
 2\rho\,\frac{(\int_{-u}^u|\widehat f|)^2}{2u}.
\]
Optimizing over \(u\) gives \(2\rho R_G\) by centered Gaussian scaling.

Together with the pure delay lower bound and (18), these attainments give the claimed gain limits. Indeed any excess of a supremum by a fixed positive amount over the proposed limit would supply a subsequence of strict wins exceeding that limit by at least half that amount. The exclusion after (18) gives the eventual subcritical equalities, since a supremum greater than one supplies a strict win. For either alphabet take \(K=\lfloor\rho d\rfloor\) below and above the respective critical ratio. Monotonicity in \(K\) and the strict supercritical gain bound squeeze the threshold divided by \(d\) to that ratio. Finiteness for all large gaps implies finiteness for every smaller gap by retaining the same witness.

## 10. Exact numerical bounds

All terminating decimals in comparisons denote rationals. The finite sums and inequalities here are checked in **verify.py** with integer and rational arithmetic. We use
\[
 \pi_-=3.141592653589<\pi<3.141592653590=\pi_+ .
\]
Indeed \(\pi=16\arctan(1/5)-4\arctan(1/239)\), since the tangent of \(4\arctan(1/5)\) is \(120/119\) by doubling twice and the difference with \(\arctan(1/239)\) is in \((0,\pi/2)\) with tangent one. Take the alternating arctangent sums through indices 11 and 12 starting at zero for each argument, reversing bounds for the subtracted term.

For (4) set \(U(x)=\int_0^x e^{-t^2}\,dt\). The derivative of \(U(x)^2/x\) for \(x>0\) has the sign of \(2xe^{-x^2}-U(x)\), a function vanishing at zero with derivative \((1-4x^2)e^{-x^2}\) and negative limit at infinity. Hence the positive maximizer \(x_*\) is unique. Write
\[
 P_n(x)=\sum_{j=0}^n\frac{(-x^2)^j}{j!},\qquad
 Q_n(x)=\sum_{j=0}^n\frac{(-x^2)^j}{j!(2j+1)} .
\]
For \(a=0.98993908284,\ b=0.98993908285\), rational evaluation gives
\(2P_{15}(a)>Q_{16}(a)\) and \(2P_{16}(b)<Q_{15}(b)\).
Alternating bounds for \(e^{-x^2}\) and \(U(x)/x\) on \((0,1)\) give \(a<x_*<b\). Since \(U(x)/x=\int_0^1 e^{-x^2v^2}\,dv\) decreases and \(\tau^2=\pi/(32x_*^2(U(x_*)/x_*)^4)\), we get
\[
 (0.5617340)^2<
 \frac{\pi_-}{32b^2 Q_{16}(a)^4}
 \le\tau^2\le
 \frac{\pi_+}{32a^2 Q_{15}(b)^4}
 <(0.5617341)^2 .
\]

For the real bound use \(F(x)=1-\alpha x^2\) with \(\alpha=8671/10000\), realized by \(t_i=\pm\sqrt\alpha\), and the full interval. Direct substitution gives
\[
 \gamma\le\frac{\pi(1-\alpha/2)}{4 I^2},
 \qquad I=\int_0^1\frac{\sqrt{1-\alpha x^2}}{(1-x^2)^{1/4}}\,dx .
\]
Let \(J_j=\int_0^1 x^{2j}(1-x^2)^{-1/4}\,dx\). Integrating the derivative of \(x^{2j-1}(1-x^2)^{3/4}\) gives \(J_j/J_{j-1}=(4j-2)/(4j+1)\) for \(j\ge1\). For \(J_0\), set \(x=1-v^4\) and expand \((1-v^4/2)^{-1/4}\) by its positive binomial series. Thus
\[
 J_0> B=4(0.8408964152)\sum_{j=0}^{30}\frac{c_j}{4j+3},\qquad
 c_0=1,\quad c_j=c_{j-1}\frac{4j-3}{8j}.
\]
The decimal lower bound for \(2^{-1/4}\) follows by fourth powers. In \(\sqrt{1-z}=1-\sum_{j\ge1}w_j z^j\) we have \(w_1=1/2\), \(w_{j+1}/w_j=(2j-1)/(2j+2)\), hence \(0<w_j\le1\). Bounding the omitted terms by a geometric series gives
\[
 I\ge J_0\left(1-\sum_{j=1}^{150}w_j\alpha^j J_j/J_0
                    -\frac{\alpha^{151}}{1-\alpha}\right)>0.9396471.
\]
The last inequality is rational with \(J_0\) outside the parentheses replaced by \(B\), using the ratios inside. Finally
\[
 \pi_+(1-\alpha/2)<4(0.9396471)^2(0.503874),\qquad
 0.5617340>1.1148(0.503874).
\]
Section 3 gives \(\gamma>1/2\), completing all comparisons.

### Supplementary finite checks

The verifier also tests (3) and (8) on rational inputs and implements (1) for the two fixed products below. With weights \(|h_j|\), the best sum on a prefix of length \(n\) with at most \(k\) sites is the larger of the best sum on length \(n-1\) with that budget and \(|h_{n-1}|\) plus the best sum on length \(\max(0,n-d)\) with budget \(k-1\). These are the exhaustive alternatives of skipping or including the final index, with empty prefix or zero budget giving zero. For \((1-z^2)^5\) at gap four the maxima with two and three sites are \(15\) and \(16\), with squared norm \(252\). At gap eight for \((1+z)^{154}(1-z)^6\) the maxima of (1) with seven and eight sites lie in \((0.999491,0.999492)\) and \((1.000326,1.000327)\), respectively. These checks are independent of the limit proof.

