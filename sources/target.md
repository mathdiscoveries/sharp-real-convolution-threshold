# The sharp impulse threshold for real two-tap convolution

Let \(T=\{-1,0,1\}\) and \(A\in\{\mathbb R,T\}\). At any integer depth \(L\ge1\) take independent choices \((a_\ell,b_\ell)\in A^2\) and define the impulse response of full stride-one single-channel linear convolution by
\[
 H(z)=\prod_{\ell=1}^L(a_\ell+b_\ell z)=\sum_{j=0}^L h_jz^j.
\]
For integers \(d\ge4\), \(K\ge2\), let \(G_A(d,K)\) be the supremum of
\[
 K-\|ch-y\|_2^2
\]
over all such depths and filters, all real \(c\), and all \(y\in T^{L+1}\) with exactly \(K\) nonzero entries whose indices have pairwise distances at least \(d\). Let \(K_A(d)\) be the least \(K\ge2\) with \(G_A(d,K)>1\), taking value \(+\infty\) if none exists. This is the threshold for beating the best scaled single delay.

Use Lebesgue measure for lengths and integrals. On \((-1,1)\) form
\[
 f(x)=\frac{1}{\sqrt{1-x^2}}\prod_{i=1}^{m}(1+t_i x)^{n_i},
 \qquad p(x)=\frac{f(x)}{\int_{-1}^1 f(u)\,du},
\]
where \(0\le m\le9\) is an integer, \(t_i\in[-1,1]\) are distinct and nonzero, and \(n_i\) are arbitrary positive integers. The empty product is one. Define
\[
 R=\sup_{p,E}\frac{\left(\int_E\sqrt{p(x)}\,dx\right)^2}{|E|},
 \qquad \gamma=\frac1{2R},
\]
where \(E\subseteq(-1,1)\) is a union of at most three intervals of positive total length. Also set
\[
 \operatorname{erf}(u)=\frac2{\sqrt\pi}\int_0^u e^{-v^2}\,dv,
 \qquad
 \tau=\left(\sup_{u>0}\sqrt{2\pi}\,\frac{\operatorname{erf}(u)^2}{u}\right)^{-1}.
\]

**Theorem.** The thresholds are finite for every \(d\ge4\), and along the integers
\[
 \frac12<\lim_{d\to\infty}\frac{K_{\mathbb R}(d)}d
 =\gamma<0.503874<0.51<
 \lim_{d\to\infty}\frac{K_T(d)}d=\tau,
 \qquad 0.5617340<\tau<0.5617341 .
\]
In particular \(K_T(d)/K_{\mathbb R}(d)\to\tau/\gamma>1.1148\).

For every \(\rho\in(0,\infty)\) and every sequence of integers \(K=K(d)\ge2\) with \(K/d\to\rho\),
\[
 G_{\mathbb R}(d,K)\longrightarrow\max\{1,\rho/\gamma\},
 \qquad G_T(d,K)\longrightarrow\max\{1,\rho/\tau\}.
\]
For \(\rho<\gamma\) the real gain is exactly one for all sufficiently large \(d\), and the same holds for the ternary gain when \(\rho<\tau\).

The value of \(R\) is unchanged if one allows arbitrarily many distinct factors and arbitrary measurable subsets of positive length. For every fixed integer \(N\ge0\), the supremum with \(\sum_i n_i\le N\) is a maximum and the same reduction to nine factors and three intervals holds.
