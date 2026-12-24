# A sharp sieve criterion for divisor bounds at every shift

Javi Lopez · 23 December 2026 · Prior-work note updated 24 December 2026

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Finite proof guide](formal/README.md) · [Public checks](https://github.com/Javilop/erdos-826-divisor-envelopes/actions)

A partial result on [Erdős #826](https://www.erdosproblems.com/826). The original forward bound is linear in the shift. The divisor bounds here are superlinear and hold on both sides of the same integer.

## What the paper proves

Write $\tau$ for the number of positive divisors, $\gamma_0=e\log 2$ and $B_0=(e\exp(1/e)-1/2)\log 2$. All logarithms are natural. Put $T=\log X$ and $L=\log T$.

1. For any fixed $\varepsilon>0$ there are at least $X\exp(-cT/L^2)$ integers $n$ in every sufficiently large interval $[X,2X]$ satisfying

$$
\tau(n+h)\le C |h|^{\gamma_0}(\log(2|h|))^{B_0+\varepsilon}
$$

   simultaneously for all nonzero integer shifts with $n+h\ge1$. Theorem 1 gives the stronger convergent-series form.
2. For every fixed $\gamma>\gamma_0$, Theorem 2 gives the pure power $C |h|^\gamma$ with count at least $X\exp(-c T^\rho L^{-\rho/(2(z-1))})$, where $1<z<e$, $\rho=z\log z-z+1$ and $\gamma=z\log 2/\rho$.
3. For nondecreasing $g\ge1$, replace the logarithmic factor in the first bound by $(\log(2|h|))^{B_0} g(|h|)^{\gamma_0}$. Convergence of $\sum_{j\ge1}1/(j g(2^j))$ is necessary and sufficient for attaining probability bounded below with **some** family of sieve weights satisfying (2) and (3), for a suitable constant $C$. Theorem 3 concerns that class of weights. It allows exceptional centres.

At the endpoint the choice of sieve scale depends on the divisor count of the shift. For the upper tail, sorting the prime factors and counting the initial product in a short interval of log divisor count saves a square root. In the converse, correlations at small primes are retained while large prime incidences can be replaced in the required polynomial expectations.

## Prior work and scope

The historical statement is [Erdős and Straus, problem 4.33.2.II.(2)](https://users.renyi.hu/~p_erdos/1974-27.pdf#page=7). See [Tao and Teräväinen](https://arxiv.org/abs/2512.01739) and [Lau, Corollary 1.2](https://arxiv.org/abs/2604.15042v3). [Choi's consolidated November preprint](https://zenodo.org/records/24666870) gives both directions for every fixed exponent above $e\log 2$, and a count with any power of $T$ strictly between $\rho$ and 1. C. M. Hong had already reached the endpoint with a logarithmic loss in [Theorem 8 and Corollary 12](https://hexagonmath.org/pdf/2612.05319v1#page=16) on 21 December 2026. Hong obtains the same scale for the count, including on shorter intervals, with an unspecified power of the logarithm. Our contribution at the endpoint in the dyadic interval is the explicit logarithmic exponent, the series refinement and the weighted converse. We also improve the count above the endpoint. For the unweighted scarcity question see [Choi's earlier preprint](https://zenodo.org/records/24650835).

## Reproduce the checks

Use Python 3.11 or later with the standard library, Lean 4.36.0, and a TeX installation with Poppler. From the repository root run

```sh
sha256sum --check SHA256SUMS
python3 -B checks/test.py
(cd formal && python3 -B verify.py)
bash checks/build.sh
```

On macOS the first command can be replaced by `shasum -a 256 -c SHA256SUMS`. The paper build uses Tectonic if available and otherwise pdfLaTeX. The supplied PDF is preserved.

The Python checks compare finite sieve polynomials, prime-power reduction and resampling, with four negative controls. The Lean project checks the finite Brun inequalities using `Init`, 17 signature tests, four witnesses, 21 axiom reports, 17 altered statements and fresh kernel replays. The analytic estimates and main theorems are proved in the paper. Neither the finite tests nor the Lean files certify those theorems in full.

## Attribution and licensing

Javi Lopez used OpenAI Codex extensively in the research, proof development, checking, programming and writing. [MIT](LICENSE) covers the code. [CC BY 4.0](LICENSE-DATA) covers the manuscript and original documentation.
