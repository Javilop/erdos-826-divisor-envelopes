# Finishing Theorem 3 after the transfer lemma

This note proves [the weighted converse](paper.tex#L122-L159) from the two lemmas preceding it. It covers [the whole final argument](paper.tex#L661-L816), including why every transferred prime is allowed, the uniform estimate for the capped probability and the two moments. The conclusion concerns probability under admissible weights. It allows exceptional centres of vanishing probability.

## Statement and inputs

Use natural logarithms except in $\log_2$. Put

$$
T=\log X,\quad L=\log T,\quad Y=\exp(T^{2/3}),\quad
a=\exp(1/e),\quad
F_g(k)=k^{e\log 2}(\log(2k))^{(ea-1/2)\log 2}g(k)^{e\log 2}.
$$

Let $g\ge1$ be nondecreasing with $\sum_{j\ge1}1/(j g(2^j))=\infty$. Fix $C>0$. Draw $n$ on the integers in $[X,2X]$ with probability $w(n)/Z$, where

$$
w(n)=\sum_\alpha c_\alpha\mathbf1_{n\equiv v_\alpha\bmod D_\alpha}\ge0,
\qquad Z=\sum_n w(n)>0,\qquad
\sum_\alpha |c_\alpha|\le Z X^{-\eta}.
$$

Here $\eta>0$ is fixed, the expansion is finite, and the moduli are positive integers. Among $Y<p\le X$ omit primes of bounded total reciprocal mass. For all remaining primes define

$$
\mathcal B_p=\{v_\alpha\bmod p:p\mid D_\alpha,\ c_\alpha\ne0\},
\qquad
v(k)=\max\bigl(\{0\}\cup\{\log p/T:-k\bmod p\in\mathcal B_p\}\bigr).
$$

Assume $|\mathcal B_p|\le T^A$ and $\sum_{k\le\exp(\sqrt L)}v(k)\le B$ for fixed $A,B$. We show that with probability tending to one **some** $1\le k\le\exp(\sqrt L)$ satisfies $\tau(n+k)>CF_g(k)$. Any fixed number of initial shifts can be excluded.

Choose $0<\xi<\min(1/4,\eta/10)$ and $0<\epsilon<1/20$. We use precisely these two inputs.

1. [Capped counts, Lemma 3](paper.tex#L549-L591). At scale $R$, use a subset of primes up to $R^\delta$ and bands $(R^{\delta 2^{-j-1}},R^{\delta 2^{-j}}]$ for $j\ge0$. Cap the hits in band $j$ at $d_j=2\lceil D_\epsilon(j+1)/2\rceil$. For the indicator $F$ of a prescribed exact total **and** all caps, the polynomials $U,\Delta$ are nonnegative on binary inputs and satisfy

$$
U-\Delta\le F\le U,\qquad U+\Delta\le6^t
$$

for $t$ hits. Each absolute coefficient sum is at most $R^\xi$. Under independent hits of probabilities $1/p$, write $p_F=\mathbb E F$. Then $p_F\le\mathbb E U\le(1+\epsilon)p_F$ and $\mathbb E\Delta\le\epsilon p_F$.

2. [Transfer, Lemma 4](paper.tex#L593-L609), also [proved separately](COMPARISON-h2bhyp.md#a-standalone-transfer-lemma). At one or two distinct shifts take one small and one large polynomial per shift, each either upper or correction. Use small scale $R\le\exp(\sqrt L)$ and large scale $R=X$. The large primes must be non-omitted, exceed $Y$ and avoid the tested bad residues. In the expectation of the product we may replace all large hits by independent hits of means $1/p$, independent also of $n$, at uniform absolute cost $o(T^{-100})$. This includes independent replacements at distinct shifts using the same prime. All small hits keep their actual dependence.

Choose $D_\epsilon$ large enough for Lemma 3 and both cap estimates below, then choose $0<\delta<1$ sufficiently small for that lemma. The band means in the cap estimates have an absolute bound by Mertens' estimate for $\sum_{p\le x}1/p$, since the lower endpoint is the square root of the upper one. This includes bands meeting 2. For a count of independent hits, or of independent draws landing in a given band, with mean at most $b$, its probability of reaching $d_j$ is at most $b^{d_j}/d_j!$ by the expected number of $d_j$-subsets of successes. Taking $D_\epsilon$ large makes the sum over all bands less than $1/4$ for either fixed bound $b$ below.

**Why the capped polynomials exist.** For each admissible set of $r$ prescribed hits, factor out their hit monomial. On the remaining primes of band $j$ let $t_j$ count hits, $I_j=\mathbf1_{t_j=0}$, $U_j=\sum_{i=0}^{d_j}(-1)^i\binom{t_j}i$ and $D_j=\binom{t_j}{d_j}$. Even truncation gives $0\le I_j\le U_j$ and $U_j-I_j\le D_j$. Use $\prod U_j$ and $\sum_jD_j\prod_{i\ne j}U_i$ for the upper and correction factors. Telescoping and summing the mutually exclusive exact prescriptions gives the sandwich [as in the paper](paper.tex#L261-L272).

If $b$ bounds every band's reciprocal sum, independence gives $P_j=\mathbb E I_j\ge e^{-2b}$ and $\mathbb E D_j/P_j\le\rho_j=e^{2b}b^{d_j}/d_j!$. Take $D_\epsilon$ so $s=\sum_j\rho_j\le\epsilon/2$. Relative to the exact probability, the upper and correction expectations are at most $e^s$ and $se^s$ respectively, giving both claimed bounds.

A support of $i$ primes has at most $(1+i)2^i$ contributions in total, by choosing the prescription and possibly one correction band. Summing over subsets of $t$ hits gives $(1+2t/3)3^t\le6^t$. Each squarefree support product $m$ is at most $P=R^{2\delta\sum_jd_j2^{-j}}$, with at most $4^i\le m^2$ contributions. The absolute coefficient sum is at most $P^3\le R^\xi$ on taking $\delta$ small enough.

## 1. Enough blocks and the small-prime estimate

As in [lines 663–702](paper.tex#L663-L702), use blocks $K\le k<2K$ with $K=2^j$, $M=\log K$, $G=g(2K)\le M$, $2K\le\exp(\sqrt L)$. Select whole blocks with

$$
S=\sum_K\frac1{MG}\longrightarrow\infty,\qquad S\le\min_K M,\qquad \min_K M\longrightarrow\infty .
$$

Indeed shifting the divergent series by one index preserves divergence, and blocks with $G>M$ cost at most $\sum_j(j\log2)^{-2}$. Start at $M\ge2b$ and stop when the sum first exceeds $b$. For each fixed large integer $b$ the sum is below $2b$ and the collection fits for all sufficiently large $X$. Increase $b$ sufficiently slowly.

For $0\le r\le 10\log M$ integral, let $F_{kr}$ indicate exactly $r$ hits $p\mid n+k$ among $p\le K^\delta$ with the caps at scale $K$. Write $p_{Kr}$ for its independent probability, and $U_{kr},\Delta_{kr}$ for its polynomials. Uniformly in the selected blocks,

$$
\sum_r a^r p_{Kr}\asymp M^{a-1}. \tag{1}
$$

In fact, tilting every configuration by $a$ per hit gives independent probabilities $a/(p+a-1)$ and normalizing factor $\prod_{p\le K^\delta}(1+(a-1)/p)\asymp_\delta M^{a-1}$ by Mertens. Band means are bounded by $a$ times their reciprocal sums. Cap failures cost under $1/4$ in this tilted law. The total mean is $a\log M+O_\delta(1)$, so exceeding $10\log M$ costs under $1/4$ by Markov. At least half the tilted mass remains.

For each fixed $n$, the average over the **entire** block of either small polynomial differs from its independent expectation by at most $K^{-1+\xi}$. The same polynomial is used throughout the block. Each monomial with prime product $d$ counts one class $k\equiv-n\bmod d$, hence $K/d$ up to an error of one. Apply the coefficient bound. No equidistribution assumption on $w$ is required.

## 2. Which primes can be transferred

Fix a large constant $A_0$ to be chosen in §4. Set $W=S/A_0$ and define

$$
d_{Kr}=\frac{a^r}{K M^a G},\qquad u_{Kr}=d_{Kr}/W.
$$

Retain the pair $(k,r)$ precisely when $v(k)<u_{Kr}$. Use the non-omitted primes in $(X^{u_{Kr}},X^\delta]$ with caps at scale $X$. For each fixed $A_0\ge1$, eventually $1\le W\le M$ in every block. Uniformly,

$$
\log(1/u_{Kr})=M+a\log M+\log G+\log W-r/e=M+O(\log M).
$$

Thus $u_{Kr}<\delta$ eventually. Also $M\le\sqrt L$ gives $\log(1/u_{Kr})<L/3$, so $u_{Kr}>T^{-1/3}$ and $X^{u_{Kr}}>Y$. The small primes are below $Y$. If a tested prime had $-k\bmod p\in\mathcal B_p$, the definition of the maximum would give

$$
v(k)\ge\log p/T>u_{Kr},
$$

contrary to retention. This verifies [lines 704–716](paper.tex#L704-L716) for every application of transfer, including when two intervals of tested primes overlap.

Prescribe the large-hit total from [lines 717–724](paper.tex#L717-L724),

$$
h=\left\lfloor e\log(2K)+(ea-1/2)\log\log(4K)+e\log G+\log_2 C-r\right\rfloor+1.
$$

It is positive for large $M$. Write $F^+_{kr}$ for this capped event and use superscript $+$ for its polynomials. On simultaneous success there are at least $r+h$ distinct prime divisors. The floor plus one makes $r+h$ strictly larger than $\log_2(CF_g(k))$, using $k<2K$ and $g(k)\le G$. Hence $\tau(n+k)\ge 2^{r+h}>CF_g(k)$.

## 3. Large-event probability, including caps

Define $q_{Kr}$ to be the independent probability of the large event, even for discarded pairs. This only uses a reference distribution. We apply transfer solely to retained pairs. We claim, as in [lines 726–754](paper.tex#L726-L754), that

$$
             q_{Kr}\asymp d_{Kr} W^{e-1}. \tag{2}
$$

Let $\mu=\sum_p1/p$ over this large interval with omissions. By Mertens it is $\log(\delta/u_{Kr})+O(1)$, since the total omitted reciprocal mass is bounded. Thus

$$
\begin{aligned}
\mu-M &= a\log M+\log G+\log W-r/e+O(1),\\
h-eM &= (ea-1/2)\log M+e\log G-r+O(1).
\end{aligned}
$$

Both increments are $O(\log M)$ and $h/\mu\to e$ uniformly.

Set $P_0=\prod_p(1-1/p)$ and $H=\sum_p1/(p-1)$. Draw $h$ primes independently with probabilities $1/((p-1)H)$. Direct expansion gives the exact identity

$$
q_{Kr}=P_0\,\frac{H^h}{h!}\,
\Pr(\text{draws all distinct and obeying every cap}).
$$

Each admissible unordered set contributes $h!$ orderings. Since $p>Y$, we have $\log P_0=-\mu+O(1/Y)$ and $H=\mu+O(1/Y)$ by summing $O(p^{-2})$. The probability of a repetition is $O(h^2/(YH))=o(1)$ by the largest draw probability. The expected number drawn from any band is at most $(h/H)\sum_{\rm band}1/(p-1)$, uniformly bounded since eventually $h/H\le4$. The cap failures therefore cost under $1/4$. The probability factor is at least $1/2$ eventually. As $h\log(H/\mu)=o(1)$, this proves $q_{Kr}\asymp e^{-\mu}\mu^h/h!$.

For $f(h,\mu)=-\mu+h\log\mu-h\log h+h$, the value at $(eM,M)$ is $-M$, its two derivatives there are $-1,e-1$, and its second derivatives along the segment to $(h,\mu)$ are $O(1/M)$. Stirling's formula consequently gives

$$
\begin{aligned}
\log q_{Kr}
&=-M-(h-eM)+(e-1)(\mu-M)-\tfrac12\log M+O(1)\\
&=-M-a\log M-\log G+r/e+(e-1)\log W+O(1).
\end{aligned}
$$

The Taylor remainder is $O((\log M)^2/M)$. In the second line the $\log M$ coefficient is $-(ea-1/2)+(e-1)a-1/2=-a$ and the $r$ coefficient is $1-(e-1)/e=1/e$. This proves (2). The comparison constants may depend on the fixed family bounds, $C$ and $\delta$, but are independent of $A_0$ once $X$ is sufficiently large in terms of it. Indeed $1\le W\le M$ was the only bound on $W$ used.

## 4. Paying for the discarded pairs

Use all selected blocks and levels, before testing retention. As in [lines 756–774](paper.tex#L756-L774), (1) and (2) give

$$
\Lambda_K=K\sum_r p_{Kr}q_{Kr}\asymp\frac{W^{e-1}}{MG},
\qquad
\Lambda=\sum_K\Lambda_K\asymp S W^{e-1}\longrightarrow\infty. \tag{3}
$$

Write $\sum_{\rm all}$ for all $(k,r)$ and $\sum_R$ for the retained pairs. In a sum involving $(k,r)$ abbreviate $q=q_{Kr}, U=U_{kr},\Delta=\Delta_{kr},F=F_{kr}$. Pointwise in $n$,

$$
(1-\epsilon)\Lambda\le\sum_{\rm all}qU\le(1+2\epsilon)\Lambda,
\qquad \sum_{\rm all}q\Delta\le2\epsilon\Lambda. \tag{4}
$$

Indeed the error from the block average in §1 is at most $K^\xi\sum_r q_{Kr}$ in block $K$. Dividing by $\Lambda_K$ bounds the ratio by

$$
  O\left(K^{-1+\xi}M^{1-a}\sum_{r\le10\log M}a^r\right)
     =O(K^{-1+\xi}M^{1-a+10/e})=o(1).
$$

Take it at most $\epsilon$ uniformly and use the independent bounds from Lemma 3. The lower estimate for $F$ from (4) is $(1-3\epsilon)\Lambda$.

For a discarded pair $d_{Kr}\le Wv(k)$. Distinct levels at the same $k$ require different exact numbers of small hits, and the dyadic blocks are disjoint. Thus $\sum_r F_{kr}\le1$ pointwise. By (2) and (3),

$$
\sum_{\rm discarded} qF\ \ll\ W^e\sum_k v(k)\ \ll B W^e,
\qquad
\frac{\sum_{\rm discarded} qF}{\Lambda}\ll B/A_0 .
$$

Choose $A_0$ large enough after $\epsilon,\delta$ to make this last bound at most $\epsilon$, then take $X$ sufficiently large. It follows that

$$
                  \sum_R qU\ge\sum_R qF\ge(1-4\epsilon)\Lambda. \tag{5}
$$

This is the reason for charging discards to the **exact** events in [lines 775–785](paper.tex#L775-L785). Several upper polynomials at the same shift could be nonzero.

## 5. The first and second moments

Let $N_*=\sum_R FF^+$. There are at most $\exp(\sqrt L)(1+10\log(\sqrt L))=T^{o(1)}$ pairs. Even after squaring this bound and using a fixed number of terms per pair of pairs, all uniform transfer errors total $o(1)$.

For the first moment use

$$
FF^+\ge UU^+-\Delta U^+-U\Delta^+.
$$

Indeed $UU^+-FF^+=(U-F)U^++F(U^+-F^+)$. Apply the one-index transfer to the three products separately. Each large expectation now factors from the small polynomial. The two negative terms use upper bounds, while the positive term uses $\mathbb E U^+\ge q$. By (4)–(5),

$$
\begin{aligned}
\mathbb E_w N_* &\ge
 (1-\epsilon)\mathbb E_w\sum_R qU
 -(1+\epsilon)\mathbb E_w\sum_R q\Delta-o(1)\\
 &\ge(1-7\epsilon)\Lambda-o(1).
\end{aligned}
$$

The single upper product also gives $\mathbb E_w N_*\le(1+\epsilon)(1+2\epsilon)\Lambda+o(1)$.

In $\mathbb E_w[N_*(N_*-1)]$, distinct retained pairs at the same $k$ give zero **before** majorization by polynomials, by exact small-hit counts. For each remaining ordered pair use $UU^+U'(U^+)'$ and transfer at the two distinct shifts. Only now enlarge the nonnegative sum to include all pairs. The small factors need no independence, since (4) holds for each $n$. We get

$$
\begin{aligned}
\mathbb E_w[N_*(N_*-1)]
 &\le(1+\epsilon)^2\mathbb E_w\left[\left(\sum_{\rm all}qU\right)^2\right]+o(1)\\
 &\le(1+\epsilon)^2(1+2\epsilon)^2\Lambda^2+o(1).
\end{aligned}
$$

The diagonal $\mathbb E_w N_*=O(\Lambda)$ is negligible compared with $\Lambda^2$. By Cauchy–Schwarz, $\Pr_w(N_*>0)\ge(\mathbb E_wN_*)^2/\mathbb E_w[N_*^2]$. Thus for fixed $\epsilon$,

$$
\limsup_{X\to\infty}\Pr_w(N_*=0)
\le 1-\frac{(1-7\epsilon)^2}{(1+\epsilon)^2(1+2\epsilon)^2}.
$$

Every success violates the proposed bound, and the smallest selected shift tends to infinity. Taking $\epsilon\downarrow0$ proves the assertion even with any fixed initial segment removed. For $n-k$, use the corresponding budget with $+k\bmod p$ throughout. All selected shifts are $o(X)$, so the tested arguments are positive. Counting a class in $k$ and distinguishing two shifts at a large prime work with either sign.

This written derivation of [lines 787–816](paper.tex#L787-L816) and their prerequisites was prepared by OpenAI Codex for Javi Lopez. The probability limits here are analytic arguments beyond the finite Brun checks in the repository.

## Finite checks

Run `python3 -IB check826.py` from the repository root with Python 3.10 or later. It checks 24 capped draws, 2,480 shift averages, 5,568 charges, 4,096 moment calculations and 58 algebra cases. The tests illustrate the identities in finite models. They do not prove the transfer or the limiting estimates.
