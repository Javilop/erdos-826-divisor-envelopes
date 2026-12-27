# Comparing the counts and checking the weighted converse

**Supplement of 27 December 2026** · [A standalone transfer lemma](#a-standalone-transfer-lemma)

Guide to [Erdős #826, h2bhyp](https://erdosproblemaday.com/submission/h2bhyp) at [948193a8](https://github.com/Javilop/erdos-826-divisor-envelopes/tree/948193a827eccfaab026714fb2b1264edc5f784d). The original linear question remains open in this work.

## Same shifts, interval and variables

Write $T=\log X$, $L=\log T$, $\gamma_0=e\log 2$ and $I(u)=u\log u-u+1$. The table counts $n\in[X,2X]$ satisfying $\tau(n+h)\le C F(k)$ for **both signs**, $k=|h|\ge1$, whenever $n+h\ge1$. The last column gives the loss $E$ in a lower bound $X\exp(-cE)$, up to constants. The constants $C,c$ and the threshold for $X$ may depend on the fixed parameters. They can differ between rows.

| Statement | Envelope $F(k)$ | Loss $E$ |
| --- | --- | --- |
| [Choi with ChatGPT, (1.1)–(1.2), p. 2](https://zenodo.org/api/records/24666870/files/Polynomial_Divisor_Envelopes_Consolidated.pdf/content#page=2) | $k^\gamma$, fixed $\gamma>\gamma_0$ | $T^r$ for each fixed $\rho<r<1$ |
| [Theorem 2](paper.tex#L104-L120) | $k^\gamma$, same range | $T^\rho L^{-\rho/(2(z-1))}$ |
| [Hong, Theorem 8, p. 12](https://hexagonmath.org/pdf/2612.05319v1#page=12) and [Corollary 12, p. 16](https://hexagonmath.org/pdf/2612.05319v1#page=16) | $k^{\gamma_0}\log(2k)^{A_\delta}$ | $T/L^2$ |
| [Theorem 1](paper.tex#L58-L100) | $k^{\gamma_0}\log(2k)^B g(k)^{\gamma_0}$ | $T/L^2$ |

**Choi's threshold.** In [the consolidated preprint](https://zenodo.org/records/24666870), $x,L,\Lambda,Q$ are our $X,T,L,I$. Write $t=\gamma/\log 2>e$. Rename Choi's variable $\rho$ in (1.2) to $r$. The conditions read $tr>1$ and $I(tr)>r$, with $r<1$. On $1/t<r<1$ the derivative of $I(tr)/r$ is $(tr-1)/r^2>0$. The endpoint values are 0 and $I(t)>1$. There is exactly one crossing $\rho$, Choi's $\rho_*(\gamma)$. It lies below $e/t$ because $I(e)=1>e/t$. Consequently

$$
z=t\rho\in(1,e),\qquad \rho=I(z),\qquad \gamma=z\log 2/\rho.
$$

These are precisely the parameters of Theorem 2. For every fixed permitted $r$, the ratio of the loss in Theorem 2 to $T^r$ is $T^{\rho-r}L^{-\rho/(2(z-1))}\to0$. One cannot substitute an $X$-dependent $r\downarrow\rho$ into Choi's fixed-parameter estimate. For instance at $\gamma=2$ the crossing is about $0.91055$, $z$ about $2.62729$, and the saving in the power of $L$ about $0.27977$. These decimals play no role in the proof.

**The endpoint is Hong's.** Hong's variables $B,L$ are our $T,L$. His interval can be any interval of at least $X^\delta$ integers in $[X,2X)$, for fixed $0<\delta<1$. Specializing to the full interval gives the third row after adjusting constants. Theorem 1 specifies $a=\exp(1/e)$ and $B=(ea-1/2)\log2$ in the dyadic interval. It allows each fixed nondecreasing $g\ge1$ with

$$
D(g)=\sum_{j\ge1}\frac{1}{j g(2^j)}<\infty .
$$

For example $g(k)=\max(1,\log\log(10k))^{1+\epsilon}$ works for each $\epsilon>0$. The choice $g=1$ fails this series test. The next sections explain in what sense the test is sharp.

## The scales in the two lower bounds

[Lemma 1](paper.tex#L205-L247) gives survivor mass comparable to $XP/Q$ with $\log Q=O(w_0)$ and $-\log P=O(w_0)$. [Lemma 2](paper.tex#L295-L313) gives the tail bound with the factor $1/\sqrt{\log(2/v_k)}$.

- [Theorem 2](paper.tex#L497-L539) takes $s=\log_2 z$, $b=1/\rho$, $K=T^\rho L^{-\rho/(2(z-1))}$ and $w_0=100K$. Then $s\gamma=1+b(z-1)$. The contribution near $K$ costs $(T/L)^{z-1}K^{-b(z-1)}L^{z-3/2}=1$. Indeed the $T$ powers cancel and the $L$ powers sum to $-(z-1)+1/2+z-3/2=0$. Below $K$, the extra cutoff $k^{-b'}$ is summable after the tail estimate because $1<b'<b$. The other term has the geometric factor $(H/K)^{z-1}$ on dyadic blocks beginning at $H$. This absorbs any fixed log power for $H\le\sqrt K$, even when $z<3/2$. Above $K$, the exponent $1-s\gamma=-b(z-1)$ gives the same cancellation. Choosing $C$ large leaves a positive fraction of the survivors.
- [Theorem 1](paper.tex#L443-L495) instead takes $s=1/\log 2$ and $w_0=T/L^2$. The choice $u_k=\tau(k)^{s/e}/(k\log(2k)^a g(k))$ is summable by [the divisor estimate](paper.tex#L190-L203). The logarithmic exponent after substitution in Lemma 2 is $-(ea-1/2)+a(e-1)-1/2=-a$. The divisor average restores $a-1$ powers on each dyadic block, leaving $O(1/(j g(2^j)))$. The majorant $U$ has comparable mass to the survivors. Its large-prime residues can charge only the equal shift and $v(k)\le u_k$, giving the budget needed below.

## Theorem 3 in six steps

[Hypotheses and quantifiers](paper.tex#L122-L168). When $D(g)=\infty$, for fixed $C$ and **every admissible family** the probability that all the forward inequalities hold for $1\le k\le\exp(\sqrt L)$ tends to zero. A fixed initial segment may be deleted. The reverse statement uses the corresponding reverse budget. The weight $w$ is nonnegative, with positive mass $Z$. Its residue-class expansion may have signed coefficients with absolute sum at most $ZX^{-\eta}$, $\eta>0$ fixed. Among $p>Y=\exp(T^{2/3})$ up to $X$, omit a set of bounded reciprocal mass. For the other primes, at most $T^A$ residues occur at terms whose moduli involve $p$. Their set is $\mathcal B_p$. Each shift pays $v(k)$, the largest $\log p/T$ with $-k\bmod p\in\mathcal B_p$, or zero. The total of these charges over the tested shifts is bounded.

1. **Pointwise bounds before transfer.** [Lemma 3](paper.tex#L549-L591) prescribes exactly $r$ hits with caps in the dyadic prime bands. Apply the [product inequalities](paper.tex#L261-L281) after specifying the hit set. This gives $U_r-\Delta_r\le F_r\le U_r$ with both polynomials nonnegative. In independent residues the excess and correction each cost at most $\epsilon\,\mathbb E F_r$. With the band constant fixed large and then $\delta$ small, the coefficient sums are at most $R^\xi$. The pointwise bound $U_r+\Delta_r\le6^t$ for $t$ hits will control fourth moments.

2. **Transfer only the large incidences.** [Lemma 4](paper.tex#L593-L658) uses one or two distinct indices, each with a small and a large polynomial. Choose $\xi<\min(1/4,\eta/10)$. Resample large residues outside $\mathcal B_p$. Terms sharing a tested large prime vanish on such assignments. The remaining counts differ by at most one by the Chinese remainder theorem. The total error is at most $X^{4\xi-\eta}$. For the coupling to independent large hits, two shifts test distinct residues since $p>Y$. The retained residues are controlled by an independent copy of $n$ and the atom bound $X^{-\eta}$. Lines 637–657 give disagreement $O(Y^{-1/3})$ and polynomial fourth moments, hence absolute error $o(T^{-100})$. Small incidences at different shifts stay correlated.

3. **Choose many blocks and average in the shift.** [Lines 663–702](paper.tex#L663-L702) use $K=2^j$, $M=\log K$, $G=g(2K)\le M$, $2K\le\exp(\sqrt L)$. The discarded $G>M$ cost a convergent sum. Divergence allows $S=\sum 1/(MG)\to\infty$ with $S\le\min M$ and $\min M\to\infty$. Let $p_{Kr}$ be the independent capped small-hit probability for $p\le K^\delta$. Tilting by $a^r$ gives $\sum_{r\le10\log M}a^r p_{Kr}\asymp M^{a-1}$, since both truncations together cost at most half the tilted mass. For each fixed $n$, averaging a small polynomial over $K\le k<2K$ costs $O(K^{-1+\xi})$ by counting residue classes in $k$.

4. **Produce an actual violating shift.** [Lines 704–754](paper.tex#L704-L754) set $d_{Kr}=a^r/(KM^aG)$, $u_{Kr}=A_0 d_{Kr}/S$ and retain $v(k)<u_{Kr}$. The non-omitted primes in $(X^{u_{Kr}},X^\delta]$ then exceed $Y$ and avoid the charged residues. The prescribed number $h$ of large hits is the floor in line 719 **plus one**, so $2^{h+r}>CF_g(k)$. For the corresponding independent probability $q_{Kr}$, the mean is

$$
\mu=M+a\log M+\log G+\log(S/A_0)-r/e+O(1).
$$

The factorial-moment cap bound and the negligible chance of a repeated draw keep the probability within constant factors of $e^{-\mu}\mu^h/h!$. Stirling at $(h,\mu)=(eM,M)$ gives coefficients $-a,-1,1/e,e-1$ on $\log M,\log G,r,\log(S/A_0)$ respectively. The quadratic remainder is $O((\log M)^2/M)$. Thus $q_{Kr}\asymp d_{Kr}(S/A_0)^{e-1}$.

5. **Pay for discards with exact indicators.** [Lines 756–785](paper.tex#L756-L785) give $\Lambda=\sum Kp_{Kr}q_{Kr}\asymp S(S/A_0)^{e-1}\to\infty$. For fixed $k$ at most one exact small event $F_{kr}$ can occur. On discarded pairs $d_{Kr}\le Sv(k)/A_0$. Thus the discarded $q_{Kr}F_{kr}$ cost $O((S/A_0)^e\sum_k v(k))$, a fraction $O(1/A_0)$ of $\Lambda$. Choose $A_0$ large after $\epsilon,\delta$ and take $X$ sufficiently large. Disjointness is used for the indicators before passing back to their upper polynomials.

6. **Moments.** [Lines 787–816](paper.tex#L787-L816) bound the joint small and large event below by $UU^+-\Delta U^+-U\Delta^+$. Transfer yields $\mathbb E_w N_*\ge(1-O(\epsilon))\Lambda$ for the number of successes. Its factorial second moment uses only distinct shifts. Transfer before enlarging the sum to all pairs. The uniform small-polynomial bound in lines 764–772 gives at most $(1+O(\epsilon))\Lambda^2$. There are only $T^{o(1)}$ terms and the ordinary diagonal costs $O(\Lambda)$. Cauchy–Schwarz bounds the limsup of the failure probability by $O(\epsilon)$. Let $\epsilon$ decrease to zero. The smallest block tends to infinity, so deleting finitely many shifts changes nothing. Reversing the sign changes the residue tested to $+k\bmod p$.

This is a probability statement. It leaves open the existence of exceptional centres of vanishing probability. Together with the majorant in Theorem 1 it characterizes when **some** admissible family can give the desired centres probability bounded away from zero.

## Checking the examples in §7

[Lines 827–870](paper.tex#L827-L870) give a sufficient test for the displayed products of squared divisor sums. Write $J_*$ for the number of shifts, $w_*$ for the small-prime cutoff, $W_0$ for the progression modulus and $D_*=\prod_i R_i^2$ for the product of squared support bounds. The needed inequalities are $J_*=o(w_*)$, $J_* L=o(T)$ and $W_0D_*\le X^{1-\sigma}$ for some fixed $\sigma>0$.

| Source | $J_*$ and $w_*$ | $W_0$ and $D_*$ |
| --- | --- | --- |
| [Lau v3, Lemma 6.1, p. 15](https://arxiv.org/pdf/2604.15042v3#page=15) | $J_*\le T^{1/1000}$, $w_*=0.15T$ | $W_0=X^{0.6+o(1)}$, $D_*\le X^{0.03}$ |
| [Choi, §§3.1–3.3, pp. 5–6](https://zenodo.org/api/records/24666870/files/Polynomial_Divisor_Envelopes_Consolidated.pdf/content#page=5) | $J_*\le2T^\alpha$, $w_*=T^r$, fixed $0<\alpha<r<1$ | $W_0=X^{o(1)}$, $D_*\le X^{0.01}$ |

Only the shifts through $K$ enter Lau's squared product. The fourth powers in $W$ give $4(0.15)=0.6$ in the exponent by the prime number theorem. The exponent in $D_*$ is at most $2\sum_{k\ge1} k^{-50}/(100(A+1))<0.03$ for $A\ge1$. Choi gives the support bound in (3.6), the square in (3.7), and allows a fixed factor in $W$. In both constructions the Möbius factor enforces squarefree support and the cutoff has value one at zero and absolute value at most one on nonnegative arguments. Thus the absolute coefficient sum is at most $D_*$. The event that every relevant prime above $w_*$ misses all shifts has probability at least $\exp(-O(J_*L))$ under independent residues, and every inner sum is one there. This yields $Z\ge (X/W_0)X^{-o(1)}$ after the $O(D_*)$ counting error. The large-prime budget follows from $\sum_i\log R_i\le T/2$ by lines 827–843.

[Lau's Corollary 1.2](https://arxiv.org/pdf/2604.15042v3#page=3) gives an unspecified polynomial exponent for forward shifts $k\ge2$. The [earlier Choi note](https://zenodo.org/records/24650835) concerns scarcity under ordinary counting. The comparison table uses the later consolidated preprint.

## Verification scope

[Brun.lean](formal/Brun.lean) covers the finite product and factorial-moment inequalities. [The checks](checks/test.py) give finite illustrations of the capped polynomials, valuation and congruence steps, and resampling. The transfer estimates, parameter limits and final conclusions are written arguments. The source references above identify statements and parameter choices, without assuming independent verification of the full proofs in the cited papers.

## A standalone transfer lemma

This is the step used at [lines 593–658](paper.tex#L593-L658). All logarithms
are natural. Put $T=\log X$, $L=\log T$ and $Y=\exp(T^{2/3})$. Fix
$\eta>0$, $A\ge0$ and $0<\xi<\min(1/4,\eta/10)$. We let $X$ tend to
infinity.

**Law.** On the integers in $[X,2X]$ let

$$
 w(n)=\sum_\alpha c_\alpha\,\mathbf 1_{n\equiv v_\alpha\bmod D_\alpha}
 \ \ge 0,\qquad
 Z=\sum_n w(n)>0,\qquad
 \sum_\alpha |c_\alpha|\le Z X^{-\eta}.
$$

The expansion is finite, $D_\alpha$ are positive integers and the
coefficients can have either sign. Draw $n$ with probabilities $w(n)/Z$.
For each large prime used below put
$B_p=\{v_\alpha\bmod p:p\mid D_\alpha,\ c_\alpha\ne0\}$ and assume
$|B_p|\le T^A$.

**Tests.** Use $s=1$ or $2$ distinct positive shifts $k_i\le\exp(\sqrt L)$.
At shift $i$ form two polynomials $P_i,Q_i$ of the indicators of
$p\mid n+k_i$. The following properties suffice.

* The small polynomial $P_i$ uses primes at most $\exp(\sqrt L)$ and
  has sum of absolute coefficients at most $\exp(\xi\sqrt L)$.
* The large polynomial $Q_i$ uses any subset of $Y<p\le X$ with
  $-k_i\bmod p\notin B_p$. Its sum of absolute coefficients is at most
  $X^\xi$. On each binary input with $t$ hits, $|Q_i|\le6^t$.

**Conclusion.** Replace every large indicator by an independent
Bernoulli variable of mean $1/p$, independent also of $n$. In particular
the replacements at two shifts of the same prime are independent.
Keep the small indicators unchanged. The change in the expectation of
$\prod_{i=1}^s P_i Q_i$ is bounded in absolute value by

$$
 X^{4\xi-\eta} + T^{O(1)}Y^{-1/6}=o(T^{-100})
$$

uniformly over these choices. Neither the shift budget $\sum_k v(k)$
nor a bound on the reciprocal sum of the omitted primes is used in
this lemma.

**Proof, first change of law.** Given $n$, at each large prime retain
its residue if it is in $B_p$. Otherwise draw a residue uniformly
from the complement. Make the draws independently conditional on $n$.
Call the resulting indicators the middle model. At a single prime
they still come from a single residue.

Expand the product. A monomial requests only positive hits. Reduce
repeated indicators by idempotence. Two distinct requests at one
large prime are incompatible both in the original and the middle
model, since the shifts differ by less than that prime. For compatible
requests, fix the small conditions and vary the specified large
residues over the complements of their $B_p$. Each summand of $w$
whose modulus meets a requested large prime contributes zero for
every assignment. For each other summand, first merge its congruence
with all small conditions, if consistent. The Chinese remainder
theorem then gives one progression of the same modulus for every
assignment, with counts differing by at most one in the interval.
The normalized masses thus differ by at most $X^{-\eta}$. The middle
probability is their average, since requesting an allowed residue
requires starting outside $B_p$ at every requested prime. The absolute
coefficient sum of the product is at most
$\exp(s\xi\sqrt L)X^{s\xi}\le X^{4\xi}$. This proves the first term.

**Second change of law.** Independently at each prime, conditional on
$n$, couple the middle vector maximally to the desired product law.
The product marginal is constant in $n$. On a redraw, each tested hit
has probability $1/(p-|B_p|)$ and two cannot coincide. Comparing
the probabilities of zero, one and two hits gives a mismatch probability
$O((1+|B_p|)/p^2)$, since $|B_p|<p/2$ for large $X$. On retention,
all tested indicators vanish and the cost is at most $2/p$.

For an independent copy $n'$ set $c_p=\Pr(n\equiv n'\bmod p)$.
Cauchy–Schwarz on the residues gives
$\Pr(n\bmod p\in B_p)\le\sqrt{|B_p|c_p}$. Applying it again over
the used primes gives

$$
 \sum_p\frac{\Pr(n\bmod p\in B_p)}p
 \le \left(\sum_p\frac{|B_p|}p\right)^{1/2}
      \left(\sum_p\frac{c_p}p\right)^{1/2}
 \ll (T^A L)^{1/2}(T/Y+L X^{-\eta})^{1/2}.
$$

Indeed $n\ne n'$ gives $O(T)$ possible prime divisors of the
difference, each larger than $Y$ among those tested. The diagonal has
probability at most the largest atom, at most $X^{-\eta}$.
Use $\sum_{p\le X}1/p=O(L)$. The redraw cost sums to
$O((1+T^A)/Y)$ by summing over integers. A union bound now gives
probability $O(Y^{-1/3})$ for any mismatch.

In either model after the first change, conditional on $n$, at each
fixed shift the large hits are independent across primes and each has
probability at most $2/p$. Thus

$$
 \mathbb E(|Q_i|^4\mid n)
 \le\prod_{p\le X}\left(1+2(6^4-1)/p\right)=T^{O(1)} .
$$

Since $s\le2$, Cauchy–Schwarz bounds the second moment of the product
of the large polynomials by $T^{O(1)}$ without requiring independence
between shifts. Each small polynomial is bounded by $T^{O(1)}$.
Applying Cauchy–Schwarz on the mismatch event proves the second term.
Finally $4\xi-\eta<0$, and $Y$ dominates every power of $T$.

**Application.** The law and bad sets are those of
[lines 124–147](paper.tex#L124-L147). The
[capped polynomials](paper.tex#L549-L591) supply exactly the two norm
bounds above for either $U_r$ or $\Delta_r$, at the small scale
$R\le\exp(\sqrt L)$ and the large scale $R=X$.
[Lines 704–716](paper.tex#L704-L716) explain why each retained test
avoids $B_p$. No estimate on the final second-moment sum in Theorem 3
is assumed here. This is a written author-side derivation prepared by
OpenAI Codex for Javi Lopez.
