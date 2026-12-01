# Unconditional density one for the Cloitre LCM recurrence

Let \(x_1=1\), \(x_n=2x_{n-1}+\operatorname{lcm}(x_{n-1},n)\), and set \(c_n=n/\gcd(n,x_{n-1})=a(n-1)\) for \(n\ge2\), using the indexing of OEIS A135508. For every fixed \(A>0\),
\[
 \#\{2\le n\le X:c_n\text{ is composite}\}
 \ll_A X/(\log X)^A.
\]
The same bound holds for the number of primes \(q\le X\) with \(q-2\) composite for which McEachen’s equality \(a(q-1)=q\) fails. In particular the terms equal to 1 or a prime have natural density one. This proves the conclusion of Cloitre's conditional Theorem 6.16 without assuming his prime-index detection hypothesis. Whether **every** term is 1 or prime, and whether **every** eligible prime satisfies McEachen's equality, remain open. [Cloitre, §§6.4–6.6](https://arxiv.org/html/2510.18891) · [Earlier unconditional prime-index lemmas](https://github.com/alchemist2014/a135508-mceachen-lean)

A separate prime-power calculation covers every increment through normalized index \(10^{18}\). It also gives the complete occurrence list in the infinite sequence for each prime label up to 100,000. [Finite ranges](A135508Billion.md) · [Prime occurrences](A135508PrimeOccurrences.md)

Bombieri–Vinogradov alone gives the intermediate composite count \(O(X(\log\log X/\log X)^2)\). The sharper bound uses Baker and Harman's lower estimate in a fixed residue class beyond square-root moduli. It also determines when almost every prime first enters the cumulative product, up to any fixed power of its logarithm times that prime.

There are two further consequences for prime indices.

* Among primes \(q\le X\) with \(q-2\) composite, at most \(O(X\log\log X/(\log X)^3)\) can fail McEachen's equality \(a(q-1)=q\).
* Uniformly for integers \(1\le C\le\log X\), all but \(O(CX/(\log X)^2)\) of the primes \(X\le q<2X\) have \(q\nmid x_{Cq}\) and \(a(kq-1)=q\) simultaneously for every \(1\le k\le C\). Thus any prescribed \(C(q)=o(\log q)\) repetitions occur for relative density one of the primes, also inside every fixed reduced arithmetic progression. The first repetition alone was already known for a set of primes of relative density one. [Earlier density observation](https://github.com/alchemist2014/a135508-mceachen-lean#what-is-proved-here-unconditionally) · [Earlier progression results](A135508PrimeRepetitions.md)

## Which small primes are already in the product?

Work on \(X\le n<2X\) for large \(X\). The recurrence gives \(x_n=x_{n-1}(2+c_n)\), so divisibility persists. At every prime \(r\equiv2\pmod3\), apart from 5, we have \(c_r=r\). Indeed, for a prime \(r\ge 11\) to occur in an earlier multiplier \(2+c_j\) with \(j\le r-1\), that multiplier must equal \(r\), as \(c_j\le j\). Then \(r-2\mid j\), forcing \(j=r-2\), and \(\gcd(r-2,x_{r-3})=1\). This is impossible when \(3\mid r-2\), since \(3\mid x_4=60\). Thus each such \(r\) contributes the entire factor \(r+2\) to \(x_r\). The same argument with \(5\mid x_4\) gives \(c_r=r\) for every sufficiently large prime \(r\equiv2\pmod5\). [Lean source for the recurrence and transfer lemmas](LcmPrimeRepetitions.lean)

Choose \(Y=\sqrt X/(\log X)^B\), where \(B\) is a sufficiently large absolute constant. For every prime \(5\le p\le Y\), count primes \(r\in[X/4,X/2]\) satisfying
\[
 r\equiv2\pmod3,\qquad r\equiv-2\pmod p.
\]
These conditions give one reduced residue class modulo \(3p\). Every such prime contributes another factor of \(p\) to \(x_{\lfloor X/2\rfloor}\). Call \(p\) bad when the count is less than \(4\log_2(2X)\). The expected main term is \((\operatorname{Li}(X/2)-\operatorname{Li}(X/4))/\varphi(3p)\gg X/(p\log X)\), which uniformly exceeds twice this cutoff for large \(X\). Bombieri–Vinogradov for prime counts, applied at both endpoints and summed over the distinct moduli \(3p\le3Y\), bounds the sum of absolute errors by \(O(X/(\log X)^{10})\) after choosing \(B\). Each bad prime contributes an error \(\gg X/(p\log X)\). Hence
\[
 \sum_{p\ \mathrm{bad}}\frac1p\ll (\log X)^{-9}.
\]
In particular no prime at most \(\log X\) is bad for large \(X\). This is an average over moduli; no uniform individual lower bound on primes in progressions of modulus near \(\sqrt X\) is required. [Bombieri–Vinogradov, prime-counting form in Cloitre, Theorem 2.3](https://arxiv.org/html/2510.18891) · [Proof of the distribution theorem](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/)

The primes \(r\equiv7\pmod{15}\) in the same interval contribute a factor of 3 each, by the result modulo 5. The prime number theorem for this fixed progression supplies more than \(4\log_2(2X)\) of them. For the factor 2, induction gives \(2^j\mid x_{2^j}\). At the next power of two, either the required power already divides the preceding product, or its valuation is exactly one short. In the latter case the normalized increment is 2 and the multiplier is 4. Thus \(v_2(x_{\lfloor X/2\rfloor})\ge\lfloor\log_2(X/2)\rfloor\). The finite implication from distinct contributing primes to divisibility by their prime power is also checked in Lean. [Companion-prime lemmas](LcmCompanionPrimes.lean)

## Counting composite increments

Remove integers in the dyadic interval divisible by any bad prime. There are \(O(X/(\log X)^9)\), since each \(p\le Y<X\) has at most \(2X/p\) multiples up to \(2X\). Also remove multiples of \(2^{1+\lfloor\log_2(X/2)\rfloor}\), which costs \(O(1)\). For any remaining \(n\), the preceding product already contains every prime power dividing \(n\) with prime base at most \(Y\). Consequently all prime factors of \(c_n\) exceed \(Y\).

If \(c_n\) is composite, then either \(p^2\mid n\) for some \(p>Y\), or \(pu\mid n\) for two distinct primes in \((Y,2X/Y]\). The squares cost \(O(X/Y)\). For the pairs an upper bound is
\[
 2X\left(\sum_{Y<p\le2X/Y}\frac1p\right)^2
 \ll X\left(\frac{\log\log X}{\log X}\right)^2 .
\]
The interval covers \(O(\log\log X)\) dyadic prime ranges, each contributing \(O(1/\log X)\) by Chebyshev's bound. Summing dyadically gives the first assertion. The same argument applies after translating the index from \(c_n\) to \(a(n-1)\).

## Prime indices and repeated values

We use the following upper-bound sieve estimate. For \(T\) large and a positive integer \(t\), the number of primes \(q\in[T,2T]\) for which \(tq\pm2\) has no prime divisor at most \(T^{1/50}\) is
\[
 \ll \frac{t}{\varphi(t)}\frac{T}{(\log T)^2},
\]
uniformly in \(t\). For even \(t\) the candidate count is zero because \(tq\pm2\) is even. For odd \(t\), sieve the integers \(q\) against the classes \(q=0\) and \(tq=\mp2\) modulo each prime \(p\le z=T^{1/50}\). There are \(\nu_p=2\) forbidden classes except at \(p\mid 2t\), where there is one. The arithmetic large sieve with denominator cutoff \(\sqrt T\) gives \(O(T/J)\), where \(J\) sums the squarefree divisor weights \(\prod_{p\mid d}\nu_p/(p-\nu_p)\) over \(d\le\sqrt T\) supported on these primes. At least half the full Euler product lies in that range for large \(T\): under its normalized weights, the mean of \(\log d\) is \(\sum_{p\le z}\nu_p\log(p)/p\le (2+o(1))\log z\), so Markov's inequality applies. The reciprocal Euler product is at most \(\prod_{p\le z}(1-1/p)^2\prod_{p\mid2t}p/(p-1)\ll(t/\varphi(t))/(\log T)^2\) by Mertens' estimates. [Arithmetic large sieve, Theorem 45](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

If \(q-2\) is composite and \(c_q\ne q\), the earlier entry argument forces \(q-2\) coprime to \(x_{q-3}\). At most \(O(X/(\log X)^9)\) candidate primes have a bad prime dividing \(q-2\), by counting the class 2 modulo each bad prime. Otherwise every factor of \(q-2\) exceeds \(Y\). Since \(Y^3>2X\), we must have \(q-2=pu\) with primes \(Y<p\le u\) and \(p\le\sqrt{2X}\). For each possible \(p\), the two numbers \(u,pu+2\) must both be prime. Apply the sieve bound with \(t=p\) on a bounded number of intervals of scale \(X/p\). This gives \(O(X/(p(\log X)^2))\) possibilities. Summing over \(p\) using the preceding reciprocal-prime estimate proves the claimed \(O(X\log\log X/(\log X)^3)\) bound, also after dyadic summation.

Finally suppose a prime \(X\le q<2X\) divides \(x_{Cq}\). Some multiplier equals \(tq\) with \(1\le t\le C+1\). If its index is \(j\), then \(c_j=tq-2\), \(j=g(tq-2)\), and \(g=\gcd(j,x_{j-1})\le2C\). Also \(j\ge q-2\), so the small-prime supply above precedes this index. No good odd prime \(p\le Y\), nor 3 or 2, can divide \(tq-2\). Otherwise \(v_p(j)>v_p(x_{j-1})\), making \(g\) divisible by the entire \(p\)-power in \(x_{j-1}\), which exceeds \(2C\).

For fixed \(t\), the primes with a bad divisor of \(tq-2\) cost \(O(X/(\log X)^9)\) by counting one residue class per bad prime coprime to \(t\); a bad prime dividing \(t\) cannot divide \(tq-2\). All other candidates have \(tq-2\) free of primes through \(X^{1/50}<Y\), so the sieve bound applies. Summing it over \(t\le C+1\) costs \(O(CX/(\log X)^2)\), since \(\sum_{t\le C+1}t/\varphi(t)\ll C\) by the divisor expansion \(t/\varphi(t)=\sum_{d\mid t}\mu^2(d)/\varphi(d)\) and a convergent Euler product.

Every \(k\le C\le\log X\) already divides \(x_{\lfloor X/2\rfloor}\), by the same prime-power supply and the absence of bad primes this small. If \(q\nmid x_{Cq}\), it follows that \(\gcd(kq,x_{kq-1})=k\), so \(a(kq-1)=q\). The relative density conclusions follow from the prime number theorem in fixed progressions. The asymptotic estimates in this note are written proofs using the cited analytic theorems. Lean checks the finite divisibility lemmas, including the missing-prime-power witness for a composite increment and the missing-prime witness for an exception at an eligible prime. [Companion-prime certificate](LcmCompanionPrimes.lean)

## A bound for every fixed power of the logarithm

For every fixed \(A>0\), the numbers of composite increments up to \(X\) and of primes \(q\le X\) with \(q-2\) composite and \(c_q\ne q\) are both
\[
 O_A\!\left(\frac{X}{(\log X)^A}\right).
\]
In particular the sum of the reciprocals of the possible exceptions in either set converges, even with any fixed power of the logarithm as a weight. Partial summation gives this last assertion by taking the exponent in the count sufficiently large.

The further input is the lower bound of Baker and Harman for a fixed residue class. Fix \(\theta=0.51\). There is a constant \(b>0\) such that, for \(Q=y^\theta\), all but \(O_H(Q/(\log y)^H)\) moduli in \((Q,2Q]\) coprime to 2 satisfy
\[
 \pi(y;p,-2)\ge b\,\frac{y}{\varphi(p)\log y}.
\]
Here \(H\) can be any fixed positive number. We apply the estimate only to prime moduli. A constant change in the endpoint convention for the dyadic modulus interval is harmless by choosing \(y\) from the corresponding endpoint. [Baker and Harman, *The Brun–Titchmarsh theorem on average*](https://pure.royalholloway.ac.uk/en/publications/the-brun-titchmarsh-theorem-on-average/) · [Fixed-residue minorant formulation, §1 and Theorem 2.1](https://arxiv.org/html/2602.20917v1#S2.Thm1)

We must still ensure that the primes counted in this progression actually contribute to the recurrence. Let \(W\) be the product of the odd primes up to a sufficiently large **fixed** bound, chosen so that
\[
 \eta(W)=\prod_{\ell\mid W}\left(1-\frac1{\ell-1}\right)< b/12.
\]
Such a bound exists by divergence of the sum of the reciprocals of the primes. Every prime factor of \(W\) eventually divides the cumulative product, by the earlier unconditional prime-entry theorem. Thus, for all sufficiently large primes \(r\) with \(\gcd(r-2,W)>1\), the earlier entry argument forces \(c_r=r\).

Take a large prime \(p\in(Q,2Q]\) that satisfies the Baker–Harman lower bound. Among reduced residue classes modulo \(W\), exactly \(\varphi(W)\eta(W)\) have \(\gcd(r-2,W)=1\), by the Chinese remainder theorem. Combining these classes with \(r\equiv-2\pmod p\) gives the same number of reduced classes modulo \(Wp\). The ordinary Brun–Titchmarsh inequality bounds the count in each class by \(2y/(\varphi(Wp)\log(y/(Wp)))\). Since \(W\) is fixed and \(p\asymp y^{0.51}\), this is at most \(5y/(\varphi(Wp)\log y)\) for sufficiently large \(y\). The total discarded count, including finitely many early primes, is at most \((5\eta(W)+o(1))y/(\varphi(p)\log y)\). In particular at least \((b/2)y/(\varphi(p)\log y)\) contributing primes remain. Each contributes a copy of \(p\) by time \(y\). Only the lower bound was applied beyond square-root moduli, and it was applied to the single, fixed residue \(-2\). [Brun–Titchmarsh inequality](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

Here is the resulting uniform supply. For every \(H>0\) there is a set of odd primes \(E_X\) with
\[
 \sum_{p\in E_X}1/p\ll_H(\log X)^{-H}
\]
such that every odd prime \(p\le X^{0.505}\) outside \(E_X\) occurs with exponent at least \(4\log_2(2X)\) in \(x_{\lfloor X/2\rfloor}\). For \(p\le X^{0.4}\), use the preceding Bombieri–Vinogradov argument with error exponent \(H+3\), treating 3 separately. Cover the rest by dyadic modulus intervals and apply the new estimate with \(y\asymp Q^{1/0.51}\). On this range \(y\le X/2\) for large \(X\), while \(y/(p\log y)\gg\log X\) with a ratio tending uniformly to infinity. Each interval contributes \(O_H((\log X)^{-H-2})\) to the reciprocal sum of the omitted primes, and there are \(O(\log X)\) intervals.

For \(X\le n<2X\), remove multiples of primes in \(E_X\), and the previously identified \(O(1)\) exceptional multiples of a power of 2. Every remaining \(c_n\) has only prime factors exceeding \(X^{0.505}>\sqrt{2X}\). Since \(c_n\le n\), it is 1 or prime. For primes \(q\) in the same interval also discard \(q\equiv2\pmod p\) for \(p\in E_X\), at cost \(O_H(X/(\log X)^H)\). A composite \(q-2\) has a prime factor at most \(\sqrt{2X}\). That factor already divides \(x_{q-3}\), so \(c_q=q\). Dyadic summation proves both estimates.

## When a prime first divides the cumulative product

Fix \(A,D>0\) and let \(C\) be any positive integer at most \((\log X)^D\). Outside \(O_{A,D}(X/(\log X)^A)\) primes \(X\le q<2X\), the following rule determines the first occurrence of \(q\) as a divisor of \(x_j\) through time \(Cq\). Examine the integers \(s=tq-2\) for \(1\le t\le C\) in increasing order. The first entry occurs at the first such \(s\) that is prime and has \(s-2\) composite. If the list contains no such \(s\), then \(q\nmid x_{Cq}\).

For the exceptional set, discard \(q\) for which a prime in \(E_X\) divides \(tq-2\) or \(tq-4\) for any \(t\le C\). Each odd prime contributes at most one class for each form when coprime to \(t\), and none otherwise. Taking \(H>A+D+2\) gives the stated total. The exponent of 2 in \(x_{\lfloor X/2\rfloor}\) also gives a power of 2 greater than \(2C\).

If any multiplier through time \(Cq\) is divisible by \(q\), it equals \(tq\) for some \(t\le C\) because the multiplier is at most \(Cq+2\) and \(q>2\). Write its index as \(j=g(tq-2)\), with \(g=\gcd(j,x_{j-1})\le2C\). A composite \(s=tq-2\) would have a prime divisor at most \(\sqrt{2CX}<X^{0.505}\). The exponent of this prime in \(j\) would then exceed its exponent in \(x_{j-1}\), forcing its entire power in \(x_{j-1}\) to divide \(g\). That power exceeds \(2C\) by the supply already present before \(j\ge q-2\). So \(s\) is prime. If \(s\mid x_{s-1}\), it cannot divide \(c_j\) at any candidate index: that would force \(s^2\mid j\), while \(s^2>Cq\). Otherwise it contributes the multiplier \(s+2=tq\) at its own index \(s\). This proves that the first entry must be the first candidate prime that contributes at its own index.

For such a candidate prime \(s\), a composite \(s-2\) has a prime factor at most \(\sqrt{2CX}\), outside the exceptional set by the exclusion for \(tq-4\). It divides \(x_{s-3}\), so \(c_s=s\). If \(s-2\) is prime, the upper member of this twin-prime pair has \(c_s=1\) by the unconditional twin-prime lemma. This proves both directions of the rule. [Twin-prime lemma](LcmPrimeRepetitions.lean)

## Frequencies of ones and of prime values

Outside the same \(O_A(X/(\log X)^A)\) exceptional indices in \([X,2X)\), a nonunit increment equals the largest prime factor of its index, and that prime exceeds \(X^{0.505}\). Indeed, all smaller prime powers in the index divide the preceding product, and there is room for at most one larger prime factor, counted with multiplicity. For each fixed \(1/2<\sigma<0.52\), the same proof works with \(X^\sigma\) as the cutoff by choosing the Baker–Harman exponent strictly between \(\sigma\) and 0.52.

This gives a lower natural density of at least \(1+\log(0.52)>0.346\) for indices with increment 1. In a dyadic interval of length \(X\), integers having a prime divisor greater than \(X^\sigma\) number at most
\[
 X\sum_{X^\sigma<p\le2X}\frac1p+O(\pi(2X))
   =(-\log\sigma+o(1))X
\]
by the reciprocal-prime estimate of Mertens. Every other index outside the exceptional set has increment 1. Sum the dyadic bounds and then take \(\sigma\uparrow0.52\).

Prime increments, meanwhile, occur at least \((1-o(1))X\log\log X/\log X\) times in \([X,2X)\). For each \(1\le k\le(\log X)/2\), use the repeated-prime estimate with \(C=k\) for primes \(X/k\le q<2X/k\). All but \(O(X/(\log X)^2)\) such primes give \(c_{kq}=q\). There is no duplication across different \(k\), since \(q>\sqrt{2X}\) is uniquely determined by the index. The dyadic prime number theorem uniformly gives \((1+o(1))X/(k\log X)\) candidates for each \(k\). Summing over \(k\) gives the bound including its leading constant.

In a finite cross-check, the recurrence had no composite increment through index 2,000,000. For all 4,965 primes between 1,000 and 50,000, the first-entry rule predicted the observed first entry through time \(40q\), including absence through that time. The computation maintained the prime exponents of the cumulative product and compared them with the exact integer recurrence through index 1,000.

Summing the contributions of the fixed cofactors gives an unconditional asymptotic for every positive moment. In particular the mean increment through index \(X\) is asymptotic to \(\pi^2 X/(12\log X)\). [Moment formula, residue classes and fixed shifts](A135508Moments.md)

At an arbitrary finite horizon, a separate unconditional algorithm reconstructs all increments from ordinary prime updates and a set of state-dependent updates of size \(O_H(X/(\log X)^H)\) for every fixed \(H>0\). [Finite-horizon reconstruction](A135508FiniteEvents.md)
