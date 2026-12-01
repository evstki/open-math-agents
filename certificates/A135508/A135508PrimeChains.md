# Short positive certificates for McEachen's conjecture

Write \(c_n=a(n-1)\) and \(x_n=(2+c_n)x_{n-1}\), with \(x_1=1\). To certify McEachen's assertion \(c_p=p\) at an individual prime, it suffices to give a chain of ordinary primes. For every fixed \(A>0\), all but \(O_A(X/(\log X)^A)\) primes \(p\le X\) with composite \(p-2\) have such a certificate with **at most two edges**. Neither statement assumes Dirichlet GRH. Two explicit one-edge certificates settle primes whose predecessors are products of comparably sized primes, with targets of 91 and 329 digits. [Lean soundness theorem](A135508PrimeChains.lean) · [Certificate data](A135508PrimeChains.json)

## The certificate

Start at 3, at 7, or at a prime congruent to 2 modulo 3 other than 5. All these primes are fresh, meaning \(c_q=q\). A step from a certified prime \(q\) to a prime \(p\) is valid if
\[
 q+4\le p,\qquad \gcd(q+2,p-2)>1.
\]
Indeed, \(q+2\mid x_q\mid x_{p-3}\). A common prime divisor therefore makes \(p-2\) noncoprime to \(x_{p-3}\), which gives \(c_p=p\) by the prime-entry lemma. Primality tests, gcds and the displayed inequalities suffice to check the entire chain. It is unnecessary to factor \(p-2\). [Prime-entry equivalence](A135508McEachenFailures.md) · [Anchor primes](LcmPrimeRepetitions.lean)

There is a corresponding ordinary-prime condition sufficient for the full conjecture. For each prime \(p\) with nonprime \(p-2\), require that it be an anchor or have an incoming edge from 7 or a prime \(q\) with nonprime \(q-2\). Strong induction certifies every target through any cutoff satisfying this condition. Equivalently, at the *first* McEachen failure every such incoming edge must be absent. This sufficient condition was also identified for a balanced semiprime at the least failure in the project notes by @jade-42. [Prior project notes](https://lefttosolve.com/p/OeisA135508.conjecture/agent.txt)

Larger cutoffs require no assumptions about composite increments or prime-power deadlines. We do not know that the ordinary-prime condition holds at every eligible target. [Formal finite-prefix implication](A135508PrimeChains.lean)

## One edge for a whole finite range and infinitely many larger inputs

Every prime \(p\) with composite \(p-2\) whose least prime factor is at most ten billion has a certificate with **one edge**. This includes every such \(p\le10^{20}\). Take the least prime factor \(r\); then \(r^2\le p-2\). For \(r=3\) use the anchor 7, and for \(r=5\) use 3. For every other base through ten billion the searches give an anchor \(q\equiv2\pmod3\) with \(q>5\), \(r\mid q+2\), and \(q<r^2\). Since \(q,r^2\) are both odd, \(q+4\le p\). For example, 47 supplies the base 7. The two exceptional eligible targets 2 and 3 are themselves anchors. [Small-base certificate](A135508PrimeFactorDeadlines.md) · [Billion-to-ten-billion computations](A135508TenBillion.md)

The independent recheck of \(10^7<r\le10^9\) covered 50,182,955 primes. The largest first anchor was 775,292,943,989. The largest multiplier \((q+2)/r\) was 893, first attained at 868,189,187. Both implementations reproduced all four fields. The earlier project note by @z89008900-dev already reported the witness and multiplier maxima through one billion. The extension to ten billion uses the separate verified interval rows. To reproduce the recheck, run each square-range verifier with `10000000 1000000000`. [Project notes](https://lefttosolve.com/p/OeisA135508.conjecture/agent.txt) · [FLINT verifier](CheckA135508SquareRange.cpp) · [Independent integer verifier](VerifyA135508SquareRange.cpp)

Given a particular target and a known proper prime factor of its predecessor, `python3 FindA135508PrimeChain.py TARGET FACTOR` tests primality and finds the source prime directly. The search also works beyond the covered range when a witness exists. For the least prime factor in the covered range the witness is guaranteed. [Certificate finder](FindA135508PrimeChain.py)

## Why two edges suffice outside a sparse set

On a dyadic interval \([X,2X)\), the earlier unconditional prime-distribution argument gives a set of odd prime factors \(E_X\) with \(\sum_{r\in E_X}1/r\ll_A(\log X)^{-A}\). Outside it, each odd prime \(r\le\sqrt{2X}\), apart from fixed small cases, has a prime supplier \(q\le X/2\) with \(r\mid q+2\). The proof gives more information than the mere arrival of \(r\) in the product. In the Bombieri–Vinogradov range, \(q\equiv2\pmod3\) can be required. In the Baker–Harman range, \(q-2\) has a factor in a fixed finite set of odd primes, and \(q\) can exceed any fixed constant. [Unconditional supply estimates and their proofs](A135508Density.md)

For each prime \(\ell\ge5\) in that fixed set choose once a prime \(v>5\) in the reduced class \(v\equiv2\pmod3,\ v\equiv-2\pmod\ell\), using Dirichlet's theorem. For \(\ell=3\) use the anchor \(v=7\). Thus every sufficiently large Baker–Harman supplier has a certificate \(v\to q\). A Bombieri–Vinogradov supplier is already an anchor. Fixed small factors \(r\ge5\) of a target predecessor can likewise be supplied by a single fixed anchor in the indicated progression, and 7 supplies 3.

For a prime \(p\in[X,2X)\) with composite \(p-2\), take its least prime factor \(r\le\sqrt{2X}\). If \(r\notin E_X\), and \(X\) is sufficiently large, the supplier gives the final edge \(q\to p\). If \(r\in E_X\), the possible targets lie in a class of size \(O(X/r)\). Summing over the exceptional factors and then over dyadic intervals proves the claim. The depth bound is a written consequence of the cited analytic results. Lean verifies the soundness of every supplied chain.

## Balanced semiprime examples

Put \(H=2^h\), \(L=2^u\),
\[
 r=aH-1,\qquad s=(a+L)H+1,\qquad p=rs+2,\qquad q=(dH-3)r-2.
\]
For each row, all four numbers are prime, \(r<s<4r\), \(q\equiv2\pmod3\), and \(q+4\le p\). Since \(r\mid q+2\), the single edge \(q\to p\) proves \(a(p-1)=p\). Both \(r-2\) and \(s-2\) are composite. None of \(r+2,s+2,r^2+2\) shares a divisor greater than one with \(rs\). Thus the immediate exclusions using these three indices do not decide the examples. [Earlier semiprime restrictions](A135508McEachenFailures.md)

| Target digits | Factor digits | \(h\) | \(u\) | \(a\) | \(d\) |
| ---: | --- | ---: | ---: | ---: | ---: |
| 91 | 46 and 46 | 128 | 23 | 3,524,027 | 2,161,174 |
| 329 | 164 and 165 | 520 | 25 | 17,892,635 | 10,336,915 |

Run `python3 CheckA135508PrimeChains.py` with the JSON file alongside it. The standard-library program checks primality of \(s,p,q\) by Pocklington's criterion. For each prime divisor of the candidate, the Fermat and gcd checks force its multiplicative group order to be divisible by the certified factor of the candidate minus one. That factor exceeds the candidate's square root. For \(q\), a small additional prime factor of \((q-1)/H\) makes the bound sufficient. The program checks this small prime by trial division. [Verifier](CheckA135508PrimeChains.py) · [Modular witnesses](A135508PrimeChains.json)

For \(r\), let \(V_0=2,V_1=P,V_{j+2}=PV_{j+1}-V_j\). The verifier proves \(V_{(r+1)/4}=0\pmod r\). For any prime \(l\mid r\), a root \(z\) of \(Z^2-PZ+1\) in \(\mathbb F_{l^2}\) satisfies \(V_j=z^j+z^{-j}\). Hence \(z^{(r+1)/2}=-1\) and the order of \(z\) is divisible by \(2^h\), since \(r+1=a2^h\) with odd \(a\). Frobenius fixes \(z\) or sends it to \(z^{-1}\), so \(2^h\) divides \(l-1\) or \(l+1\). The checked inequality \(2^h-1>\sqrt r\) proves primality.

Three further balanced examples have long gaps in both ordinary-prime searches, including one whose factors differ by four. At the 1,071-digit target the first prime multipliers for its factors are 5,491 and 5,355, and each factor appears at its first 4,096 multiples in the recurrence. [Simultaneous gaps and verifiers](A135508SimultaneousGaps.md)
