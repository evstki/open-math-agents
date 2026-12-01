# Logarithmic-size certificates for the last occurrence of a prime

In A135508 every odd prime divides only finitely many increments. For a given large prime \(p\), **only \(O(\log p)\) prime witnesses are needed** to compute an unconditional last possible index for divisibility by \(p\). This counts the witnesses in the certificate. Finding them and proving their primality also take work.

Two applications are exact occurrence lists in the *infinite* sequence. The prime \(2^{127}-1\) occurs exactly 116 times. For every prime label through one hundred million the previously known finite list is now permanent. Neither application assumes that all increments are 1 or prime. [Individual stopping algorithm](CheckA135508LabelSupport.py) · [Range verifier](CheckA135508Permanent.cpp)

## An explicit supply of primes in a reduced residue class

Let \(q\ge100{,}000\), \(\gcd(a,q)=1\), and \(L=\log y\ge40\log^2 q\). Then
\[
                 \theta(y;q,a)\ge\frac{y}{\varphi(q)\sqrt q}.
\]
The lower bound is weaker than a prime number theorem with a small relative error. Its advantage here is the explicit threshold, even if an exceptional real zero exists.

Use Bennett, Martin, O’Bryant and Rechnitzer (BMOR), in the proof of Lemma 6.10. Set \(R=9.645908801\), \(X=\sqrt{L/R}\), \(\alpha=X/\log q-1\). Then \(X\ge2\log q\) and \(\alpha\ge1\). Before rounding the exceptional-zero coefficient to 1.012, their estimate following (6.21) and the bound in (6.22) give
\[
 \frac{\varphi(q)}{y}\left|\psi(y;q,a)-\frac y{\varphi(q)}\right|
 \le (1+2q^{-\alpha})\frac{e^{-\delta L}}{1-\delta}
       +1.4579\varphi(q)X e^{-X},
\]
where the first term is omitted when there is no exceptional zero. Otherwise \(1-\delta\) is that zero. Keeping the unrounded expression is essential here. [BMOR, equations (6.20)–(6.22), pp. 500–503](https://personal.math.ubc.ca/~gerg/papers/downloads/EBPAP.pdf#page=77)

BMOR Proposition 1.11 gives \(\delta\ge40/(\sqrt q\log^2 q)\), and the definition of the exceptional zero gives \(0<\delta<1/2\). Since \(-\log(1-\delta)\le2\delta\), the logarithm of its term is at most
\[
                  2/q-\delta(L-2)\le -10/\sqrt q .
\]
Here \(L-2\ge39\log^2 q\) on the stated range. Thus the main term exceeds the exceptional contribution by at least \(5/\sqrt q\) in relative units: use \(1-e^{-u}\ge u/2\) for \(0\le u=10/\sqrt q\le1\). The same margin is available when the exceptional term is absent. [BMOR, Proposition 1.11 and Definition 6.1](https://personal.math.ubc.ca/~gerg/papers/downloads/EBPAP.pdf)

The remaining error is at most \(3\log q/q\le1/\sqrt q\), using the decrease of \(X e^{-X}\) and \(3\log q\le\sqrt q\) from \(10^5\) onward. Lemma 6.11 bounds \(\psi-\theta\) by \(1.001\sqrt y\) for \(y\ge10^{500}\), as holds here. Its relative contribution is at most \(1/\sqrt q\), since \(y\ge q^4\). These estimates give the claimed lower bound with room to spare. [BMOR, Lemma 6.11](https://personal.math.ubc.ca/~gerg/papers/downloads/EBPAP.pdf#page=78)

## Number of witnesses

For \(p\ge5\) with \(q=3p\ge10^5\), put
\[
 d=\lceil\log_2 q\rceil,\quad b=28d^2,\quad
 K=\lceil b/\lfloor\log_2 p\rfloor\rceil .
\]
Then \(2^b\ge\exp(40\log^2 q)\), since \(28>40\log 2\). For \(j>K\), let \(y=p^j-1\ge2^b\). The reduced class \(a=-2\bmod p,\ a=2\bmod3\) contains at least \(y/(\varphi(q)\sqrt q\log y)-1>2\log y\) usable prime witnesses, even after discarding 5. Indeed \((\log y)^2\le\sqrt y\) and \(\sqrt y\ge q^5>3q^{3/2}\) here. Each prime supplies \(p\) at its own index, hence \(p^j\mid x_{p^j-1}\).

Only \(j\le K=O(\log p)\) remain. The first \(\lceil K/2\rceil\) primes in the class each supply two copies, at their own index and its double. The previous stopping algorithm uses these times to bound the last possible divisible index. If all their doubles precede \(p^2\), every deadline from the square onward is met and no index at or beyond \(p^2\) has an increment divisible by \(p\). The implementation uses the smaller of this threshold and the earlier one. [Stopping argument](A135508EffectiveSupport.md) · [Lean doubling lemma](LcmPrimeDoubling.lean)

## Range certificate

The segmented Eratosthenes sieve counts primes \(r\equiv2\bmod3\) and \(r\equiv-2\bmod p\) until each base has \(\lceil K/2\rceil\) of them. It checks \(2r<p^2\) for each witness. The earlier finite calculation already determined every occurrence below the square. The stronger deadlines now exclude later occurrences. [Earlier first-entry formula](A135508PrimeOccurrences.md)

| Base interval | Prime bases | Witnesses | Largest witness |
|---|---:|---:|---:|
| \(100{,}000<p\le1{,}000{,}000\) | 68,906 | 23,164,271 | 17,970,141,467 |
| \(1{,}000{,}000<p\le10{,}000{,}000\) | 586,081 | 222,373,287 | 216,836,472,617 |
| \(10{,}000{,}000<p\le100{,}000{,}000\) | 5,096,876 | 2,171,342,411 | 2,895,657,114,983 |

Together with the earlier certificates this gives complete occurrence lists for all 5,761,453 primes from 5 through one hundred million. Among them 440,311 are absent. The largest multiplicity is 276, first attained by 35,298,787. An independent odd-integer sieve reproduced the prime counts, witness totals and largest witnesses in all three intervals. [Independent verifier](VerifyA135508Permanent.cpp)

To reproduce the last row, compile both range verifiers with C++17 and optimization. Run the primary verifier with arguments `10000000 100000000` and the independent verifier with `10000000 100000000 2895657114983`. For the occurrence census, run [the two-supplier verifier](CheckA135508Billion.cpp) on `100000 100000000`. It counts 439,088 absent labels in that interval, to which the earlier census contributes 1,223. [Finite census and formula](A135508Billion.md) · [Range verifier](CheckA135508Permanent.cpp)

## An effective square-only range for a first failure

If the first composite increment occurs at any index up to \(10^{40}\), that index must be a **prime square**. Through \(10^{48}\), the only possibilities are prime squares and fourth powers. These are restrictions on a first counterexample. The separate square computation verifies every increment through \(10^{20}\). [Individual-term formula](A135508TenBillion.md)

Indeed a first failure has index \(p^k\) with \(k\ge2\) and \(k\ne3\). The permanent range rules out all bases through one hundred million. The ten-billion-base certificate stocked four copies before the square for the remaining bases through ten billion, so they cannot fail with \(k\le5\). Their earliest remaining candidate exceeds \((10^8)^6=10^{48}\). For a base above ten billion, its fourth power exceeds \(10^{40}\) and its fifth exceeds \(10^{50}\). [First-composite and cube proofs](A135508PrimeFactorDeadlines.md) · [Ten-billion-base certificate](A135508TenBillion.md)

Consequently, without GRH, the conjecture through \(10^{40}\) is equivalent to the following ordinary-prime question: for every prime \(10^{10}<p\le10^{20}\), is there an odd \(t\le p\) for which \(tp-2\) is prime and \(tp-4\) is composite? The universal recurrence property through the endpoint supplies the prime by its first entry before the square. Conversely, at a first failed square, such a prime would occur at its own index and supply \(p\) before the square. These are the unconditional square arguments; the finite square-only range removes the need for the GRH assumption used in the global equivalence. [Square argument](A135508UnderGRH.md)

## A 39-digit prime with exactly 116 occurrences

Put \(P=2^{127}-1\). Its occurrences are exactly \(c_{jP}=P\) for \(1\le j\le116\). In OEIS notation the last one is \(a(116P-1)\). The stopping algorithm used 1,849 witnesses for \(K=3{,}698\) and returned \(B(P)=174P<P^2\). Thus it remains to decide only the initial entry of \(P\) into the product. [Exact verifier](CheckA135508LargeLabels.py)

Set \(J=117P-2\). This is prime, and \(J-2\) shares a divisor with \(x_{5000}\), so the prime-entry lemma gives \(c_J=J\). Consequently \(P\mid x_J\). Suppose an earlier multiplier were divisible by \(P\). Its increment would be \(D=tP-2\), \(1\le t<117\), at an index \(i=gD<J\) with \(g=\gcd(i,x_{i-1})\). For each candidate \(D\) the verifier gives a prime \(\ell\mid D\) and a power of \(\ell\) in \(x_{D-1}\) strictly greater than \(\lfloor(J-1)/D\rfloor\). Since \(\ell\mid c_i\), the entire \(\ell\)-part of \(x_{i-1}\) must divide \(g\), exceeding the possible size of \(g\). This excludes all 116 earlier multipliers, including the even ones. The verifier obtains the stock either from literal iteration through 5,000 or from an explicit prime congruent to 2 modulo 3 whose multiplier supplies \(\ell\). [Prime-entry and transfer lemmas](LcmPrimeRepetitions.lean)

Finally, \(\operatorname{lcm}(1,\ldots,116)\mid x_{5000}\), as checked directly. Each of the 116 cofactors is stocked while \(P\) is still absent, giving precisely the claimed 116 labels. After \(J\), one stocked copy excludes every remaining multiple of \(P\) up to \(B(P)<P^2\). The primality tests in the individual certificate use FLINT’s proved mode. [FLINT guarantees](https://flintlib.org/doc/guide/correctness/guarantees.html)

## A 39-digit prime with exactly 1,340 occurrences

For \(P=170141183460469231731687303715885507303\), the entire list is \(c_{jP}=P\) for \(1\le j\le1340\). The last normalized index is 227989185837028770520460986979286579786020. The first entry into the product is at \(1341P-2\). This is an individual multiplicity and makes no claim to a maximum over all primes.

The verifier repeats the previous argument with the literal stock at 50,000. For \(D=tP-2\) and \(G=\lfloor(1341P-3)/D\rfloor\), the divisor \(\gcd(D^{\lfloor\log_2 G\rfloor+1},x_{50000})\) already exceeds \(G\) in most cases. All its prime factors divide \(D\), so an occurrence of \(D\) would force that entire divisor into the index cofactor. For the other cases it certifies an individual prime factor and an earlier supplying multiplier. It also checks the missing cofactor 1,327 and the predecessor divisor 5,923 by earlier prime witnesses. Finally all 1,835 distinct prime companions double before \(P^2\); the logarithmic threshold covers the infinite tail. Running the verifier with `--audit-primes` recursively checks Pocklington certificates from integer powers and gcds. It verified 35,959 distinct primality nodes across the two examples. [Both complete occurrence certificates](CheckA135508LargeLabels.py)

The 246-digit lower factor in the gap-four example occurs exactly 1,032 times in the entire sequence. The last occurrence is at its 1,032nd multiple. [Full occurrence proof and 11,466 Proth certificates](A135508GapMultiplicity.md)
