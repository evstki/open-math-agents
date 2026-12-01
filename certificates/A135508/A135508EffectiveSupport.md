# A finite search for all occurrences of an A135508 label

For any given odd prime \(p\), one can compute a stopping index \(B(p)\) such that \(p\nmid c_n\) for every \(n>B(p)\), without assuming GRH. Here \(c_n=a(n-1)\) is the normalized A135508 increment. The procedure also decides whether any given integer appears in the sequence. Its stopping index satisfies \(B(p)=O(p^{4.5})\), but computing it requires no knowledge of the implied constant. [Executable verifier](CheckA135508LabelSupport.py) · [Lean stopping lemma](LcmCompanionPrimes.lean)

The prime \(2^{127}-1\) has exactly 116 occurrences, and \(2^{127}+1401575\) has exactly 1,340. [Full individual certificate](A135508LogarithmicCertificates.md)

For example, the prime **1,009,333,111 occurs exactly 312 times**, at its first 312 positive multiples in normalized indexing. Its last occurrence is \(c_{314911930632}\). The prime **7,252,807 occurs exactly 236 times** in the infinite sequence, extending its earlier count through \(10^{14}\). [Earlier occurrence formula](A135508PrimeOccurrences.md)

## A finite list of witnesses

For \(p\ge5\), put \(m=3p,\ h=2(p-1),\ d=\lceil\log_2 m\rceil\), and compute the integers
\[
 b=\max\left(40,4d,\left\lceil h/50\right\rceil,
      \left\lceil\lceil\sqrt m\rceil d^3/66\right\rceil\right),
 \qquad K=\left\lceil b/\lfloor\log_2 p\rfloor\right\rceil .
\]
The threshold \(T=2^b\) is for the proof only. There is no need to construct it or to generate any recurrence terms up to it.

For \(y\ge T\), we have \(y\ge8\cdot10^9\), \(\log y\ge h/80\), and \(\log y\ge0.03\sqrt m\log^3 m\). The last inequality follows from \(0.69<\log 2<0.7\) and \(0.03(0.7)^3<0.69/66\). Thus Bennett, Martin, O’Bryant and Rechnitzer give \(\theta(y;m,a)\ge y/(2h)\) in the reduced class \(a\equiv-2\pmod p,\ a\equiv2\pmod3\). After discarding 5 there are at least \(y/(2h\log y)-1>2\log y\) usable primes there. Indeed \(h<m\le y^{1/4}\), and \(y^{3/4}/\log^2 y\) is increasing from \(2^{40}\), where it already exceeds 6. For every \(j>K\), take \(y=p^j-1\ge T\). Each usable prime contributes a factor \(p\) before the power deadline, and \(j\le2\log y\). Hence \(p^j\mid x_{p^j-1}\). [Bennett et al., Theorem 1.2 and equations 1.10–1.11](https://arxiv.org/pdf/1802.00085) · [Companion-prime transfer](LcmPrimeRepetitions.lean)

List the first \(\lceil K/2\rceil\) usable primes \(r_1<r_2<\cdots\) in that progression. Each contributes a copy of \(p\) at both \(r_i\) and \(2r_i\). With \(r_0=0\), set
\[
 u_{2i}=2r_i,\qquad u_{2i+1}=\max(2r_i,r_{i+1}).
\]
This gives \(p^j\mid x_{u_j}\) for \(1\le j\le K\). We may therefore take
\[
 B(p)=\max_{1\le j\le K}p^j\left\lfloor u_j/p^j\right\rfloor .
\]
Indeed, if \(p\mid c_n\), some power \(p^j\) divides \(n\) and fails to divide \(x_{n-1}\). Exponents above \(K\) have already met their deadlines. For the other exponents \(n\le u_j\), so \(n\) is bounded by the largest multiple of \(p^j\) at most \(u_j\). The implementation stops the maximum calculation as soon as the power exceeds twice the largest witness. [Doubling identity](LcmPrimeDoubling.lean) · [Formal divisibility argument](LcmCompanionPrimes.lean)

For \(3p\ge10^5\), the implementation also tests the smaller threshold candidate \(b=28d^2\). Its proof uses the unrounded exceptional-zero term in the explicit prime-distribution estimate. Thus only \(O(\log p)\) witnesses are needed for any large input. [Threshold proof and the 127-bit example](A135508LogarithmicCertificates.md)

## Size and use of the bound

Put \(L=4.5\). Meng’s least-prime theorem for moduli with bounded cubic part gives \(u_j\ll(p(j+1))^L\) uniformly. To see this, choose a prime \(s\) between \(2(j+2)\) and \(8(j+2)\) distinct from \(p\), using Bertrand's postulate twice. The resulting modulus \(3ps\) is squarefree. The progression modulo \(3p\) splits into \(s-1\) reduced classes modulo \(3ps\). The least primes supplied in these classes are distinct, and after discarding 5 enough remain to reach \(r_{\lceil j/2\rceil}\). For sufficiently large \(p\), \(p^j>u_j\) simultaneously for all \(j\ge5\): the inequality holds at 5 since \(5>L\), and \(p^j/(j+1)^L\) increases for \(j\ge5\). The first four terms each give \(O(p^L)\). This proves the claimed size bound for this particular algorithm. [Meng, bounded cubic part theorem](https://arxiv.org/pdf/1010.3544)

For an arbitrary odd integer \(v>1\), any odd prime factor \(p\mid v\) gives a stopping index for appearances of \(v\). The earlier strong deadlines for 3 and the initial terms show that 3 divides an increment only at index 3. For \(p\ge5\) apply the algorithm and iterate the exact recurrence through \(B(p)\) if needed. The increment 1 occurs, and the only even value is 2. Thus membership in the set of values is decidable for every positive integer. This individual decision does not settle the universal 1-or-prime conjecture. [Small-prime deadlines](A135508PrimeFactorDeadlines.md) · [Cloitre, Proposition 6.5](https://arxiv.org/html/2510.18891)

The verifier uses the occurrence shortcut whenever \(B(p)\le10^{18}\). It also uses the all-index result through 100,000 and the four copies stocked before the square for \(100{,}000<p\le10^9\) when \(B(p)<p^5\). [Proof through the new endpoint](A135508Billion.md)

## Divisors of increments and their first occurrences

For every integer \(m>1\), **if any increment is divisible by \(m\), the first such increment equals \(m\)**. Its index divides every index with an increment divisible by \(m\). In particular the set of values of A135508 is closed under divisors, since 1 also occurs. More locally, if \(m\mid c_n\), then \(c_d=m\) at some divisor \(d\mid n\). This holds for composite labels as well as primes and uses only persistence of the product. [Lean theorems on gcd and first occurrences](LcmCompanionPrimes.lean)

To see the index divisibility, take two indices \(i,n\) with \(m\mid c_i,c_n\), let \(d=\gcd(i,n)\), and write \(g_j=\gcd(x_{j-1},j)\). Since \(m\mid d\), we have \(d\ge2\), and persistence gives \(g_d\mid g_i,g_n\). Thus \(m g_d\) divides both \(i\) and \(n\), hence divides \(d\). This says \(m\mid c_d\). Taking \(i\) to be the first divisible index forces \(d=i\). Now \(e=m g_i\) divides \(i\) and \(g_e\mid g_i\), so \(m g_e\mid e\) and \(m\mid c_e\). Minimality again forces \(e=i\), proving \(c_i=m\).

One can construct the first index using gcds. Start at \(d_0=m\) and set
\[
d_{j+1}=m\gcd(x_{d_j-1},d_j).
\]
Each term divides its successor. Indeed \(m\mid d_1\), and the update preserves divisibility between indices at least 2. A fixed point is exactly an index with \(c_{d_j}=m\). If any index \(n\) satisfies \(m\mid c_n\), then \(d_0\mid n\) and induction gives \(d_{j+1}\mid m g_n\mid n\). The iteration therefore reaches a fixed point dividing every such \(n\), necessarily the first occurrence. Every prime factor of this first index divides \(m\), because each update multiplies \(m\) by a divisor of the current index.

For odd \(m\), the stopping bound of any prime factor of \(m\) turns this construction into a finite decision test. Until a fixed point is reached the current index at least doubles, so there are at most \(1+\lfloor\log_2 B\rfloor\) tested indices up to a bound \(B\ge1\). This counts the candidate indices only. Computing \(x_{d_j-1}\) can still require the intervening recurrence terms. For prime labels the candidates are successive powers of that prime. [Prime-power first-occurrence criterion](A135508PrimeOccurrences.md)

## Numerical certificates

The following figures are from the original longer certificates. The current implementation also evaluates the shorter bound.

| Prime label | Companions used | Largest companion | Upper bound on the last divisible index | Exact number of occurrences |
|---:|---:|---:|---:|---:|
| 7,252,807 | 25,101 | 10,488,697,612,697 | 2,349,909,468 | 236 |
| 1,000,575,263 | 690,052 | 51,790,262,893,033,079 | 250,143,815,750 | 250 |
| 1,000,587,353 | 690,061 | 51,751,871,774,078,027 | 316,185,603,548 | 284 |
| 1,005,916,957 | 693,736 | 52,295,257,683,664,091 | 289,704,083,616 | 288 |
| 1,009,333,111 | 696,092 | 52,668,597,487,628,489 | 314,911,930,632 | 312 |

All five bounds are below both \(p^2\) and \(10^{14}\). In this verified range every increment is 1 or prime. At a multiple of \(p\) below \(p^2\), the increment equals \(p\) exactly while \(p\) is absent from the preceding product. The first entry, if within the range, is the first prime \(tp-2\) with nonprime predecessor \(tp-4\), by the first-entry argument. That argument only needs the finite 1-or-prime and prime-index results through the index being tested, so it also applies to the four labels exceeding ten million. The table counts the resulting initial segment of multiples. [First-entry proof](A135508PrimeOccurrences.md)

The Python verifier uses the proved FLINT primality test. For the 312-occurrence case, an independent Eratosthenes sieve removed every candidate divisible by a prime up to the square root of the largest witness. It reproduced all 696,092 witnesses by count and endpoint. Independent trial division gave 313 as the first qualifying odd multiplier. The normalized indices convert to OEIS indices by subtracting one. [FLINT primality guarantees](https://flintlib.org/doc/guide/correctness/guarantees.html)

## The least common multiple over divisors

Let \(H(n)=\operatorname{lcm}_{d\mid n}c_d\), with \(n\ge1\). Its prime factorization is determined entirely by increments at pure prime powers:
\[
 v_p(H(n))=\max_{0\le j\le v_p(n)}v_p(c_{p^j}).
\]
In particular \(H(n)\mid n\), and for all positive \(m,n\),
\[
 H(\gcd(m,n))=\gcd(H(m),H(n)),\qquad
 H(\operatorname{lcm}(m,n))=\operatorname{lcm}(H(m),H(n)).
\]
For coprime inputs this also gives \(H(mn)=H(m)H(n)\). [Lean divisibility equivalence and both identities](LcmCompanionPrimes.lean)

To see the prime-power formula, suppose \(p^a\mid c_d\) for \(a>0\) and \(d\mid n\). Set \(b=v_p(x_{d-1})\). Then \(p^{a+b}\mid d\). At **every** multiple \(i\) of \(p^{a+b}\) through \(d\), the preceding stock contains at most \(b\) copies of \(p\), so \(p^a\mid c_i\). In particular the pure power \(p^{a+b}\) is itself a witness among the divisors of \(n\). The reverse inclusion holds since every \(p^j\mid n\) is one of its divisors. The exponent on the right is a nondecreasing function of \(v_p(n)\), so it preserves both the minimum and the maximum. This gives the two identities.

For example, for **every** positive integer \(n\) with all prime factors at most 100,000, \(H(n)\) equals the product of those distinct prime factors of \(n\) that appear at their own index. This includes \(2,3,7\) and, for the remaining primes, precisely those with composite predecessor \(p-2\). The complete small-prime occurrence lists show that these primes occur only as first powers in increments, and that each occurring prime appears at its own index. There is no restriction on the size of \(n\) or on its exponents. [Complete small-prime lists](A135508PrimeOccurrences.md)
