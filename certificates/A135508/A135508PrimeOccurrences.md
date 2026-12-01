# Which prime labels appear, and how many times?

Write \(c_n=a(n-1)\) for OEIS A135508. The OEIS entry records the question whether the first appearance of each prime label \(p\) is always at \(a(p-1)\), as well as a proposed description of missing upper twin primes. [OEIS entry](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A135/A135508.seq)

**Every odd prime divides only finitely many increments.** More precisely its last possible index is \(O(p^{4.5})\), with an absolute constant. This concerns divisibility, including possible composite increments. It follows directly from the pointwise prime-factor bound. The prime 2 has infinitely many occurrences, at the index powers specified in Cloitre's two-adic formula. [Pointwise proof](A135508PrimeFactorDeadlines.md) · [Cloitre, Proposition 6.5](https://arxiv.org/html/2510.18891)

**For every prime \(5\le p\le100{,}000{,}000\), the following gives its complete occurrence list in the infinite sequence.** The same formula gives the complete list through normalized index \(10^{40}\) for every \(5\le p\le10^{10}\). Let \(t\) be the least positive odd integer such that \(s=tp-2\) is prime and \(s-2\) is not prime. Then the value \(p\) occurs exactly at
\[
 c_p,c_{2p},\ldots,c_{(t-1)p}.
\]
In OEIS indexing subtract 1 from each displayed index. If \(t=1\) the list is empty. The prime 3 occurs only at \(c_3\). The all-index extension through one hundred million uses logarithmic-size certificates for the higher powers. [Permanent range proof](A135508LogarithmicCertificates.md)

Among the 9,590 prime labels from 5 through 100,000, 1,223 never appear, all upper twin primes other than 7. The greatest multiplicity is 104, attained by 61,729. Among the 50,847,532 labels from 5 to one billion, the greatest multiplicity through index \(10^{25}\) is 386, attained by 298,337,729. Its 386 occurrences also form its entire infinite list. Every positive multiplicity in these two statements is even. A direct recurrence check through index 15,599,939 matched all 9,590 permanent lists. [Billion-base check and permanent certificate](A135508Billion.md) · [Earlier finite verifier](CheckA135508PrimeFactors.py)

Across the full permanent census, 440,311 labels are absent and the largest multiplicity is 276, first attained by 35,298,787. The 236 occurrences of 7,252,807 have also been certified for the entire sequence. A separate unconditional calculation gives exactly 312 occurrences for 1,009,333,111 and a computable final search index for any odd prime label. [Individual stopping bounds and certificates](A135508EffectiveSupport.md)

## Why the list ends

For each prime \(p\ge5\) up to one billion and each \(k\ge2\) with \(p^k\le10^{18}\), the combined checks verify the stronger divisibility \(p^k\mid x_{p^k-1}\). For the larger checked labels four copies before the square extend the same occurrence list through \(p^5-1\). For \(p\le100{,}000\) the earlier checker covers every power. The logarithmic-size certificates meet every power from the square onward for the additional bases through one hundred million. Each fresh companion \(r\) in the progression contributes its full \(p\)-part of \(r+2\) at **both** indices \(r\) and \(2r\), by the unconditional doubling identity. All these indices are distinct since the companions are odd primes. The count also uses \(5\mid x_3\) for \(p=5\). For 3 the same strong deadlines from \(k=2\) onward use its separate progression. At indices 3 and 6 its increments are 3 and 1, and its stock includes a factor of 3 before index 6. [Doubling certificate](LcmPrimeDoubling.lean) · [Prime-power and analytic bounds](A135508PrimeFactorDeadlines.md)

If \(p\mid c_n\) at some \(n\ge p^2\), consider \(k=v_p(n)\). For \(k\ge2\) the deadline for \(p^k\) rules out this divisibility. For \(k=1\) the deadline at \(p^2\) has already supplied a copy. Thus only multiples of \(p\) below \(p^2\) can contribute. In this range the increment is known to be 1 or prime, and the index contains a single factor of \(p\). Hence at each such multiple its increment equals \(p\) precisely when \(p\) has not yet entered the cumulative product.

There is a first entry before \(p^2\). At its index \(j\), the multiplier is \(s+2=tp\) for a prime increment \(s\), since 1 would give multiplier 3. If \(s\ge p\), then \(s^2\ge p^2>j\). A copy of \(s\) in \(x_{s-1}\) would force \(s^2\mid j\) when \(s\mid c_j\); therefore \(c_s=s\) and entry already occurs at \(s\). The only possible \(s<p\) is \(p-2\). For \(p>7\), if this is prime it is the lower twin and is fresh. For \(p=5\), entry occurs at 3. For \(p=7\), \(s=5\) is impossible because the strong deadlines already showed 5 never divides an increment: it enters at 3, and two copies are present before 25. This proves that the first entry happens at the first qualifying fresh prime \(s\).

For all the candidate indices needed here, \(c_s=s\) holds when \(s-2\) is composite by the finite McEachen bound. An upper twin with prime predecessor has \(c_s=1\), except at \(s=7\); that exceptional multiplier 9 is irrelevant for \(p\ge5\). The remaining small case \(s=3\) also meets the stated rule. Since \(s=tp-2\) is odd, entry occurs immediately before an odd multiple of \(p\), proving the formula.

## Unrestricted prime labels

For **every prime** \(p\), its first occurrence as a divisor of an increment, if there is one, is an increment **equal to \(p\)** at an index **\(p^k\)**. Equivalently, choose the least \(k\ge1\) for which \(p^k\nmid x_{p^k-1}\). If there is no such exponent, the prime never divides an increment. Otherwise its first occurrence is \(c_{p^k}=p\).

Indeed, \(p\mid c_n\) requires a power of \(p\) in \(n\) still missing from \(x_{n-1}\). By persistence the same power missed its deadline at its own index, where its increment is divisible by \(p\). Hence the first divisible index must be such a power. Its preceding prime-power deadline was met (for \(k=1\), the trivial power is 1), so exactly one copy of \(p\) is missing at this first index. This proves the equivalence even when later composite increments are allowed. [Lean first-occurrence theorem](LcmCompanionPrimes.lean)

Since the last divisible index is \(O(p^{4.5})\), every sufficiently large occurring prime first appears at one of \(p,p^2,p^3,p^4\). For a sufficiently large upper twin, the unconditional exclusion below the cube leaves only \(p^3\) and \(p^4\), if it appears at all. For each individual prime the computable bound \(B(p)\) gives an explicit stopping point for this prime-power test. [Upper-twin bound](A135508PrimeFactorDeadlines.md) · [Computable stopping index](A135508EffectiveSupport.md)

For every \(A>0\), outside \(O_A(P/(\log P)^A)\) prime labels in \([P,2P]\), an occurrence anywhere implies that the first occurrence is at \(c_p\). Such a prime never divides an increment at or beyond \(p^2\), by the density and pointwise bounds. A prime absent from \(x_{p-1}\) has \(c_p=p\); one already present cannot divide any increment below \(p^2\). This proves the claimed first-appearance rule with a quantitative exceptional set. [Proof for large labels](A135508PrimeFactorDeadlines.md)

There is also a counting formula for fixed multiplicities. Fix \(h\ge1\), and let \(M_{2h}(P)\) count primes in \([P,2P]\) occurring exactly \(2h\) times in the entire sequence. Then
\[
 M_{2h}(P)=\#\{P\le p\le2P:p\text{ and }(2h+1)p-2\text{ are prime}\}
             +O_h(P/(\log P)^3).
\]
For any fixed odd multiplicity \(m\), the corresponding count is \(O_{m,A}(P/(\log P)^A)\) for every \(A>0\). Neither conclusion requires an asymptotic formula for prime pairs.

Discard the exceptional labels for permanent absence past \(p^2\) and for the first-entry rule through \((2h+2)p\). Their combined count is \(O_{h,A}(P/(\log P)^A)\). An entry in this range is at the first odd \(tp-2\) that is prime with composite predecessor \(tp-4\). It gives exactly \(t-1\) occurrences in the whole sequence: the small cofactors are stocked, no later multiple below \(p^2\) can contribute, and all later indices have already been excluded. If there is no entry in the range, all \(2h+2\) multiples give occurrences. This also proves the fixed odd-multiplicity bound on choosing an even cutoff larger than that multiplicity. [Quantitative first-entry rule](A135508Density.md)

For \(t=2h+1\), a prime pair \(p,tp-2\) can thus miscount \(M_{2h}(P)\) only if a third linear form is prime. This is either \(tp-4\) or an earlier \(up-2\), for odd \(1\le u<t\). For each fixed triple, the arithmetic large sieve bounds the count by \(O_h(P/(\log P)^3)\). To see this, sieve modulo primes up to \(P^{1/50}\). Apart from the finitely many prime divisors of the nonzero slopes and pairwise determinants, there are three distinct excluded residues. If a small modulus obstructs the entire triple, only finitely many exceptions remain. Otherwise the reciprocal sieve product is \(O_h((\log P)^{-3})\) by Mertens' estimate. The mean log of the sieve divisor is at most \((3+o(1))\log(P^{1/50})\), so at least half the denominator weight lies below \(\sqrt P\), as in the two-linear-form proof. Summing the finitely many triples gives the stated error. [Arithmetic large sieve](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

For any \(m>1\), divisibility \(m\mid c_n\) before \(m\) times its least prime factor forces \(c_m=m\) and divisibility at every intervening multiple of \(m\). This gives a longer paired range at prime multiples and complete occurrence lists for any sufficiently large four-factor label. [Initial-segment proof](A135508InitialSegments.md)

The full list below each square is certified through normalized index \(10^{40}\) for every prime label up to ten billion. An individual-term evaluator also returns any normalized increment through \(10^{20}\) directly from its index. [Ten-billion computation](A135508TenBillion.md)
