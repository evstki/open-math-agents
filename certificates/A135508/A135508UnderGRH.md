# A135508 under the generalized Riemann hypothesis

Assume GRH for Dirichlet L-functions. Then every upper member of a twin-prime pair, except 7, is absent from every increment of A135508. In fact it never divides an increment. Every composite increment, if one exists, has exactly two prime factors counted with multiplicity. The first would occur at a prime square. The main 1-or-prime conjecture remains open even under this reduction. [Cloitre, Remark 6.9](https://arxiv.org/html/2510.18891) · [Unconditional results and recurrence definitions](A135508PrimeFactorDeadlines.md)

The external theorem needed here is GRH for Dirichlet characters of every modulus. Levent Alpöge announced a formal proof in November 2026. The Lean community project lists the exact critical-strip statement as `LFunction_eq_zero_re` and describes its independent-kernel comparator. Taking that theorem as input discharges the GRH assumption in the deductions below. Our local Lean checks cover the recurrence lemmas; this project did not rebuild the external GRH development or formalize the analytic least-prime estimate. [Alpöge’s announcement](https://alpo.ge/remark.pdf) · [Lean community statements and verification specification](https://github.com/leanprover-community/riemann-hypothesis#theorem-statements)

The same input gives explicit initial occurrence lists and multiplicities for all possible composite values and a longer paired range at prime multiples. [Composite occurrence lists and paired range](A135508InitialSegments.md)

A short proof of permanent upper-twin exclusion now needs only 2,821 small deadlines checked by trial division. It also supplies all the higher-power deadlines used below. [Upper-twin proof and small checker](A135508UpperTwins.md)

## A supply of factors before every cube and higher power

Write \(c_n=n/\gcd(n,x_{n-1})\) and \(x_n=(2+c_n)x_{n-1}\), with \(x_1=1\). For every odd prime \(p\) and \(k\ge3\), we claim
\[
p^k\mid x_{p^k-1}.
\]
The unconditional verifier and its analytic tail already cover \(p\le100{,}000\). For larger \(p\) put \(Q=3p2^{k-1}\). Pair each odd residue modulo \(2^{k-1}\) with \(r\equiv2\pmod3\) and \(r\equiv-2\pmod p\). The Chinese remainder theorem gives \(2^{k-2}\) different reduced classes modulo \(Q\). Under GRH each contains a prime \(r\le(\varphi(Q)\log Q)^2\). Each is greater than 5 because \(p\mid r+2\). Hence \(c_r=c_{2r}=r\), supplying two factors of \(p\). The odd prime indices are distinct, as are their doubles, so the total is at least \(2^{k-1}\ge k\). [Lamzouri, Li and Soundararajan, Corollary 1.2](https://arxiv.org/pdf/1309.3595) · [Doubling identity](LcmPrimeDoubling.lean)

All these factors arrive before \(p^k\). At \(k=3\) it suffices that \(32\log^2(12p)<p\), since \(\varphi(12p)=4(p-1)\). This holds at \(p=100{,}000\) using \(\log(1{,}200{,}000)<15\), and \(p/\log^2(12p)\) increases thereafter. On increasing \(k\) by one, the upper bound \(2(\varphi(Q)\log Q)^2\) increases by a factor less than 16, whereas the power threshold increases by a factor of \(p\). This proves the claim without any assumption about earlier increments being prime.

## Consequences for occurrences and composites

* Let \(p>100{,}000\) be the upper member of a twin pair. The lower twin \(s=p-2\) has \(c_s=c_{2s}=s\). This supplies one copy of \(p\) before \(p\) and two before \(p^2\). The higher deadlines proved above exclude \(p\) as a factor at every index. Smaller eligible upper twins were already treated unconditionally. The exception 7 occurs at \(c_7\). [Linear and square deadlines](LcmCompanionPrimes.lean) · [Lower-twin lemma](LcmPrimeRepetitions.lean)
* For every prime label from 5 through ten billion the previously computed occurrence list now holds at **every** index under GRH. The finite checker already met the square deadline for every such prime. The higher deadlines exclude later divisibility, so the same first-entry calculation applies. [Occurrence formula](A135508PrimeOccurrences.md)
* Suppose \(p\) is the least prime divisor of a composite \(c_n\). Unconditionally \(p>100{,}000\). Put \(e=v_p(x_{n-1})\). The deadline lemma gives \(p^{e+2}\le n\) and \(p^{e+1}\nmid x_{p^{e+2}-1}\). The higher deadlines rule out \(e\ge1\), so \(p\) is still absent at \(n-1\). In particular \(n<p^3\), since the least companion in the progression \(2\bmod3,-2\bmod p\) occurs strictly before \(p^3\) by the cube estimate above. Thus \(p^2\le c_n\le n<p^3\), forcing exactly two prime factors. The unconditional first-composite theorem then places a first failure at \(n=p^{e+2}=p^2\), with \(c_n=p^2\). [Deadline lemmas](LcmCompanionPrimes.lean)

## An equivalent question involving only ordinary primes

Under GRH, the conjecture that every increment is 1 or prime is equivalent to the following statement: for every prime \(p>10^{10}\) there is a positive odd integer \(t\le p\) such that \(s=tp-2\) is prime and \(s-2\) is composite. This condition has no reference to the recurrence. The implication from the recurrence conjecture to the prime condition is unconditional.

Indeed, assume the recurrence conjecture. At the square the increment cannot be \(p^2\), so \(p\) enters before \(p^2\). Its first entry comes from a multiplier \(2+c_j=tp\), where \(s=c_j\) is prime, \(s\le j<p^2\), and \(t\) is odd. If \(s\ge p\), an earlier factor of \(s\) in \(x_{s-1}\) would force \(s^2\mid j\), impossible. Thus \(c_s=s\). If \(s<p\) then \(s=p-2\) and the lower-twin lemma also gives \(c_s=s\). For these large \(s\), a prime predecessor \(s-2\) would be the lower twin and would have supplied \(s\) before its own index \(s\). Hence \(s-2\) is composite.

Conversely, let \(n\) be the first failure. Under GRH it is a square \(p^2\) with \(p>10^{10}\) by the unconditional finite verification. Take the prime \(s\) from the stated condition. It lies below \(n\), and \(c_s=s\): any earlier multiplier divisible by \(s\) would have to equal \(s\), giving the composite increment \(s-2\) before the first failure. The multiplier \(2+c_s=tp\) now puts \(p\) into \(x_{p^2-1}\), contradicting \(c_{p^2}=p^2\). [Finite verification](A135508TenBillion.md)

## The complete list for a prime once its own square has been checked

Fix \(p\ge11\) prime and assume that every increment **strictly before** \(p^2\) is 1 or prime. Form the set
\[
 W_p=\{s<p^2:s\text{ prime},\ p\mid s+2,\ s-2\text{ composite}\}.
\]
If this set is empty, the very next square gives \(c_{p^2}=p^2\). If it is nonempty, let \(s=tp-2\) be its smallest member. Then the **entire infinite sequence** has the label \(p\) exactly at
\[
 p,2p,\ldots,(t-1)p,
\]
possibly with the single additional index \(p^2\). This additional occurrence happens exactly when \(W_p=\{s\}\), \(2s>p^2\), and \(p^2\nmid s+2\). No subsequent composite, even a hypothetical failure for some other prime, changes the list. The total multiplicity has odd parity precisely in that additional-square case.

Indeed, every prime in \(W_p\) occurs at its own index since its predecessor is composite and the prefix is good. A prime with prime predecessor is an upper twin, permanently absent apart from 7, and 7 cannot supply \(p\). Hence every supplier in the prefix has label in \(W_p\) and the first supplier is its least member at its own index. Before this entry the multiples of \(p\) are exactly the stated occurrences. The doubling identity gives another copy of \(p\) by index \(2s<2p^2\). Beyond the first entry, a divisible index must be a multiple of \(p^2\); beyond the second, the higher deadlines eliminate every index. Thus the only candidate left is \(p^2\). It carries label \(p\) precisely when exactly one copy arrived before the square. A second member of \(W_p\), a second occurrence at \(2s<p^2\), or \(p^2\mid s+2\) supplies another copy. If all three are absent, there is only one possible supplier and none of its later multiples is below the square. This proves necessity and sufficiency. [Two-threshold equivalence](A135508InitialSegments.md) · [Doubling lemma](LcmPrimeDoubling.lean)

In particular, under the global 1-or-prime conjecture the displayed ordinary-prime test gives the complete list for every prime. Under Dirichlet GRH alone, the least prime with empty \(W_p\), if one exists, is exactly the base of the first composite increment. This follows by applying the local description at the first square failure and at each preceding prime square. The verified range gives two copies before the square for every prime through ten billion. [Finite certificates and individual-term evaluator](A135508TenBillion.md)

Lean verifies the finite equivalence between a good prefix and the ordinary-prime condition at every remaining square, given the small-base and higher-power deadlines. The equivalence applies to the first failed square as well. [Formal square criterion](A135508SquareCriterion.lean)

For McEachen's registered prime-index conjecture, the cube deadline excludes every composite predecessor except a product of two distinct primes. A separate finite-prefix sieve detects exactly the first failure under the same analytic hypothesis. [Prime-square obstruction and sieve](A135508McEachenFailures.md)

The first two copies of each prime also suffice to reconstruct the full recurrence, with asymptotically \(3X/(2\log X)\) candidate updates through index \(X\). [Event indices, proof and verifier](A135508SparseStocks.md)
