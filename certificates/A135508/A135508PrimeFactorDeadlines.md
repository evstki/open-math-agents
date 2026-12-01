# Prime factors that can be excluded from A135508

For the normalized increment \(c_n=a(n-1)=n/\gcd(n,x_{n-1})\) of OEIS A135508:

* Every \(c_n\) through \(n=10^{20}\) is 1 or prime. [Finite range proof](A135508TenBillion.md)
* McEachen’s equality \(c_q=q\) holds for every prime \(q\) such that \(q-2\) is composite and has a prime factor at most ten billion. This includes every eligible prime through \(10^{20}\), and applies without an upper bound on \(q\).
* At any index, a composite increment would have least prime factor exceeding one hundred million. Every smaller base prime has its complete list strictly below its own square, and that initial range has prime-only nonunit increments. [Permanent range certificate](A135508LogarithmicCertificates.md)
* For **all 440,311 upper members \(p\le100{,}000{,}000\) of twin-prime pairs apart from 7**, no increment anywhere is divisible by \(p\). This proves the proposed permanent exclusion separately for each of these primes. For larger labels the same exclusion holds outside a set containing at most \(O_A(P/(\log P)^A)\) primes in \([P,2P]\) for every fixed \(A>0\). This exception count is measured against all primes, without assuming any lower bound on the number of twin-prime pairs.
* Every sufficiently large index has an increment with at most four prime factors counted with multiplicity. This last assertion is pointwise and does not use a density estimate.

The finite computation tests deadlines at prime powers. [Extension through the quintillionth normalized index](A135508Billion.md) The all-index bounds use explicit estimates for primes in arithmetic progressions. [Exact finite verifier](CheckA135508PrimeFactors.py) · [Lean deadline lemmas](LcmCompanionPrimes.lean) · [Density argument](A135508Density.md) · [Cloitre, Remark 6.9 on permanent twin-prime exclusion](https://arxiv.org/html/2510.18891)

The finite one-witness result for base primes up to one million was already checked in the upstream project. The first computation below extends that range to ten million and checks subsequent powers for the increment and permanent-exclusion statements. [Earlier upstream reduction and credited proofs](https://github.com/lefttosolve2/open-math-agents/blob/91e79f3ad4abaa8e89694a749ec7986d77b6017a/reductions/OeisA135508.conjecture.R1.H2.R1.H1.R1.lean)

## Two sufficient conditions before each prime power

The cumulative product satisfies \(x_1=1\) and \(x_n=x_{n-1}(2+c_n)\). Let \(p\) be the least prime factor of a composite \(c_n\), and let \(e=v_p(\gcd(n,x_{n-1}))\). Because \(p\mid c_n\), we have \(e=v_p(x_{n-1})\). Also \(c_n\ge p^2\), so \(n\ge p^{e+2}\). Thus the divisibility
\[
 p^{k-1}\mid x_{p^k-1}\quad(2\le k,\ p^k\le n)
\]
rules out \(p\) as the least prime factor of a composite at \(n\): set \(k=e+2\) and use persistence of divisibility. For the stronger conclusion that \(p\) never divides an increment, it suffices to have \(p^k\mid x_{p^k-1}\) at each power, including \(k=1\). If \(p\mid c_n\), then \(p^{e+1}\mid n\), and the deadline with \(k=e+1\) contradicts \(e=v_p(x_{n-1})\). Both implications are formalized in Lean. [Certificate](LcmCompanionPrimes.lean)

For \(p\ge5\), each prime \(r\ne5\) with \(r\equiv2\pmod3\) and \(r\equiv-2\pmod p\) contributes a factor \(p\) to \(x_r\), since \(c_r=r\). Different primes give separate contributions. For \(p=5\) we count the initial factor of 5 in \(x_3=20\) as well. If \(p>7\) is an upper twin, the prime \(p-2\) itself gives the first contribution before \(p\). For 3 use \(3\mid x_4\), the multiplier 9 at index 7, and all later primes congruent to 7 modulo 15. For the prime 2, the unconditional two-adic formula shows that any even increment equals 2. [Earlier transfer lemmas](LcmPrimeRepetitions.lean) · [Cloitre, Proposition 6.5](https://arxiv.org/html/2510.18891)

## Finite verification and the infinite tail

For each prime \(5\le p\le10^7\), the verifier enumerates the primes above in order by testing \(r=tp-2\), with \(t\) odd and \(tp\equiv1\pmod3\). It proves primality by a sieve or exact trial division. It checks every required weaker deadline with \(p^k\le 10^{14}\). There are 664,577 base primes in this range. Every one has an entry before \(p^2\), and the largest of the first witnesses used is 4,018,957,673. A composite \(c_n\) through the stated endpoint would have a least prime factor at most \(\sqrt n\le10^7\), which proves the previous \(10^{14}\) endpoint used to certify the new witnesses. The exceptional small prime indices 2 and 3 give increments 2 and 3 directly. If \(p\le10^7\) is the least prime factor of a composite \(q-2\), then \(p^2\le q-2\) and \(p\mid x_{q-3}\). The prime-entry lemma therefore forces \(c_q=q\).

For \(p\le33{,}333\), set \(m=3p\), \(h=\varphi(m)=2(p-1)\) for \(p\ge5\). For 3 use \(m=15\), \(h=8\). Put
\[
 T=2^{\max(34,\lceil h/40\rceil)}.
\]
The algorithm checks every stronger deadline through \(T\) from the square onward for every base prime in the range, using each fresh companion at both its own index and twice that index. For the upper twins it also has the initial deadline at the prime itself. The largest additional twin companion it used is 72,357,161. [Complete occurrence lists](A135508PrimeOccurrences.md)

For \(y\ge T\) and the required reduced residue class \(a\pmod m\), Bennett, Martin, O’Bryant and Rechnitzer give
\[
 \theta(y;m,a)\ge y/h-y/(160\log y)\ge y/(2h).
\]
Indeed \(3\le m\le10^5\), \(y\ge8\cdot10^9\), and \(\log y\ge h/80\). Therefore the number of contributing primes up to \(y\) is at least \(y/(2h\log y)-2\), allowing for the finite early exceptions. This exceeds \(2\log y\): at \(y=2^{34}\) one has \(\log y<24\) and \(h\le66{,}664\), and \(y/(\log y)^2\) is increasing there and thereafter. For each remaining prime power \(p^k>T\), take \(y=p^k-1\ge T\). Since \(p\ge3\), \(k\le2\log y\), so even the stronger deadline is met. This finishes the permanent exclusion for the 514 eligible upper twins through 33,333. [Bennett et al., explicit prime-distribution bound](https://arxiv.org/abs/1802.00085)

## Extending the all-index result through 100,000

For each prime \(33{,}333<p\le100{,}000\), put \(h=p-1\) and \(W=3\cdot5\cdot7\cdot11=1155\). Direct iteration gives \(W\mid x_{53}\). Consequently any prime \(r\ge57\) with \(\gcd(r-2,W)>1\) has \(c_r=r\), by the transfer lemma. When also \(r\equiv-2\pmod p\), its multiplier contributes a copy of \(p\). [Transfer lemma](LcmPrimeRepetitions.lean)

Set
\[
 T_p=2^{\max(40,\lceil h/32\rceil,10\lceil\log_2(Wp)\rceil)}.
\]
For \(y\ge T_p\), we have \(\log y\ge h/48\) and \(\log(y/(Wp))\ge (9/10)\log y\). The explicit lower bound for \(\theta(y;p,-2)\), divided by \(\log y\), therefore counts at least \(7y/(10h\log y)\) primes in the full progression. [Bennett et al., Theorem 1.2](https://arxiv.org/abs/1802.00085)

Among the reduced classes modulo \(W\), the fraction missing every residue \(2\) at the four prime factors is \((1/2)(3/4)(5/6)(9/10)=9/32\). Each such class paired with \(-2\pmod p\) gives one reduced class modulo \(Wp\). The Brun–Titchmarsh inequality bounds the count in each by \(2y/(\varphi(Wp)\log(y/(Wp)))\). Summing over the unwanted classes subtracts at most \(5y/(8h\log y)\). Discarding primes below 57 also covers the prime divisors of \(W\). This leaves at least
\[
 \frac{3y}{40h\log y}-60 > 2\log y
\]
contributing primes. For the strict inequality divide by \(\log y\), use the increase of \(y/(\log y)^2\) from \(2^{40}\) onward, \(h<10^5\), and \(26<\log(2^{40})<28\). At \(y=p^k-1\ge T_p\) this supplies at least \(k\) copies before the deadline. [Montgomery and Vaughan, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

For powers below the analytic threshold, let \(e\) be the largest exponent with \(p^e\le T_p\). For each base the exact checker finds \(\lceil e/2\rceil\) distinct prime companions \(r\equiv2\pmod3\) with \(2r<10^{14}\). Each supplies two copies, so the resulting stock covers all powers between \(10^{14}\) and \(T_p\). The ordinary deadline check covers every earlier power starting at the square. The largest companion needed for this extension was 409,263,161. This proves the claimed all-index bounds for all 9,590 prime labels from 5 through 100,000. [Exact verifier](CheckA135508PrimeFactors.py)

## Pointwise bounds at arbitrary indices

Let \(L=4.5\). Meng gives \(P(a,m)\ll m^L\) when the modulus has bounded cubic part. Every modulus below is squarefree: the auxiliary prime is chosen distinct from 3 and the base prime, and for the base 3 it is also distinct from 5. There is a constant \(\gamma>0\) so that, at every sufficiently large \(n\), **no odd prime \(p\le\gamma n^{1/L}\) divides \(c_n\)**. Here is how to obtain enough separate contributing primes without assuming equidistribution for an individual large modulus. [Meng, theorem on moduli with bounded cubic part](https://arxiv.org/pdf/1010.3544)

For \(5\le p\le n^{1/(2L)}\), take a prime \(s\asymp\log n\) greater than \(4\log_2 n\), different from \(p\), using Bertrand’s postulate twice if needed. Combine the two companion congruences modulo \(3p\) with all nonzero residues modulo \(s\). The least primes in the resulting disjoint classes are all \(O((ps)^L)=O(\sqrt n(\log n)^L)<n\). Even discarding 5 leaves more than \(\log_2 n\) copies of \(p\) before the index. The same construction with modulus 15 counts copies of 3.

For \(n^{1/(2L)}<p\le\gamma n^{1/L}\), fix instead a prime \(s>2L+4\). It is distinct from \(p\) for large \(n\). Choose \(\gamma\) small enough that \(C(3sp)^L<n\). The same construction yields more than \(2L\) contributing primes, while \(v_p(n)<2L\). This proves the pointwise assertion. Five odd factors exceeding \(\gamma n^{1/4.5}\) have product greater than \(n\) for all sufficiently large \(n\). Since \(c_n\mid n\) and an even increment equals 2, at most four factors can occur.

Finally fix a dyadic prime-label range \([P,2P]\). The Baker–Harman argument in the density note, with modulus scale \(P\) and prime-counting endpoint \(y\asymp P^{1/0.51}\), shows that all but \(O_A(P/(\log P)^A)\) of its primes receive at least six copies by time \(y<P^2-1\). For any such large prime \(p\), this covers all indices from \(p^2\) through \((p/\gamma)^L\), since their \(p\)-adic valuation is at most six. Beyond that point the pointwise assertion applies. Thus \(p\) divides no increment at any index \(n\ge p^2\). For an upper twin other than 7, the earlier twin contribution already excludes it at every multiple of \(p\) below \(p^2\). This proves the exceptional-set estimate for permanent exclusion. [Proof of the supply estimate](A135508Density.md)

## The shape of a first composite

Checking only the prime-power indices through a prescribed endpoint is equivalent to checking every index. More precisely, if \(n\) is the first index with composite increment, then **\(n=p^k\) and \(c_n=p^2\)** for the same prime \(p\) and some \(k\ge2\). In the deadline proof, \(m=p^{e+2}\le n\) is itself an index with \(p^2\mid c_m\), because \(p^{e+1}\nmid x_{m-1}\). Minimality forces \(m=n\). If \(c_n>p^2\), then \(n=\gcd(n,x_{n-1})c_n>p^{e+2}\), a contradiction. [Lean equivalence and first-composite theorem](LcmCompanionPrimes.lean)

The exponent \(k=3\) is impossible. The following doubling identity is useful in its own right:
\[
 c_{2s}=c_s\qquad\text{for every prime }s\ge5.
\]
If \(s\) is already present before \(s\), both increments are 1 since 2 also divides the running product. If \(s\) is absent and \(s\ge7\), an entry before \(2s\) would require a multiplier \(s\) or \(2s\). The first requires \(c_j=s-2\) at index \(j=g(s-2)\) with \(g\le2\). Absence at \(s-1\) implies that \(s-2\) and \(x_{s-3}\) have a common odd divisor: otherwise the multiplier at \(s-2\) would already equal \(s\). The common divisor divides \(g\), a contradiction. A multiplier \(2s\) would require \(c_j=2s-2\) at \(j=2s-2\), impossible since the index and the preceding product are both even. The case \(s=5\) is direct. [Lean doubling identity](LcmPrimeDoubling.lean)

Suppose \(p^3\) were the first failure. The finite bound already gives \(p\ge11\). At \(p^2\), the increment was 1 or prime, so \(p\mid x_{p^2-1}\). Some earlier multiplier therefore has the form \(2+s\) divisible by \(p\), with \(s=c_j\) at an index \(j<p^2\). The value \(s\) is prime since all previous increments were 1 or prime, and \(p>3\) rules out 1. We claim \(c_s=s\). If \(s=p-2\), use the unconditional lower-twin lemma. Otherwise \(s\ge p\), and if \(s\) already divided \(x_{s-1}\), its appearance in \(c_j\) would force \(s^2\mid j\), impossible since \(j<p^2\le s^2\). Doubling now gives two distinct multipliers \(2+s\) at \(s\) and \(2s<p^3\). Hence \(p^2\mid x_{p^3-1}\), and the cube increment divides \(p\). [Lean cube-deadline proof](LcmPrimeDoubling.lean)

At sufficiently large candidate indices the pointwise lower bound for \(p\) also rules out \(k\ge5\): divisibility would force \(p^k\ll p^{4.5}\). The only possible exponents for a sufficiently large first counterexample are therefore **2 and 4**. This argument supplies no numerical boundary for its asymptotic conclusion. The independent computation covers every index through \(10^{18}\).

More generally, any uniform least-prime exponent strictly below 4 for squarefree moduli leaves only square indices as sufficiently large first failures. The same proof gives \(n\ll p^L\), which excludes \(k\ge4\), and the unconditional doubling argument already excludes cubes. Naslund’s October 2026 preprint reports \(L=3.99\) for all moduli. Using that preprint would therefore give the asymptotic square-only conclusion. Its full analytic proof has not been checked here. The finite verification above and the reduction to squares and fourth powers use the older inputs. [Naslund, Theorem 1.1 and formalization scope](https://hexagonmath.org/2610.00018v1)

## What a fourth-power failure would require

Suppose \(p^4\) is the first composite index. The two-companion certificate through one billion gives \(p>10^9\). The first-composite theorem yields \(c_{p^4}=p^2\), so \(v_p(x_{p^4-1})=2\). There is **exactly one** prime \(s<p^4\) with \(p\mid s+2\) and \(s-2\) composite. Moreover \(s<p^2\), both \(s\) and \(3s-2\) are prime with composite predecessors, and \(p^2\nmid s+2\).

To see existence, the earlier increment at \(p^2\) was 1 or prime, so some multiplier \(2+c_j\), \(j<p^2\), supplied \(p\). Its increment \(s=c_j\) is prime. If \(s\ge p\), its occurrence before \(p^2\le s^2\) implies freshness at \(s\): an earlier copy would force \(s^2\mid j\). The only smaller candidate is the lower twin \(p-2\), which is fresh. For these large \(s\), a prime predecessor would itself be a fresh lower twin and contradict freshness of \(s\). This proves existence with \(s-2\) composite.

At \(s\) and \(2s<p^4\) the multiplier is \(s+2\). These two multipliers account for both copies of the prime divisor. Any other qualifying prime \(r<p^4\) would be fresh because its predecessor lies before the first failure, and its own odd prime index differs from both existing indices. This proves uniqueness and \(v_p(s+2)=1\).

If \(s\) stayed absent from the product through index \(4s-1\), the four increments at \(s,2s,3s,4s\) would all equal \(s\): every cofactor from 1 through 4 divides \(x_4=60\). All are before \(p^4\). Thus \(s\) entered by \(4s-1\). Its entry multiplier must be \(ts\) with odd \(t=1\) or 3, since all earlier increments are 1 or prime and an even increment can only be 2. The case \(t=1\) would require the composite increment \(s-2\). In the other case \(w=3s-2\) must be prime. Its occurrence before \(4s<w^2\) implies that it is fresh, so \(w-2\) is composite by the same lower-twin argument. This gives an ordinary-prime test that rules out the fourth-power case whenever the stated pattern fails.

## Unconditional bounds for upper twin primes

For every upper twin \(p>7\), we have \(p\nmid c_n\) at every index below \(p^3\). Indeed \(s=p-2\) supplies one copy before \(p\) and a second at \(2s<p^2\). The index valuations below the cube never exceed two. The small prime 5 was treated separately. [Lower-twin and doubling identities](LcmPrimeDoubling.lean)

There is also a fixed congruence class in which **every sufficiently large upper twin is permanently excluded** without GRH. Take \(p\equiv1\pmod{35}\) and put \(s=p-2\). We prove that every \(c_{js}=s\) for \(1\le j\le6\) when \(s\ge59\). If \(s\) entered by \(6s\), its entry would occur at \(i=g(ts-2)\) with \(g=\gcd(i,x_{i-1})\), \(i\le6s\), and odd \(t\in\{1,3,5\}\). Here \(c_i=ts-2\) is odd because the only even increment is 2. At \(t=1\), the lower twin satisfies \(s\equiv2\pmod3\). Since \(3\mid c_i\) and \(9\mid x_{i-1}\), we must have \(9\mid g\), contrary to \(g\le6\). At \(t=3\), the congruence \(s\equiv-1\pmod5\) gives \(5\mid c_i\), so \(5\mid g\), contrary to \(g\le2\). At \(t=5\), use \(s\equiv-1\pmod7\) and \(7\mid x_{47}\) to get \(7\mid g\), whereas \(g=1\). Thus \(s\nmid x_{6s}\). Each cofactor from 1 through 6 divides \(x_4=60\), so the asserted six increments follow.

Consequently \(p^6\mid x_{6s}\), with \(6s<p^2\), and \(p\mid x_s\) before the linear deadline. This excludes \(p\) below \(p^7\). For all sufficiently large \(p\) the unconditional last-index bound \(O(p^{4.5})\) is smaller than \(p^7\), giving permanent exclusion in this class. This assertion is uniform over the indicated twin pairs and requires no estimate for how many such pairs exist.

With the \(O(p^{4.5})\) bound it is enough to get four copies before \(p^2\). In particular **every sufficiently large upper twin \(p\equiv1\pmod5\) is permanently excluded**. Through \(4s-1\) the same argument needs only \(t=1,3\). In the second case \(g=1\) while \(5\mid3s-2\) and \(5\mid x_4\). Thus \(s\) occurs at its first four multiples and supplies four copies of \(p\). These exclude \(p\) below \(p^5\), and the last-index bound is smaller than \(p^5\) for sufficiently large \(p\).

More generally the same conclusion holds for sufficiently large upper twins whenever \(3p-8\) is composite with a prime factor at most one billion. At \(t=3\), the necessary increment would be \(c_w=w\) at \(w=3s-2=3p-8\). The least factor \(\ell\) of \(w\) has \(\ell^2\le w\) and \(\ell\le10^9\). The checked square deadline puts \(\ell\) in \(x_{w-1}\), ruling this out. [Billion-base computation](A135508Billion.md)

Under GRH the higher deadlines admit explicit bounds for every odd prime. This removes the congruence condition for upper twins and reduces the 1-or-prime conjecture to a question about ordinary primes below the square. [Conditional proof](A135508UnderGRH.md)

## Consecutive pairs of repetitions

There is a constant \(b>0\) such that, for every sufficiently large prime \(q\) and \(2j\le b q^{1/4.5}\),
\[
 c_{(2j-1)q}=c_{2jq}\in\{1,q\}.
\]
In this range the pairs equal to \(q\) form an initial segment, possibly empty.

Put \(C=\lfloor bq^{1/L}\rfloor\), \(L=4.5\), and choose \(b\) sufficiently small. The pointwise construction applied at scale \(q/2\) stocks in \(x_{\lfloor q/2\rfloor}\) a power exceeding \(2C\) of every prime \(\ell\le2C\). For small odd primes the construction supplied more than \(\log_2(q/2)\) copies. For the larger odd primes it supplied more than \(2L\) copies of primes exceeding \((q/2)^{1/(2L)}\). For 2 use the two-adic formula. In particular every \(k\le C\) divides this product.

If \(q\) first enters through a multiplier \(tq\) at an index \(i\le Cq\), put \(d=tq-2\). Then \(i=gd\), where \(g=\gcd(i,x_{i-1})\le2C\). The integer \(d\ge q-2\) is odd, since the only even increment is 2. Thus \(t\) is odd. If \(d\) and \(x_{d-1}\) had a common prime factor \(\ell\), this prime would divide \(g\), hence \(\ell\le2C\). Because \(\ell\mid c_i\), its entire power in \(x_{i-1}\) divides \(g\), but that power exceeds \(2C\). Thus \(c_d=d\), so \(q\) enters already at \(d=tq-2\). Minimality gives \(i=d\).

At each earlier multiple \(kq\), the increment is \(q\) since \(k\) is stocked and \(q\) is absent. At subsequent multiples through \(Cq\), it is 1 since both \(k\) and \(q\) are stocked and coprime. A transition at \(tq-2\) with odd \(t\) occurs before an odd multiple, leaving each consecutive pair intact. If there is no entry in the range, all pairs equal \(q\). The analytic estimate for the growing range is a written proof. The first pair for every prime \(q\ge5\) is also formalized in Lean.

At any putative first failure \(p^k\), every preceding positive multiple of \(p^{k-1}\) has increment exactly \(p\). An arithmetic test can now recover the first failed deadline through any finite endpoint by processing prime labels in descending twin-prime blocks. [Proof and checker](A135508PrimeColumns.md)

For any \(m>1\), divisibility \(m\mid c_n\) before \(m\) times its least prime factor forces \(c_m=m\) and divisibility at every intervening multiple of \(m\). This gives a longer paired range at prime multiples and complete occurrence lists for any sufficiently large four-factor label. [Initial-segment proof](A135508InitialSegments.md)
