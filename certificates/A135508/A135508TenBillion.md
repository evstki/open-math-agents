# An individual-term formula through normalized index \(10^{20}\)

Write \(c_n=a(n-1)=n/\gcd(n,x_{n-1})\) for A135508. Every \(c_n\) through \(10^{20}\) is 1 or prime. For all **455,052,509 prime labels from 5 through ten billion**, the occurrence list below the label’s square is complete through \(10^{27}\). In this range 27,412,678 of these labels never appear. The following finite results use no analytic hypothesis on Dirichlet L-functions. [Square verifier](CheckA135508SquareRange.cpp) · [Earlier finite and permanent certificates](A135508LogarithmicCertificates.md)

## The additional square certificates

For each prime \(10^9<p\le10^{10}\), the verifier finds the smallest odd \(t\) for which \(r=tp-2\) is prime and \(r\equiv2\pmod3\). It checks \(2t<p\). The earlier unconditional lemmas give \(c_r=c_{2r}=r\), supplying two factors of \(p\) before its square. [Companion and doubling identities](LcmPrimeDoubling.lean)

| Base interval | Primes | Largest first witness \(r\) | Largest \(t\) | First base attaining it |
| --- | ---: | ---: | ---: | ---: |
| \((10^9,2\cdot10^9]\) | 47,374,753 | 1,316,731,405,349 | 833 | 1,541,614,601 |
| \((2\cdot10^9,10^{10}]\) | 356,830,224 | 9,237,051,904,343 | 955 | 9,672,305,659 |

The 404,204,977 new bases have cubes larger than \(10^{27}\). Every smaller base above ten million already has four copies before its square and hence covers all exponents through four, with fifth power exceeding \(10^{35}\). The base primes up to ten million already have all their stronger deadlines from the square onward. Thus every odd prime meets every strong deadline at a power \(p^k\le10^{20}\), \(k\ge2\). A composite value at \(n\le10^{20}\) would miss a weaker deadline at one of these powers, since its least factor is at most \(10^{10}\). The two-adic formula handles even increments. For the unbounded prime-index consequence, every prime \(s\) whose composite predecessor \(s-2\) has a factor at most ten billion satisfies \(c_s=s\), by the same transfer argument as in the earlier certificate. [Earlier range proof](A135508Billion.md) · [Lean deadline lemmas](LcmCompanionPrimes.lean)

For the new bases, no \(p\) divides an increment from \(p^2\) through \(p^3-1\). Below its own square the old first-entry formula now applies to each of them. The absent labels are exactly the upper members of twin pairs except 7. A separate segmented sieve counted 455,052,511 primes and 27,412,679 twin pairs with both endpoints at most ten billion. The maximum multipliers in the table concern the restricted residue class used to establish a bound. The exact occurrence formula considers every eligible residue. [First-entry formula](A135508PrimeOccurrences.md)

To reproduce the two rows, compile `CheckA135508SquareRange.cpp` with 64-bit FLINT, then run it with endpoints `1000000000 2000000000` and `2000000000 10000000000`. The independent implementation uses a full odd-number sieve and the first twelve prime Miller–Rabin bases. It reproduced all four entries in both rows. Its explicit cutoff \(10^{14}\) lies within their proved deterministic range. [Independent verifier](VerifyA135508SquareRange.cpp) · [Sorenson and Webster](https://arxiv.org/abs/1509.00864) · [FLINT guarantees](https://flintlib.org/doc/guide/correctness/guarantees.html)

## How to evaluate one term

For \(2\le n\le10^{20}\), use these rules in order.

1. If \(n=2^{2j+1}\), return 2. If \(n=3\), return 3.
2. Let \(p\) be the largest prime divisor of \(n\). If \(p<7\) or \(p^2\le n\), return 1.
3. Put \(k=n/p\). If some odd \(1\le t\le k\) gives a prime \(s=tp-2\) with composite \(s-2\), return 1. Otherwise return \(p\).

Every odd prime \(p\ge7\) dividing an increment in this prefix must satisfy \(n<p^2\): at or beyond its square one copy is already stocked and every higher valuation in this range is covered by its own deadline. Thus \(p>\sqrt n\) and it is uniquely the largest prime factor. Before its square a multiple of \(p\) has only one copy in the index. The increment therefore equals \(p\) until the first multiplier divisible by \(p\), inclusive of the entry index itself. Such an entry must have prime label \(s=tp-2\). Since \(s\) itself occurs in the prefix, its first occurrence is at its own index: otherwise an occurrence at or beyond \(s^2\) would be required, and the strong deadlines exclude it. At a candidate \(s\ge5\) the finite prime-index test is \(c_s=s\) exactly when \(s-2\) is composite, with the sole exception \(s=7\), which cannot supply \(p\ge7\). Finally \(s<n\) is equivalent to \(t\le k\). Prime 5 never occurs and 3 occurs only at 3. [Prime-occurrence proof](A135508PrimeOccurrences.md) · [Two-adic formula, Proposition 6.5](https://arxiv.org/html/2510.18891)

The evaluator uses python-flint for factorization and primality. For example, `python3 EvaluateA135508.py 99999999999999999989 100000000000000000000` gives the prime 99,999,999,999,999,999,989 and 1, respectively. A direct comparison against the original cumulative-product recurrence agreed at every normalized index from 2 through 100,000. [Individual-term evaluator](EvaluateA135508.py)

## Two complete individual lists beyond one billion

The prime 1,336,549,603 occurs exactly 404 times in the entire sequence, ending at normalized index 539,966,039,612. The prime 9,801,248,593 occurs exactly 524 times, ending at index 5,135,854,262,732. In each case the occurrences are the stated initial multiples. These two all-index counts use the unconditional logarithmic certificate and the finite prime-only prefix. They make no assumption on zeros of Dirichlet L-functions. [Individual-label verifier](CheckA135508LabelSupport.py) · [Logarithmic certificate proof](A135508LogarithmicCertificates.md)

| Label | Required exponent | Distinct companions | Largest companion | Upper bound on last divisible index |
| ---: | ---: | ---: | ---: | ---: |
| 1,336,549,603 | 956 | 478 | 38,221,308,996,989 | 657,582,404,676 |
| 9,801,248,593 | 1,040 | 520 | 334,742,043,196,727 | 5,704,326,681,126 |

Both upper bounds lie in the verified prefix. Independent deterministic Miller–Rabin enumeration also matched the first-entry multipliers, the number of companions and the largest companion for each label. To reproduce the certificates, run `python3 CheckA135508LabelSupport.py 1336549603 9801248593` with python-flint installed.
