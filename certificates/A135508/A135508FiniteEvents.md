# An unconditional sparse reconstruction at every finite horizon

Fix any horizon \(X\). The normalized A135508 increments through \(X\) can be recovered exactly by recording capped prime arrival times. For every fixed \(H>0\), only \(O_H(X/(\log X)^H)\) of the updates need to read the current recurrence state. The other updates come from ordinary primes with composite predecessor and can be determined in advance. This counts state-dependent updates. The computation also needs a prime table, factorizations, and any requested output. The reconstruction remains exact in the presence of composite increments.

## Construct the exceptional set from the actual prefix

Choose any \(4\le M\le X\) and run the original recurrence through \(M\). For each prime \(7\le q\le X\), let \(K(q)=\lfloor\log_q X\rfloor\), the greatest exponent that any index through \(X\) can contain. Store the arrival times of the first \(K(q)\) copies in the product, counting multiplicity. For a query at \(n\), count the arrivals strictly before \(n\). Subtract them from \(v_q(n)\), with a lower limit of zero, to obtain the exponent in \(c_n\). The small factors 2, 3 and 5 are handled by their known formulas. Only a factor of \(2+c_n\) can create a new arrival. [Capped stock projection](A135508SparseStocks.lean) · [Small-prime formulas](A135508PrimeFactorDeadlines.md)

Compute the set
\[
  E=\{q\text{ prime}:7\le q\le\sqrt X,\ v_q(x_M)<K(q)\}.
\]
At an index \(n>M\) with no divisor in \(E\), no prime in \([7,\sqrt X]\) can divide \(c_n\). Except for the separate even value 2, the increment must therefore be 1 or a single prime \(p>\sqrt X\). Such a prime occurs in its index with exponent one.

Use the following updates after \(M\).

1. At a prime \(s>\max(7,M+2)\) with no member of \(E\) dividing \(s-2\), use \(c_s=s\) when \(s-2\) is composite and \(c_s=1\) when \(s-2\) is prime. These values require no reads of the computed stocks. At other prime indices compute the value from the stocks.
2. At composite indices compute the value from the stocks if a member of \(E\) divides the index, or if the index is a multiple of a prime \(p>\sqrt X\) with some member of \(E\) dividing \(p+2\).
3. At the remaining indices omit the update. The label itself remains available by querying the stored ranks.

For the prime rule, an earlier multiplier divisible by \(s\) must equal \(s\), since before index \(s\) it is at most \(s+1\). Its label must be \(s-2\), which can occur before \(s\) only at its own index. If \(s-2\) is composite and coprime to every member of \(E\), the preceding classification excludes this occurrence. If \(s-2\) is prime, the unconditional twin-prime identity gives \(c_s=1\). [Twin-prime identity](LcmPrimeRepetitions.lean)

At an omitted index with \(c_n=p>\sqrt X\), the index is a proper multiple of \(p\) and \(p\nmid x_{n-1}\), so \(c_p=p\) already supplied \(p+2\). Every prime divisor of that multiplier at most \(\sqrt X\) has attained its cap or belongs to the separately handled small primes, since \(E\) misses \(p+2\). Every larger divisor has cap one and was supplied at \(p\). Labels 1 and 2 have no supplier prime at least 7. Thus no omitted update can change a recorded rank. Induction now justifies evaluating retained indices from the reconstructed array itself.

## Counting the indices that need the recurrence

For the asymptotic estimate take \(M=\lceil X^{199/200}\rceil\). The previous unconditional prime-supply theorem gives all but a set of primes of reciprocal sum \(O_A((\log M)^{-A})\) at least \(4\log_2(2M)\) copies by \(\lfloor M/2\rfloor\), throughout \(q\le M^{0.505}\). For sufficiently large \(X\), this range contains \(q\le\sqrt X\), and the number of copies exceeds every \(K(q)\). Hence \(\sum_{q\in E}1/q\ll_A(\log X)^{-A}\). The algorithm always uses the observed set \(E\); this theorem bounds its size. [Baker–Harman supply estimate and derivation](A135508Density.md)

Multiples of members of \(E\) contribute at most \(X\sum_{q\in E}1/q\) indices. Primes \(s\) with \(q\mid s-2\) contribute the same order, since \(q\le\sqrt X\). For each \(q\in E\), primes \(p>\sqrt X\) with \(q\mid p+2\) are among the integers \(tq-2\); since \(q\ge7\), their reciprocal sum is \(O((\log X)/q)\) by the harmonic sum. Their multiples thus contribute \(O(X\log X\sum_{q\in E}1/q)\). Taking \(A>H+1\) suffices. The prefix of length \(M\) is itself \(o(X/(\log X)^H)\) for every fixed \(H\). At most \(\pi(X)\) ordinary prime updates are needed in addition.

## Reproduction

The Python verifier compares every increment and every recorded arrival time against an independent full-exponent recurrence. At horizon 1,000,000 it recovered the same 19,105 arrival times for all four cutoffs.

| Cutoff | Deficient primes | Later ordinary prime updates | Later state-dependent updates |
| ---: | ---: | ---: | ---: |
| 4 | 165 | 15,748 | 896,513 |
| 3,000 | 81 | 59,596 | 215,072 |
| 20,000 | 9 | 67,467 | 17,909 |
| 100,000 | 0 | 61,961 | 0 |

Run `python3 CheckA135508FiniteEvents.py 1000000 --cutoff 20000`. The finite computation and its correctness proof apply with any cutoff in the stated range. [Verifier](CheckA135508FiniteEvents.py)
