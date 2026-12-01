# An arithmetic test for the first composite increment of A135508

For any finite endpoint \(N\), the first composite increment can be found using only primes, valuations and counts of multiples. The test can also decide a candidate prime-power deadline using only primes at least as large as its base minus two. Its predictions agree with A135508 up to and including the first failed deadline. No hypothesis about primes in progressions is needed. The test establishes a finite equivalence and leaves the universal conjecture open. [Executable checker](CheckA135508PrimeColumns.py)

Write \(c_n=n/\gcd(n,x_{n-1})\), where \(x_1=1\) and \(x_n=(2+c_n)x_{n-1}\). For a prime \(p\ge11\), an earlier prime increment \(r\) adds \(v_p(r+2)\) copies of \(p\). An increment equal to 1 or a prime below 11 adds none. Thus the relevant arithmetic relations are \(p\mid r+2\) between primes \(p,r\ge11\).

## Ordering the primes

Process the primes up to \(N\) from largest to smallest, keeping each twin pair together and processing its lower member first. Different twin pairs above 7 are disjoint, since one of three consecutive odd integers spaced by two is a multiple of 3.

Every prime \(r\) that can supply \(p\) precedes \(p\) in this order. Indeed either \(r=p-2\), in which case the pair was reversed, or \(r+2\ge2p\), in which case \(r\) is in a strictly larger block. One numerical rank giving this order is \(R(p)=p+3\) for \(p\equiv2\pmod3\) and \(R(p)=p\) otherwise, with larger ranks first. The strict rank inequality for every transfer is formalized. Consequently the entire calculation for one base \(p\) depends only on primes at least \(p-2\). [Lean transfer order](LcmCompanionPrimes.lean)

## Counting without the original product

For each prime \(p\), define \(S_p(t)\) to be the predicted number of copies of \(p\) supplied through time \(t\). Let \(A_p(t)\) count the indices \(1\le i\le t\) where \(v_p(i)>S_p(i-1)\). Start with \(S_p(0)=0\) and compute
\[
 S_p(t)=\sum_{\substack{11\le r\le t\\ r\ \mathrm{prime},\ p\mid r+2}} v_p(r+2) A_r(t).
\]
All the counts on the right belong to primes already processed. In particular these definitions can be evaluated even if the original sequence has a composite term.

There is also a floor formula for the counts. Put \(U_p(j)=\min\{u\le N:S_p(u)\ge j\}\), taking \(U_p(j)=N\) when the set is empty. With \(Y_j=\min(t,U_p(j))\) one has
\[
 A_p(t)=\sum_{j\ge1,\ p^j\le t}
       \left(\left\lfloor {Y_j\over p^j}\right\rfloor-
             \left\lfloor {Y_j\over p^{j+1}}\right\rfloor\right).
\]
Indeed, at an index with \(v_p(i)=j\) the stock before the index is insufficient exactly through \(i=U_p(j)\), inclusive. Each summand counts the integers having that exact valuation. The checker uses the equivalent procedure of emitting multiples of \(p^{v+1}\) while the stock stays at \(v\).

## The exact deadline

There is a composite increment through \(N\) if and only if at least one pair \(p,k\), with \(p\ge11\) prime, \(k\ge2\) and \(p^k\le N\), satisfies
\[
                      S_p(p^k-1)< k-1 .
\]
The least such \(p^k\) is the first composite index.

To prove this, compare the arithmetic counts with the recurrence in chronological order. Suppose all actual increments before index \(i\) are 1 or prime. By induction the predicted stock at \(i-1\) equals \(v_p(x_{i-1})\) for every \(p\ge11\). At a good index, prime \(r\ge11\) emits exactly when it divides \(c_i\), which at such an index means \(c_i=r\). Its contributions to the next stocks are therefore exactly those in the displayed sum. The induction begins with empty stocks and remains valid for the stock *immediately before* the first bad index. No agreement after a failure is needed.

At a pure power the test inequality is precisely the condition that at least two copies of \(p\) are missing. Every first composite is \(c_{p^k}=p^2\), by the formal first-composite theorem. The known unconditional exclusions for the small primes put its base above 7. Consequently an arithmetic test cannot fail earlier than the first composite, and it fails at the first composite if one exists. Lean checks the equivalence for explicit arithmetic stocks, with the established deadlines for 2, 3, 5 and 7 as hypotheses. It also checks agreement for any implementation satisfying the column update equations. [Formal equivalence](LcmCompanionPrimes.lean) · [Small-prime exclusions](A135508PrimeFactorDeadlines.md)

As a cross-check, the literal integer recurrence through 50,000 produced 12,186 increments equal to primes at least 11. The checker matched the indices of every one and predicted no additional occurrence. A separate run of the prime calculation through 2,000,000 found no failed deadline. These runs validate the implementation inside the previously verified range. [Larger finite certificate](A135508Billion.md)

## A necessary run before a failure

If the first composite occurs at \(p^k\), then
\[
                   c_{j p^{k-1}}=p\qquad(1\le j<p).
\]
The stock through \(p^k-1\) lacks \(p^{k-1}\), so the preceding stock at every one of these multiples also lacks it. Its increment is divisible by \(p\) and is still 1 or prime, forcing equality. The corresponding \(p-1\) multipliers show that \((p+2)^{p-1}\mid x_{p^k-1}\). In particular a fourth-power failure would require over a billion occurrences of one prime label on the multiples of its cube, since its base exceeds a billion. Checking a single different increment on this progression rules out that candidate as the first failure. [Lean progression theorem](LcmCompanionPrimes.lean) · [Fourth-power restrictions](A135508PrimeFactorDeadlines.md)

There are shorter tests for individual cubes and fourth powers using only ordinary prime searches. They give necessary and sufficient conditions at each candidate assuming all preceding increments are good. [Cube and fourth-power tests](A135508CubeAndFourth.md)
