# Reconstructing A135508 from the first two copies of each prime

For every normalized index through \(10^{20}\), updates at primes \(p\ge7\) and their doubles suffice to recover every increment of A135508. The data recorded for each prime are the arrival times of its first two copies in the product. This finite statement is unconditional. Assuming Dirichlet GRH, adding the squares and the balanced products of two primes described below, and their doubles, gives an exact algorithm for the entire sequence, including after any hypothetical composite increment. [Verified range](A135508TenBillion.md) · [Higher-power deadlines under GRH](A135508UnderGRH.md)

## Reading a label

Write \(T_j(p)\) for the first index at which \(p^j\mid x_n\); both copies can arrive at the same index. For \(p\ge7\) and \(v_p(n)=e\in\{1,2\}\), the exponent of \(p\) in \(c_n=n/\gcd(n,x_{n-1})\) is
\[
     \max\big(0,e-\#\{j\in\{1,2\}:T_j(p)<n\}\big).
\]
For \(e\ge3\) the strong deadline at \(p^e\) gives exponent zero. These higher deadlines hold under GRH, and the required exclusions through the finite cutoff follow from the range certificates. The only other prime factors of increments are 3 at index 3 and 2 at the powers of two with odd exponent. [Divisibility thresholds](A135508InitialSegments.md) · [Prime-factor deadlines](A135508PrimeFactorDeadlines.md)

At a retained index \(n\), compute \(d=c_n\) from the ranks strictly before \(n\). Factor \(d+2\) and record newly arrived copies until each prime's list has length two. An index carrying the third or any later occurrence of a label \(d\) can be skipped. For each prime dividing \(d+2\), two earlier occurrences have already supplied at least two copies. This applies when the earlier multipliers contain repeated prime factors as well. The Lean projection lemma proves the saturation step for any cap and any set of retained indices satisfying the coverage condition. [Projection lemma](A135508SparseStocks.lean)

## Which indices to visit

If a prime label \(d\ge7\) is fresh at its own index, its first two occurrences are at \(d,2d\) by prime doubling and the fact that the label divides the index. If it is absent at its own index, then \(d\mid x_{d-1}\). Under GRH an increment divisible by \(d\) thereafter must occur at a multiple of \(d^2\) no later than \(T_2(d)\). Such an increment cannot be composite, since every prime divisor of a composite increment is absent from the preceding product. Conversely, every multiple of \(d^2\) up to \(T_2(d)\) has an increment divisible by \(d\). Thus a delayed prime label starts at \(d^2\), with its second occurrence at \(2d^2\) if there is one. [Prime doubling](LcmPrimeDoubling.lean) · [Two thresholds and semiprime occurrence theorem](A135508InitialSegments.md)

Every composite label under GRH is a semiprime \(m=rs\) with \(r\le s\) prime, and its occurrences form an initial segment of the multiples of \(m\). Its first two possible occurrences are therefore \(m,2m\). An occurring mixed label satisfies \(s\le4r\log^2(3r)\). Moreover, when \(r\le10^{10}\), two copies have arrived before \(r^2\). This excludes delayed prime labels with such a base, and excludes semiprime labels with such a least factor since their first occurrence would require that factor to be absent at \(rs\ge r^2\).

Consequently visit \(u,2u\) for primes \(u\ge7\), for \(u=r^2\) with \(r>10^{10}\) prime, and for \(u=rs\) with primes \(10^{10}<r<s\le4r\log^2(3r)\). No search for the first counterexample is needed to justify the update rule. Up to \(10^{20}\), the unconditional 1-or-prime theorem excludes all composite labels, and its square certificates exclude every possible delayed prime there. This yields the prime-and-double algorithm on that prefix.

## Number of candidate updates

The primes and their doubles contribute \(\pi(X)+\pi(X/2)+O(1)\) distinct indices through \(X\). Squares and their doubles add \(O(\sqrt X)\). For a balanced product in \([Y,2Y]\), its smaller factor belongs to \([c\sqrt Y/\log Y,\sqrt{2Y}]\) for an absolute \(c>0\). For each such prime \(r\), Chebyshev's bound gives \(O(Y/(r\log Y))\) possible complementary primes. The range for \(r\) spans \(O(\log\log Y)\) dyadic intervals, each with reciprocal-prime sum \(O(1/\log Y)\). Summing over dyadic \(Y\) and including doubles gives \(O(X\log\log X/\log^2 X)\) extra candidates. The total under GRH is therefore asymptotic to \(3X/(2\log X)\). This counts updates. Producing all \(X\) output values still takes at least \(X\) operations.

Run `python3 CheckA135508SparseStocks.py 1000000` for the unconditional prefix algorithm. It visited 120,030 indices and recovered all 999,999 increments from index 2 onward. The full prime-exponent recurrence independently supplied the same 29,804 arrival times across 18,905 primes. The option `--all-semiprimes` retains every product of two primes at least 7 and its double as additional candidates, giving 303,349 visited indices and identical ranks. [Executable comparison](CheckA135508SparseStocks.py)

At an arbitrary finite horizon, a separate unconditional algorithm reconstructs all increments from ordinary prime updates and a set of state-dependent updates of size \(O_H(X/(\log X)^H)\) for every fixed \(H>0\). [Finite-horizon reconstruction](A135508FiniteEvents.md)
