# Repeated primes in OEIS A135508

For every positive integer $C$ and every bound $L$, infinitely many primes $q$ satisfy all three conditions below.

- $q\equiv1\pmod 3$.
- $q-2$ is composite and every prime factor of $q-2$ exceeds $L$.
- The sequence takes the value $q$ at every index $q-1,2q-1,\ldots,Cq-1$.

More generally, inside every reduced arithmetic progression there is a reduced subprogression in which all sufficiently large primes have a composite predecessor $q-2$ and all $C$ repetitions. Dirichlet’s theorem supplies arbitrarily large primes in each such subprogression. [Standalone Lean certificate](LcmPrimeRepetitions.lean)

## Why the prime keeps recurring

Write $x(n)$ for the cumulative product in the question. At step $n\ge2$ its multiplier is $2+c(n)$, where $c(n)=n/\gcd(n,x(n-1))=a(n-1)$. Suppose $q$ enters $x$ by time $Cq$. Some multiplier then equals $tq$, with $1\le t\le C+1$. Its index is $n=g(tq-2)$, with $g=\gcd(n,x(n-1))$. For sufficiently large $q$, the bound $n\le Cq$ gives $g\le2C$.

Choose a large factorial $H!$ and, for each $t$, a prime $\ell_t$ dividing $tH!-1$. Every $\ell_t$ exceeds $H$. Requiring $q\equiv 2H!\pmod{\ell_t}$ makes $\ell_t$ divide $tq-2$. By the earlier prime-entry theorem, all these finitely many primes already divide $x(n-1)$ once $q$ is sufficiently large. Hence $\ell_t$ divides $g$, contradicting $g\le2C$. This establishes $q\nmid x(Cq)$. Taking $H$ at least as large as the requested progression modulus allows the new congruences to be combined with the original one. [Earlier prime-entry proof](https://github.com/alchemist2014/a135508-mceachen-lean/blob/10dae2298ad3c0d12cd4de0dfa7a2c744349916f/A135508Research.lean)

The certificate also shows that every positive integer eventually divides $x(n)$. In particular, by the time the progression argument is applied, $C!$ divides $x(q-1)$. At index $kq$, for $1\le k\le C$, the gcd with the preceding product is therefore exactly $k$. Dividing $kq$ by this gcd gives the claimed value $q$.

For the lower bound on the factors of $q-2$, begin in the progression $q\equiv1\pmod{(L+3)!}$. No prime at most $L$ divides $q-2$, while the blocker for $t=1$ gives a proper prime factor. The unrestricted McEachen conjecture asks for the first of these occurrences for **every** prime with $q-2$ nonprime. That universal case remains open. [Registered statement](https://lefttosolve.com/p/OeisA135508.conjecture)

A quantitative argument gives these repetitions for a set of primes of relative density one, allowing the number of repetitions to grow as \(o(\log q)\). It also gives an unconditional density-one estimate for the terms equal to 1 or prime. [Density theorem and proof](A135508Density.md)

For each sufficiently large endpoint, a long-gap construction gives at least \(X^{1-\varepsilon}\) primes with superlogarithmic initial lists. Two explicit labels have at least 4,096 and 16,384 occurrences, respectively. [Long runs and explicit certificates](A135508LongRuns.md)
