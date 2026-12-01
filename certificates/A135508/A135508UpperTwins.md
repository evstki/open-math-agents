# Why the upper prime of a twin pair never occurs in A135508, except 7

Let \(x_1=1\), \(c_n=n/\gcd(n,x_{n-1})\), and \(x_n=x_{n-1}(2+c_n)\) for \(n\ge2\). The OEIS sequence is \(a(n)=c_{n+1}\). If \(p-2,p\) are both prime and \(p\ne7\), then **no increment \(c_n\) is divisible by \(p\)**. At the exception \(c_7=7\). This proves the permanent upper-twin exclusion asked in Cloitre’s Remark 6.9 as a corollary of the Dirichlet GRH theorem reported by Alpöge. The separate assertion that every increment is 1 or prime remains open. [Cloitre, Remark 6.9](https://arxiv.org/html/2510.18891) · [OEIS A135508](https://oeis.org/A135508)

The analytic input is the least-prime bound \(P(a,Q)\le(\varphi(Q)\log Q)^2\) for every reduced residue class modulo \(Q>3\), under Dirichlet GRH. The Lean community’s external development states the required zero-location theorem for every Dirichlet character. The proof below applies that result and the published least-prime bound. Our local verification covers the recurrence lemmas and the small numerical cases. [Lamzouri, Li and Soundararajan, Corollary 1.2](https://arxiv.org/pdf/1309.3595) · [Alpöge’s announcement](https://alpo.ge/remark.pdf) · [Exact external theorem statements](https://github.com/leanprover-community/riemann-hypothesis#theorem-statements)

## Two copies from a single prime

Suppose \(r>5\) is prime and either \(r\equiv2\pmod3\) or \(r\equiv7\pmod{15}\). Then \(c_r=c_{2r}=r\). Indeed, let \(\ell=3\) in the first case and \(\ell=5\) in the second. We have \(\ell\mid r-2\) and \(\ell\mid x_4=60\). If \(r\) entered the cumulative product at \(j<2r\), then \(r\mid 2+c_j\), and \(1\le c_j\le j\) leaves only \(c_j=r-2\) or \(c_j=2r-2\). In the first case \(r-2\mid j\) and \(j\ge5\). Therefore \(\ell\mid\gcd(j,x_{j-1})\), giving \(j\ge\ell(r-2)>2r-1\). In the second case \(c_j\mid j\) forces \(j=2r-2\); the even product \(x_{j-1}\) then forces \(c_j\le j/2\). Thus \(r\nmid x_{2r-1}\), proving both equalities. [Lean companion and doubling lemmas](LcmPrimeRepetitions.lean) · [Doubling for every prime](LcmPrimeDoubling.lean)

## A bound for every cube and higher power

For every odd prime \(p\) and \(k\ge3\), we show that \(p^k\mid x_{p^k-1}\). For \(p\ge5\) choose primes \(r\equiv2\pmod3,\ r\equiv-2\pmod p\); for \(p=3\) choose \(r\equiv7\pmod{15}\). Each such \(r>5\) supplies at least two copies by \(2r\). Distinct primes and their doubles give separate indices.

For \(p\ge4096\), adjoining the odd residue classes modulo \(2^{k-1}\) yields \(2^{k-2}\) reduced classes modulo \(Q=3p2^{k-1}\). Each supplies a prime \(r\le(\varphi(Q)\log Q)^2\). At \(k=3\) twice this bound is below \(p^3\), since \(32\log^2(12p)<p\). This holds at 4096 using \(\log(49152)<11\), and \(p/\log^2(12p)\) increases thereafter. On increasing \(k\) by one, twice the least-prime bound grows by a factor less than 16, while \(p^k\) grows by at least 4096. Thus at least \(2^{k-1}\ge k\) copies arrive in time.

For \(5\le p<4096\) and \(k\ge8\), take \(D\) to be the smallest power of two at least \(k\). Its \(D/2\) odd classes provide at least \(k\) copies. Now \(Q=3pD<6pk\), \(\varphi(Q)=(p-1)D<2pk\). All the doubled primes lie below \(p^k\) because
\[
                    8k^2\log^2(6pk)<p^{k-2}.
\]
At \(p=5,k=8\) use \(\log240<5.5\) and \(8\cdot64\cdot5.5^2<5^6\). The ratio of the right side to the left increases with \(p\). On increasing \(k\), the left side grows by a factor at most \(((k+1)/k)^4<2\), using the decrease of \(\log(6pk)/k\), while the right side grows by at least five.

The class search for small \(p\) can select a prime at most 5 only when \(p=7\) and the prime is 5. Discard it. The explicit prime 47 has \(47+2=7^2\) and supplies four copies at 47 and 94. If 47 was already selected, it supplies two more than the count of two assigned to it; otherwise add it. Either way this compensates for discarding 5, and \(94<7^3\).

For \(p=3, k\ge13\) use the same \(D\) with modulus \(15D<30k\). Its totient is \(4D<8k\). The doubled primes precede \(3^k\) since \(128k^2\log^2(30k)<3^k\). At \(k=13\) this follows from \(\log390<6\), and the same ratio argument applies.

For the remaining primes \(5\le p<4096\), check exponents 3 through 7 using the first four companion primes. For 3, the first six companions suffice for exponents 2 through 12. Count \(v_p(r+2)\) at each of the two indices strictly below the deadline. The standard-library checker uses trial division through the integer square root. It verifies all 2,821 deadlines with 2,254 prime witnesses counted separately for each base. The largest witness is 700,307. [Run the finite verification](CheckA135508SmallCubes.py)

## Excluding every multiple of the upper twin

For upper twin \(p>7\), the lower twin \(r=p-2\) is \(2\bmod3\). It supplies one copy of \(p\) before \(p\) and two before \(p^2\). For \(p=5\), the multiplier at 3 supplies 5 before its own index, and the multiplier at 23 is 25. Thus for every eligible \(p\) we have \(p^k\mid x_{p^k-1}\) for **all** \(k\ge1\). If \(p\mid n\), let \(k=v_p(n)\). As \(p^k\le n\), the cumulative product before \(n\) contains at least these \(k\) factors; the quotient \(c_n=n/\gcd(n,x_{n-1})\) contains none. If \(p\nmid n\), divisibility is impossible since \(c_n\mid n\). This completes the proof at every index. [Lean upper-twin exclusion from the higher deadlines](A135508UpperTwins.lean) · [Formal deadline implication](LcmCompanionPrimes.lean)
