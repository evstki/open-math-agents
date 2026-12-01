# The mean and positive moments of A135508

Write \(c_n=a(n-1)\) for the normalized A135508 increment, starting at \(n=2\). Its mean up to \(X\) is asymptotic to \((\pi^2/12)X/\log X\). More generally, for each fixed real \(s>0\),
\[
   \sum_{2\le n\le X} c_n^s
     \sim \frac{\zeta(1+s)}{1+s}\frac{X^{1+s}}{\log X}.
\]
These are unconditional asymptotics. The proof needs only the earlier Bombieri–Vinogradov bounds for this recurrence. It allows composite increments at unknown indices. [Density and repetition estimates](A135508Density.md)

## Contribution from each cofactor

At an index with prime label \(p=c_n\), write \(n=kp\). For each fixed \(k\), all but \(O_k(Y/\log^2Y)\) primes in \([Y,2Y]\) satisfy \(c_{kp}=p\). By dyadic summation, partial summation, and the prime number theorem,
\[
  \sum_{p\le X/k,\ c_{kp}=p}p^s
   \sim \frac{k^{-1-s}}{1+s}\frac{X^{1+s}}{\log X}.
\]
Different values of \(k\) select disjoint indices since an index has only one label.

It remains to justify the infinite sum. Unit labels contribute at most \(X\). The earlier estimate bounds the number of composite labels by \(O(X(\log\log X/\log X)^2)\), hence their weight is \(o(X^{1+s}/\log X)\) since \(c_n\le n\). Indices with a prime label at most \(\sqrt X\) contribute at most \(X^{1+s/2}\). For larger primes we have \(k\le\sqrt X\). Chebyshev's bound gives, uniformly in this range,
\[
  \sum_{\sqrt X<p\le X/k}p^s
       \ll_s (X/k)^{1+s}/\log X.
\]
After division by \(X^{1+s}/\log X\), the contribution of the remaining \(k>K\) is \(O_s(K^{-s})\). This proves the formula by first fixing \(K\), then taking it to infinity. In particular, if indices receive weight proportional to \(c_n^s\), the limiting probability of cofactor \(n/c_n=k\) is \(k^{-1-s}/\zeta(1+s)\). For the ordinary sum, indices with \(c_n=n\) account for a fraction \(6/\pi^2\).

## Arithmetic progressions

Fix a modulus \(h\ge1\), a residue \(b\) and \(g=\gcd(b,h)\). Restricting the same sum to indices \(n\equiv b\pmod h\) gives
\[
  \sum_{\substack{2\le n\le X\\ n\equiv b\bmod h}}c_n^s
   \sim \frac{\zeta(1+s)}{1+s}
     \frac{g^{-1-s}}{\varphi(h/g)}
     \prod_{\ell\mid h/g,\ \ell\ {\rm prime}}(1-\ell^{-1-s})
     \frac{X^{1+s}}{\log X}.
\]
Indeed, apart from the finitely many prime labels dividing \(h\), the congruence \(kp\equiv b\pmod h\) requires \(\gcd(k,h)=g\). For every such \(k\) it selects one reduced prime class modulo \(h/g\). Apply the fixed-modulus prime number theorem in that class. The same exceptional-prime and tail bounds apply on the restricted set. The sum over \(k=gj\) with \(\gcd(j,h/g)=1\) supplies the Euler factors. As an example, even indices account for one quarter of the ordinary sum, and odd indices account for three quarters.

## Large terms at fixed distances

For fixed \(0<u<1\), the number of indices \(n\le X\) with \(c_n>uX\) is asymptotic to
\[
 \frac{X}{\log X}\sum_{1\le k<1/u}(1/k-u).
\]
A prime label then lies in \((uX,X/k]\), with only finitely many possible cofactors. Apply the fixed-column estimate on these intervals and discard the \(o(X/\log X)\) composite exceptions.

Fix a positive shift \(d\). The number of indices with both \(c_n>uX\) and \(c_{n+d}>uX\) is \(o(X/\log X)\). After removing composite exceptions, the two indices satisfy \(n=kp\), \(n+d=jq\) for primes \(p,q\) and bounded \(k,j\). For fixed \(k,j\), choose a solution of \(kp-jq=-d\) if there is one. All solutions form a one-parameter progression, and the two linear forms for \(p,q\) have nonzero determinant since \(d\ne0\). The two-form upper-bound sieve gives \(O_{u,d}(X/\log^2 X)\) prime pairs. A form with a fixed prime divisor only permits boundedly many large-prime solutions. [Two-linear-form sieve bound](A135508Density.md)

As a consequence, for fixed \(v,w>0\),
\[
 \sum_{2\le n\le X} c_n^v c_{n+d}^w
       =o\!\left(X^{1+v+w}/\log X\right).
\]
On the simultaneous-large set use \(c_n,c_{n+d}\le X+d\). On its complement take \(0<\delta<\min(v,w)\) and bound each product by \((uX)^\delta\max(c_n,c_{n+d})^{v+w-\delta}\). The moment formula bounds the resulting normalized sum by \(O_{v,w,d}(u^\delta)\). Taking \(u\) to zero proves the claim.

## Exact finite checks

| \(X\) | \(\sum_{n=2}^X c_n\) | \(\sum_{n=2}^X c_n^2\) |
| ---: | ---: | ---: |
| 10,000 | 7,307,328 | 38,136,624,404 |
| 100,000 | 607,004,731 | 31,359,689,631,287 |
| 1,000,000 | 51,850,660,741 | 26,637,388,111,288,805 |

A direct recurrence calculation kept the prime valuations of the cumulative product. A separate calculation counted the initial multiples of each prime label using the proved finite occurrence formula. Both calculations agreed on the two moments and the four ordinary sums for indices modulo four at all three endpoints. Run `python3 CheckA135508Moments.py 10000 100000 1000000` to reproduce the column calculation. The sieve uses memory linear in the largest requested index. [Prime-column program](CheckA135508Moments.py) · [Finite occurrence formula](A135508TenBillion.md)
