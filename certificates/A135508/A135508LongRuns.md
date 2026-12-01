# Many prime labels with long initial occurrence lists in A135508

Write \(c_n=n/\gcd(n,x_{n-1})=a(n-1)\) and \(x_n=(2+c_n)x_{n-1}\), with \(x_1=1\). Fix a reduced arithmetic progression \(a\bmod m\) and \(0<\varepsilon<1/2\). For every sufficiently large \(X\), **at least \(X^{1-\varepsilon}\) distinct primes** \(q\equiv a\pmod m\) exceed \(X^{1-\varepsilon}\) and satisfy
\[
 c_q=c_{2q}=\cdots=c_{Kq}=q,\qquad Kq\le X,
 \qquad K\gg_{m,\varepsilon}
 \frac{\log X\,\log_2 X\,\log_4 X}{\log_3 X}.
\]
Here \(\log_j\) denotes the \(j\)-fold natural logarithm. In particular these lists grow faster than \(\log q\). All the displayed occurrences are at normalized indices at most \(X\); the theorem gives a lower bound on each label's total multiplicity. The proof uses unconditional estimates for primes.

## A long gap gives one reduced progression for the labels

Set \(z=\lfloor\alpha\log X\rfloor\), with \(\alpha=\varepsilon/16\), and let \(P(z)\) be the product of the primes up to \(z\). Write \(Y(z)\) for the largest number of consecutive integers sharing a prime factor with \(P(z)\). Start immediately after a reduced residue \(b\) preceding a longest such interval. Then \(\gcd(b,P(z))=1\) and every \(b+i\), \(1\le i\le Y(z)\), has a prime factor at most \(z\). Ford, Green, Konyagin, Maynard and Tao prove \(Y(z)\gg z\log z\log_3 z/\log_2 z\). We use their bound for **Jacobsthal’s function**, which ensures the factors are small. [Long gaps between primes, equations (1.2) and (1.3)](https://arxiv.org/pdf/1412.5029)

Take \(F=2m\) and \(K=\min(\lfloor Y(z)/F\rfloor,\lfloor z^2\rfloor)\). For every \(1\le t\le K\), choose a prime \(\ell\le z\) dividing \(b+Ft\). Since \(b\) is a unit modulo \(\ell\), this prime is coprime to \(F\), in particular odd. Define one class for \(q\) by
\[
 q\equiv a\pmod m,\qquad
 q\equiv-2F b^{-1}\pmod\ell
 \quad(\ell\le z\ \text{prime},\ \ell\nmid 2m).
\]
The Chinese remainder theorem gives a reduced class modulo
\(M=m\prod_{\ell\le z,\ \ell\nmid2m}\ell\). For each \(t\) its chosen factor satisfies \(tq\equiv2\pmod\ell\). The spacing \(F\) ensures that the obligatory class modulo \(m\) and the prime 2 consume none of the covering factors.

## Why these primes occur at every one of their first K multiples

Put \(H=\lceil\log(2K)/\log 2\rceil+1\). By a time \(N\ll(K\log(2K))^8\), the cumulative product contains \(\ell^H\) for **every** prime \(\ell\le 2K\). To see this for \(\ell\ge5\), take a power of two \(D\) with \(4H+4\le D<8H+8\). Combine all its odd residue classes with \(r\equiv2\pmod3,\ r\equiv-2\pmod\ell\). For \(\ell=3\) use \(r\equiv7\pmod{15}\) instead. These are distinct reduced classes modulo \(3\ell D\) or \(15D\), respectively. Maynard's Theorem 3.2 produces a prime in each class at or before the eighth power of its modulus for all sufficiently large moduli. All moduli here grow with \(K\). Discarding primes at most 5 leaves at least \(H\) distinct witnesses. Each gives \(c_r=r\), hence one factor of \(\ell\) at index \(r\). For 2, the elementary induction \(2^h\mid x_{2^h}\) suffices: if the previous stock at \(2^h\) contains exactly \(h-1\) factors of 2, the increment there is 2 and its multiplier is 4. Taking the maximum over the primes proves the bound for \(N\). [Maynard, Theorem 3.2](https://doi.org/10.4064/aa157-3-3) · [Elementary proof for the two companion progressions](A135508UpperTwins.md)

For large \(X\), \(K\ge z\) and \(N+4<q\) whenever \(q>X^{1-\varepsilon}\). Suppose \(q\) entered the product by index \(Kq\), through \(2+c_j=tq\). We have \(1\le t\le K\) since \(j\le Kq\) and \(c_j\le j\). Also \(j\ge q-2\). The chosen \(\ell\mid tq-2=c_j\) already has \(\ell^H\) in \(x_{j-1}\). Since \(\ell\) survives division by \(\gcd(j,x_{j-1})\), the index \(j\) has more factors of \(\ell\) than the preceding product. That gcd must therefore contain \(\ell^H>2K\). On the other hand it equals \(j/c_j\le Kq/(q-2)\le2K\), a contradiction. Thus \(q\nmid x_{Kq}\). Every \(k\le K\) divides \(x_N\), since its prime powers are among those just stocked. Now \(\gcd(kq,x_{kq-1})=k\), so \(c_{kq}=q\). [Lean proof of the recurrence implication](A135508GapCover.lean)

## Counting labels inside the index bound

The prime number theorem gives \(M=X^{\alpha+o(1)}\). Set \(U=X/z^2\); then \(U\ge M^8\) for large \(X\). Applied to our single reduced class, Maynard’s unconditional lower bound gives
\[
 \pi(U;M,R)\gg\frac{\log M}{\sqrt M}\frac{U}{\varphi(M)\log U}
 \ \ge\ X^{1-3\alpha/2+o(1)}
\]
up to an absolute constant. Discarding the primes at most \(X^{1-\varepsilon}\) leaves at least \(X^{1-\varepsilon}\) primes, since \(3\alpha/2<\varepsilon\). For each remaining prime, \(Kq\le z^2U=X\). The bound on \(Y(z)\) gives the asserted lower bound on \(K\) with this choice of \(z\). [Maynard, Theorem 3.2](https://doi.org/10.4064/aa157-3-3)

An alternative choice \(z=\lfloor\log X/\sqrt{\log_2 X}\rfloor\) gives **\(X^{1-o(1)}\) distinct labels** with at least
\[
 \gg_m \log X\,\sqrt{\log_2 X}\,\frac{\log_4 X}{\log_3 X}
\]
occurrences before index \(X\). Indeed \(M=\exp((1+o(1))z)\) and the count through \(U\) is at least \(X\exp(-(3/2+o(1))z)\). Discarding labels at most \(X\exp(-2z)\) therefore preserves this order on the logarithmic scale. [Earlier density and repetition bounds](A135508Density.md)

## Requiring the predecessor to have no small prime factor

Suppose also \(\gcd(a-2,m)=1\), the necessary compatibility condition. For fixed \(0<\gamma<1/2\), put \(w=(\log_2 X)^\gamma\). There are at least \(X^{1-\varepsilon}\) labels in the same progression whose predecessor \(q-2\) is **composite with every prime factor exceeding \(w\)** and whose initial list has length
\[
 K\gg_{m,\varepsilon,\gamma}\log X\,(\log_2 X)^{1-2\gamma}
                  \frac{\log_4 X}{\log_3 X}.
\]
In particular the length still exceeds every fixed multiple of \(\log X\) for sufficiently large \(X\).

Use the same \(b\) but take \(F=2mu\) with \(u\ge1\) chosen so that \(b+2mu\) is coprime to \(P(w)\). Primes dividing \(2m\) already do not divide \(b\). For each remaining prime up to \(w\), exactly one residue of \(u\) is forbidden. By the Chinese remainder theorem the test for \(u\) is a translate of the test for coprimality to the product of those remaining primes. Iwaniec's bound for Jacobsthal's function gives an allowed \(u\ll w^2\). For a divisor of \(P(w)\), its maximal gap is at most that for \(P(w)\) itself. [Iwaniec, On the problem of Jacobsthal](https://doi.org/10.1515/dema-1978-0121) · [Primorial form of the bound](https://arxiv.org/pdf/1412.5029)

For primes \(\ell\le z\) dividing \(F\) but not \(m\), choose \(q\equiv1\pmod\ell\); none can divide \(b+Ft\). At the other primes outside \(m\) keep the original class. For odd \(\ell\le w\) coprime to \(F\), the relation \(q\equiv2\pmod\ell\) would imply \(\ell\mid b+F\), excluded by the choice of \(u\). The conditions on \(m\) and the unused primes exclude all the remaining small factors. On the other hand the cover at \(t=1\) supplies a proper prime factor of \(q-2\) at most \(z\). The modulus still has logarithm \((1+o(1))z\); the count of labels is unchanged and the loss in length is at most a constant times \(w^2\).

## Two explicit prime labels

A 973-digit prime occurs at each of its first **4,096** multiples, and a 3,243-digit prime occurs at each of its first **16,384** multiples. Both are given exactly in the accompanying verifier as \(q=k2^e+1\). Their total multiplicities beyond the displayed initial lists have not been computed. [Standard-library verifier and exact integers](CheckA135508LongRuns.py)

| Initial multiples | Digits in the prime | \(e\) | Largest prime used to cover multipliers | Stock verified by index |
| ---: | ---: | ---: | ---: | ---: |
| 4,096 | 973 | 1,625 | 1,151 | 445,853 |
| 16,384 | 3,243 | 5,393 | 3,793 | 1,722,377 |

In both cases \(k\) is odd, \(0<k<2^e\), and the verifier checks \(3^{(q-1)/2}\equiv-1\pmod q\). For every prime factor of \(q\) the multiplicative order of 3 then has 2-part \(2^e\). Each factor is therefore at least \(2^e+1>\sqrt q\), proving primality. For each odd \(t\le K\), the verifier checks \(tq\equiv2\pmod\ell\) for a prime \(\ell\) in the indicated range; for even \(t\), use 2. Companion primes certified by trial division supply all the requisite powers, including those for every cofactor through \(K\). The finite implication proved above gives the terms.

Run `python3 CheckA135508LongRuns.py --audit-stock` for an independent calculation. This replays the original recurrence to the two stated stock indices, keeping the exact prime exponents of its cumulative product. It then verifies the cofactor and covering conditions by integer divisibility and gcds. Both replays matched. Add `--show-prime` to print the prime labels in decimal.

## Several consecutive prime labels repeating together

Fix \(h\ge2\), a reduced progression \(a\bmod m\), and an integer \(K\ge1\). There are infinitely many strings of \(h\) **consecutive primes in the full list of primes**, all in that progression, for which every label occurs at all its first \(K\) multiples. For each fixed \(h,m\), the diameter of these strings can be bounded, as \(K\to\infty\), by
\[
 \exp\!\left(O_{h,m}\!\left(\frac{K\log_2 K}{\log K\,\log_3 K}\right)\right).
\]
The labels can grow without bound while their diameter stays below this bound. This is a fixed-\(K\) statement. The preceding counting theorem addresses lengths that grow with the size of the labels.

Indeed, choose \(z\) of size \(A_m K\log_2 K/(\log K\,\log_3 K)\) with \(A_m\) sufficiently large. The primorial gap bound gives \(Y(z)\ge2mK\). The construction above with \(F=2m\) gives one reduced class \(R\bmod M\), \(\log M=O_m(z)\), in which all sufficiently large prime labels have the required \(K\) occurrences. For the finitely many small \(K\), simply increase \(z\).

Let \(k\) be large enough for \(h\) in the theorem of Banks, Freiberg and Turnage-Butterbaugh. Apply their Theorem 1 with \(g=M\) and the offsets \(b_i=R+iMk!\), \(1\le i\le k\). They are all coprime to \(M\). The shifts form an admissible tuple: at primes up to \(k\) the offsets agree modulo the prime, and at larger primes there are fewer shifts than residue classes. The theorem supplies a fixed subset of \(h\) shifts which, after infinitely many translations by multiples of \(M\), are consecutive primes. Their diameter is at most \(k\,k!M\), giving the bound. [Banks, Freiberg and Turnage-Butterbaugh, Theorem 1](https://arxiv.org/pdf/1311.7003) · [Primorial covering bound](https://arxiv.org/pdf/1412.5029)
