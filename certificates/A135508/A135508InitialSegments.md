# When an A135508 label occurs at consecutive multiples

Write \(c_n=n/\gcd(n,x_{n-1})\) for the normalized A135508 increment, with \(x_1=1\) and \(x_n=(2+c_n)x_{n-1}\). For any integer \(m>1\), let \(p\) be its least prime factor. If \(m\mid c_n\) and \(n<mp\), then
\[
              c_m=m,\qquad m\mid c_{jm}\quad(1\le j\le n/m).
\]
This holds before or after any hypothetical first composite increment.

Indeed, put \(g=\gcd(x_{n-1},n)\). If any prime \(r\mid m\) already divided \(x_{n-1}\), it would divide \(g\), since \(m\mid c_n\mid n\). Thus \(rm\mid g c_n=n\), contradicting \(n<mp\le mr\). Every prime divisor of \(m\) is therefore absent from the preceding product. The same holds at every earlier index. At a multiple of \(m\) this gives \(m\mid c_{jm}\); at \(m\) itself it gives equality. [Lean initial-segment theorem](LcmCompanionPrimes.lean)

More generally, for any \(2\le d<n\) whose prime factors all divide \(m\), the same absence gives \(c_d=d\), hence \(2+d\mid x_d\mid x_{n-1}\). In particular \(\gcd(2+d,m)=1\). This rules out a short-index occurrence whenever a prime divisor of \(m\) divides \(2+d\) for such a \(d\). [Lean result for indices supported on the same primes](LcmCompanionPrimes.lean)

## Longer pairs of prime repetitions

There is an absolute \(b>0\) such that, for every sufficiently large prime \(q\) and every \(2j\le b q^{2/7}\),
\[
                 c_{(2j-1)q}=c_{2jq}\in\{1,q\}.
\]
The pairs equal to \(q\) form an initial segment. The previous unconditional proof gave the exponent \(2/9\). The new exponent follows by applying the prime-factor bound at the actual index of a prospective entry. [Pointwise bound and earlier pairing theorem](A135508PrimeFactorDeadlines.md)

In detail, for sufficiently large \(i\), every odd prime factor of \(c_i\) exceeds \(\gamma i^{2/9}\) for an absolute \(\gamma>0\). Put \(H=\lfloor bq^{2/7}\rfloor\), choosing \(2b^{7/9}<\gamma\). For \(i=kq\), \(k\le H\), we have \(k=i/q<\gamma i^{2/9}\). Consequently no odd factor of \(k\) can divide \(c_i\). The two-adic formula puts every even increment at a power of 2, whereas \(q\mid i\). Since \(k<q\), it follows that \(c_i=q\) exactly while \(q\nmid x_{i-1}\), and is 1 thereafter. [Two-adic formula, Proposition 6.5](https://arxiv.org/html/2510.18891)

Suppose \(q\) first enters through index \(i\le Hq\), so \(d=c_i=tq-2\) for a positive integer \(t\). This increment is odd, since the only even increment is 2. Hence \(t\) is odd. Also \(d\ge q-2\ge q/2\), and
\[
                  i/d\le 2i/q\le 2b^{7/9}i^{2/9}<\min_{r\mid d,\ r\ \mathrm{prime}}r .
\]
The initial-segment theorem yields \(c_d=d\). Thus \(q\) already divides \(x_d\); since \(d\le i\), first entry forces \(i=d=tq-2\). It takes place between the even multiple \((t-1)q\) and the odd multiple \(tq\) (or before \(q\) for \(t=1\)). This proves the pairing, including the case of no entry in the tested range. The finite implication from a short index to entry at the index itself is formalized. [Lean first-transfer theorem](LcmCompanionPrimes.lean)

## An explicit paired range using Dirichlet GRH

For every prime \(q\ge11\) the same pairing holds for
\[
                  2j\le \frac{q}{1024\log^2 q}
\]
under Dirichlet GRH. Here and below logarithms are natural. To see the sharper pointwise bound, suppose that an odd prime \(r\) divides \(c_i\). If \(r\le10^7\), the permanent certificates give \(i<r^2\), including the separate case \(r=3\). For larger \(r\), a prime companion in the progression \(2\bmod3,-2\bmod r\) and its double supply two factors of \(r\) by index \(8(r-1)^2\log^2(3r)\). All higher-power deadlines hold under GRH. Thus an index with \(r\mid c_i\) satisfies \(i\le8r^2\log^2(3r)\): once the second factor has arrived, indices of valuation one or two are excluded, and the higher deadlines exclude every remaining valuation. [Higher deadlines and least-prime input](A135508UnderGRH.md) · [Small-prime certificates](A135508LogarithmicCertificates.md)

For \(i\le q^2\), any odd prime factor \(r\mid c_i\) consequently exceeds \(\sqrt i/(9\log q)\), using \(r\le i\) and \(\log(3q^2)\le3\log q\). Throughout the claimed range, \(i\le q^2/(1024\log^2q)\) gives \(i/q\le\sqrt i/(32\log q)\). At \(i=kq\) this excludes odd prime factors coming from \(k\). At a prospective first entry with \(d=c_i=tq-2\), it gives \(i/d\le 2i/q<\minFac(d)\). The preceding proof now applies word for word. The only analytic hypothesis used here is the zero-location statement for Dirichlet characters in the critical strip. [Alpöge’s November 2026 announcement](https://alpo.ge/remark.pdf) · [Lean community theorem statements and comparator specification](https://github.com/leanprover-community/riemann-hypothesis#theorem-statements)

## Occurrence formula for four-factor values

Let \(T(r)\) be the first index at which the prime \(r\) divides \(x_i\). It is finite by the prime-entry theorem. If \(m\) is sufficiently large and has four prime factors counted with multiplicity, put \(T_m=\min_{r\mid m}T(r)\), with the minimum over its prime divisors. Its entire occurrence list is
\[
                    c_m,c_{2m},\ldots,c_{\lfloor T_m/m\rfloor m}.
\]
The list may be empty. This is a restriction on possible composite labels; no composite label is known.

To prove it, suppose \(m\mid c_n\) and let \(p\) be the least prime divisor of \(m\). Even increments equal 2, so \(m\) is odd in this case. The uniform support estimate gives \(n\le C p^{9/2}\). Since \(m\ge p^4\), we have \(n<mp\) for all sufficiently large \(p\). Bounded \(p\) cannot yield arbitrarily large \(m\), because \(m\le n\le C p^{9/2}\). The initial-segment theorem now forces \(n\le T_m\). Conversely, at every multiple of \(m\) up to and including \(T_m\), all its primes are absent from the preceding stock, so \(m\mid c_n\). Every sufficiently large index has at most four factors in its increment, giving equality. For even \(m\) the formula is empty because \(T(2)=2\). The multiplicity of any such large label is \(O(\sqrt p)\). [Unconditional support and factor bounds](A135508PrimeFactorDeadlines.md)

## Composite labels under GRH

Under GRH for Dirichlet L-functions, the same occurrence formula holds for **every** semiprime \(m=pr\) with \(p\le r\) prime, including squares. Every composite increment is accounted for by exactly one of these lists.

Indeed the existing GRH argument shows that any composite \(c_n\) has exactly two factors, its least factor \(p\) is absent at \(n-1\), and \(n<p^3\). Then \(n<p^3\le mp\), so the initial-segment theorem gives the necessity of \(n\le T_m\). The converse follows as before since no increment has three factors. In particular every composite label first appears at its own index, and its complete multiplicity is \(\lfloor\min(T(p),T(r))/(pr)\rfloor\). The least prime in the reduced class \(-2\bmod p,2\bmod3\) is at most \((2(p-1)\log(3p))^2\) under GRH and supplies \(p\), for the large primes that can divide composite increments. Thus this multiplicity is at most \(4\log^2(3p)\), and a mixed label requires \(r\le4p\log^2(3p)\). [GRH deadline proof](A135508UnderGRH.md) · [Least-prime estimate, Corollary 1.2](https://arxiv.org/pdf/1309.3595)

## The two thresholds for a prime divisor

Write \(T_a(q)=\min\{i:q^a\mid x_i\}\) for \(a=1,2\), and abbreviate \(T_1(q)=T(q)\). Both ranks exist. Under the higher-power deadlines proved using Dirichlet GRH, for every odd prime \(q\) and every normalized index \(n\ge2\),
\[
q\mid c_n
\quad\Longleftrightarrow\quad
  (q\mid n\text{ and }n\le T_1(q))
  \ \text{or}\
  (q^2\mid n\text{ and }n\le T_2(q)).
\]
Indeed, divisibility of the increment is equivalent to some power of \(q\) dividing the index but missing from the preceding product. The deadlines exclude exponents at least three. In particular the total number of divisible indices is
\[
\left\lfloor\frac{T_1(q)}q\right\rfloor+
\left\lfloor\frac{T_2(q)}{q^2}\right\rfloor-
\left\lfloor\frac{T_1(q)}{q^2}\right\rfloor .
\]
The subtraction counts the intersection since \(T_1(q)\le T_2(q)\). A single prime witness in the reduced class \(2\bmod3,-2\bmod q\) gives an explicit upper bound on both ranks for \(q>7\), by using the witness and its double. [Lean threshold equivalence](LcmCompanionPrimes.lean) · [Doubling lemma](LcmPrimeDoubling.lean)

There is an additional restriction on the first rank. For every prime \(q\ge11\),
\[
 T_1(q)\equiv-2\ \text{or}\ 4\pmod q .
\]
At this entry, \(d=c_{T_1(q)}=tq-2\) is odd. It cannot have appeared earlier, because its multiplier would already have supplied \(q\). In fact no earlier increment was divisible by \(d\), since the first increment divisible by any \(d>1\) equals \(d\). If \(d\) is composite, the semiprime occurrence theorem gives \(T_1(q)=d\). If \(d\) is prime, its first divisible index is a power \(d^k\), and the higher deadlines leave only \(d\) and \(d^2\). These give the two residue classes.

In the square case, \(d\) failed to occur at its own index, hence had entered the stock before \(d\). Only index \(d-2\) could supply it before \(d\), and \(c_{d-2}=d-2\). If \(d-2\) were prime, \(d\) would be an upper twin, permanently absent apart from the exception 7. Here \(d\ge q-2\ge9\). Thus \(d-2\) was already a composite increment, and so a semiprime. Since 3 never divides a composite increment, \(d-2\) is coprime to 3. As \(d\) is also prime, this forces \(d\equiv1\pmod3\), hence \(3\mid t\). In particular the exceptional square is at least \((3q-2)^2\).

Consequently, throughout the entire range below its square, divisibility by \(q\) occurs in consecutive pairs:
\[
 q\mid c_{(2j-1)q}\quad\Longleftrightarrow\quad q\mid c_{2jq}
 \qquad(2j<q).
\]
Indeed all these indices contain exactly one factor of \(q\). An entry inside this range must be \(tq-2\) with odd \(t\), which falls immediately before the odd multiple \(tq\); an entry after the range leaves every multiple in it divisible. Thus the number of divisible indices below the square is always even. This statement concerns divisibility. Equality of the increments themselves in the smaller explicit range follows from the factor bound above. [First-divisor and first-transfer theorems](LcmCompanionPrimes.lean) · [Upper-twin exclusion and higher deadlines](A135508UnderGRH.md)
