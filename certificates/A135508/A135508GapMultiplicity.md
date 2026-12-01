# A 246-digit label occurs exactly 1,032 times

Let \(r\) be the lower of the two prime factors in the gap-four example. It is the 246-digit integer in the row with `"gap": 4` in the input file. In the entire normalized A135508 sequence its occurrences are precisely
\[
                 c_r,c_{2r},\ldots,c_{1032r}.
\]
In OEIS indexing the last occurrence is \(a(1032r-1)\). This result is unconditional. [Exact label](A135508SimultaneousGaps.json) · [Balanced-semiprime construction](A135508SimultaneousGaps.md)

## Locating the first supply

The prime \(1033r-2\) is \(2\bmod3\). It supplies one copy of \(r\) before the next multiple \(1033r\), and the prime doubling identity supplies a second copy before \(r^2\). To certify the entire initial run we need blockers for all \(1\le t\le1032\). Replaying the recurrence through 200,000 stocks each required cofactor and supplies a blocking prime for every multiplier except 1,027 and 1,029 using primes at most 587. Each blocking prime has a stocked power greater than 2,064. For the two remaining cases the additional factors are

| \(t\) | Factor of \(tr-2\) | Earlier fresh prime whose multiplier supplies the factor |
| ---: | ---: | ---: |
| 1,027 | 1,726,939 | 1,726,937 |
| 1,029 | 71,355,147,388,423 | 4,352,663,990,693,801 |

Each factor already exceeds 2,064. The two supplier primes are \(2\bmod3\), and their indices precede \(r-3\). Thus the finite covering lemma applies with \(K=1032\). Each of the first 1,032 multiples has label \(r\). No subsequent multiple below \(r^2\) can carry it, since those indices have at most one copy and the first supplier is already present. [Lean covering lemma](A135508GapCover.lean) · [Prime doubling](LcmPrimeDoubling.lean)

## Excluding every later index

The logarithmic prime-progression estimate gives \(r^j\mid x_{r^j-1}\) whenever \(j>22{,}933\). The ordinary method would stock intermediate powers by proving thousands of unrelated primes near \(r\). Here we use Proth primes later, after the square and before the cube. [Analytic tail and threshold formula](A135508LogarithmicCertificates.md)

Set \(e=\operatorname{bitlength}(r)+32=846\). Choose the unique \(a\) in \([0,6r)\) with \(a\) odd, \(a2^e\equiv-3\pmod r\), and \(a2^e\equiv1\pmod3\). For each stored index \(i\), put
\[
                 n_i=1+(a+6ri)2^e .
\]
The coefficient is odd and strictly less than \(2^e\). Each row includes a base \(b_i\) satisfying \(b_i^{(n_i-1)/2}\equiv-1\pmod{n_i}\). For every prime factor of \(n_i\), this forces the order of \(b_i\) to have its full \(2\)-part \(2^e\), so the factor exceeds \(\sqrt{n_i}\). This proves primality. All \(n_i\) are \(2\bmod3\) and \(-2\bmod r\), and each \(2n_i<r^3\). The indices and their doubles are distinct from each other and the two earlier contributing indices.

The 11,466 Proth witnesses therefore add 22,932 copies of \(r\). Together with the two copies before the square, the stock before \(r^3\) has at least 22,934 copies. For an index at or beyond \(r^2\), any deficient exponent would be covered by the square stock for exponents 1 and 2, by the cube stock through 22,933, or by the analytic tail at every larger exponent. This excludes every subsequent occurrence. Lean checks the implication from these three stock conditions. [Lean stock theorem](A135508StagedStock.lean)

Run `python3 CheckA135508GapMultiplicity.py` with python-flint installed. The `--python-pow` option rechecks all 11,466 Proth congruences with Python's built-in integer arithmetic. The tab-separated witnesses store the progression index and modular base, in increasing order of index. [Verifier](CheckA135508GapMultiplicity.py) · [Proth witnesses](A135508GapProth.tsv)
