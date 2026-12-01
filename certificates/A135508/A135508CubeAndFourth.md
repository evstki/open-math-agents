# Ordinary-prime criteria at cubes and fourth powers

Write \(c_n=n/\gcd(n,x_{n-1})\) for the normalized A135508 increment. The general finite test processes all relevant prime labels. At cubes and fourth powers there are direct tests involving only ordinary primes. [General arithmetic test](A135508PrimeColumns.md)

## The cube test

Fix a prime \(p\ge11\) and assume only that the increments **strictly before** \(p^3\) are 1 or prime. For any prime \(q\ge11\), define \(E(q)\) by the following conditions on ordinary primes.

1. Among the primes \(r<q^3\) with \(q\mid r+2\) and composite \(r-2\), there is exactly one, denoted by \(s\), and it lies below \(q^2\).
2. \(q^2\nmid s+2\), and \(3s-2\) is prime with composite predecessor \(3s-4\).

Then the cube increment is always 1 or \(p\), with the exact rule
\[
 c_{p^3}=p\quad\Longleftrightarrow\quad
 \begin{cases}
 E(p),&p-2\text{ composite},\\
 E(p)\ \text{and}\ \neg E(p-2),&p-2\text{ prime}.
 \end{cases}
\]
For an upper twin, a positive test therefore gives its **first occurrence anywhere**, since the two copies supplied by the lower twin exclude every earlier index. [Unconditional cube and upper-twin bounds](A135508PrimeFactorDeadlines.md)

Here are the details. Some prime \(s<p^2\) with \(p\mid s+2\) and composite predecessor supplies a first copy before the square, as in the square-deadline argument. It occurs at \(s\) and \(2s<p^3\). Every other prime with the same congruence and composite predecessor below \(p^3\) occurs at its own index, because its predecessor lies in the good prefix. Every other possible prime supplier with *prime* predecessor is an upper twin larger than \(p\): the only smaller candidate is \(p-2\), which when prime is a lower twin with composite predecessor. These upper twins cannot occur before their own cubes, so none contributes. Therefore the stock at the cube is at least two. To be exactly two it must come from the single \(s\) with \(v_p(s+2)=1\), and that label must occur only twice before \(p^3\).

For such an \(s\), a third occurrence happens at \(3s\) unless \(w=3s-2\) is prime with composite predecessor. Indeed \(3s<p^3\). While \(s\) is absent, its increment at \(3s\) is \(s\) because 3 is stocked. Its only possible first entry by \(3s-1\) is at \(w\): a contributing prime label has the form \(us-2\) with odd \(u\le3\), and \(s-2\) is composite. At \(w\) the prime occurs exactly when its predecessor is composite, since an upper twin is absent at its own index and cannot occur again before \(3s<w^2\). In the positive case the two increments at \(w,2w\) stock two copies of \(s\) before \(s^2\). After \(w\), no further index below \(s^3\) can then have an increment divisible by \(s\): before \(2w<s^2\) one copy suffices, and after \(2w\) two suffice.

If \(p-2\) is composite, \(s>p\), so this excludes all later occurrences needed for the test. This proves the first case. If \(p-2\) is prime, uniqueness forces \(s=p-2\). Now \(s^3<p^3<2s^3\) for \(s\ge11\), leaving exactly one possible extra index, \(s^3\). Since \(s-2\) is composite, the already proved first case gives \(c_{s^3}=s\) exactly when \(E(s)\) holds. This proves the second case. The arithmetic characterization is a written proof using the earlier formal doubling and cube lemmas. [Lean doubling and cube lemmas](LcmPrimeDoubling.lean)

This also supplies an additional exclusion for a candidate fourth-power first failure. If an upper twin \(r>p\) with \(p\mid r+2\) has \(r^3<p^4\), \(E(r)\) and \(\neg E(r-2)\), its occurrence at \(r^3\) would supply a third copy of \(p\). That index cannot coincide with the two earlier contributions, which are a prime and twice a prime. Such a \(p^4\) therefore cannot be the first failure.

## An exact fourth-power test when the base has composite predecessor

Let \(p\ge11\) be prime with \(p-2\) composite, and assume every increment strictly before \(p^4\) is 1 or prime. Then \(p^4\) is the first composite index **if and only if all three conditions hold**:

1. There is exactly one prime \(s<p^4\) with \(p\mid s+2\) and composite \(s-2\). It satisfies \(s<p^2\), \(p^2\nmid s+2\), and \(3s-2\) is prime with composite predecessor.
2. If \(s^3<p^4\), then \(E(s)\) is false.
3. For each upper twin prime \(r\) with \(p\mid r+2\) and \(r^3<p^4\), either \(E(r)\) is false or \(E(r-2)\) is true.

These tests use ordinary primes only. Condition 3 involves primes below \(p^{4/3}\). Testing uniqueness in condition 1 may still require a search up to \(p^4\).

Indeed the square already forced one qualifying \(s<p^2\), supplying two copies at \(s,2s\). The earlier fourth-power argument proves condition 1 necessary, including the test at \(3s-2\). Under that condition the first two copies of \(s\) itself enter at or before \(3s-2,2(3s-2)\). After its first two emissions it cannot reappear below \(s^3\). Here \(s>p\), so \(s^4>p^4\). If \(s^3<p^4\) and \(E(s)\) is false, the cube rule gives \(c_{s^3}=1\), meaning that the third copy is already stocked by \(s^3-1\). This excludes every remaining occurrence of \(s\) below \(p^4\). If \(E(s)\) is true, the increment at \(s^3\) itself supplies a third copy of \(p\).

Every other possible supplier is an upper twin \(r>p\). It cannot occur below \(r^3\), and \(r^4>p^4\). Thus it occurs before \(p^4\) exactly when \(r^3<p^4\) and \(c_{r^3}=r\): if the cube increment is 1, three copies of \(r\) are already stocked and cover the entire remaining range. Condition 3 excludes precisely these extra suppliers by the upper-twin cube rule. The three conditions therefore make the stock at \(p^4-1\) exactly two, and are all necessary for that stock to equal two. This yields \(c_{p^4}=p^2\), as claimed. The additional condition for an upper twin base is given below.

## The remaining upper-twin fourth powers

For an upper twin base \(p\ge13\), impose conditions 1–3 of the preceding test, and add **one condition**: four copies of \(s=p-2\) must have been supplied strictly before \(s^4\). This last condition itself has the ordinary-prime test below. With it the fourth-power criterion is exact for upper twins too.

Indeed condition 1 forces the unique supplier to be \(s=p-2\), and condition 2 ensures that \(s\) cannot reappear from \(s^3\) up to \(s^4-1\). At \(s^4<p^4\), fewer than four stocked copies would cause another increment divisible by \(s\), necessarily equal to \(s\) in the good prefix. Four stocked copies exclude every remaining occurrence through \(p^4-1<s^5\). Other suppliers are handled by condition 3 as before.

To test the four-copy condition, write \(E(q;t)\) for \(E(q)\) with the upper search endpoint for the unique prime replaced by \(r<t\). Keep the requirement that its unique witness is below \(q^2\), so \(E(q;q^3)=E(q)\). For \(h=1,2,3,4\), let \(G(q,h)\) mean
\[
 E(q;hq^3)\quad\text{and, if }q-2\text{ is prime,}\quad\neg E(q-2).
\]
In a good prefix containing the index, \(c_{hq^3}=q\) exactly when \(G(q,h)\) holds. To check this extension of the cube proof, the cofactor \(h\) divides \(x_4=60\), so only the deficiency of \(q\) matters. Every possible supplier except a lower twin is at least \(3q-2\), whose cube exceeds \(4q^3\). A unique ordinary supplier that large is therefore still excluded after its two emissions whenever its \(3r-2\) test succeeds. For a lower twin \(u=q-2\), one has \(u^3<q^3\) and \(4q^3<u^4\) for \(u\ge11\). If it emits at \(u^3\), the stock of \(q\) already exceeds two by the test index. Otherwise its three stocked copies prevent every further emission below \(4q^3\). This proves the equivalence with \(G\).

Put \(T=s^4-1\). Every potential prime supplier \(r\le T\) of \(s\) satisfies \(r>s\), since \(s-2\) is composite. Thus \(T<r^4\). Form a list \(F(r,T)\) from the appropriate row, discarding entries greater than \(T\).

| Prime supplier \(r\) | Indices to include |
|---|---|
| \(r-2\) composite, and \(3r-2\) is composite or has prime predecessor | \(r,2r,3r,4r\) |
| \(r-2\) composite, and \(3r-2\) is prime with composite predecessor | \(r,2r\), then \(hr^3\) for \(h=1,2\) when \(G(r,h)\) holds |
| \(r-2\) prime | \(hr^3\) for \(1\le h\le4\) when \(G(r,h)\) holds |

The list gives the first four occurrences of \(r\), or all occurrences through \(T\) if fewer. In the first row, the only possible entry before \(4r\) is the prime increment \(3r-2\) at its own index, which the row excludes. In the second row, \(3r-2\) and its double stock two copies before \(r^2\). In the third row the lower twin does the same. In the last two rows the remaining possible occurrences below \(r^4\) are multiples of \(r^3\) until the third copy is stocked. In the good prefix each such deficient multiple has label \(r\), so these occurrences form an initial segment on that progression. The tests for \(h\le4\) therefore suffice.

Finally the four-copy condition is exactly
\[
 \sum_{\substack{r\le T,\ r\ \mathrm{prime}\\ s\mid r+2}}
       v_s(r+2)\,|F(r,T)|\ \ge\ 4 .
\]
Truncating each supplier after four occurrences preserves this threshold. All quantities in the cube and fourth-power tests are thus finite predicates on ordinary primes, including the upper-twin case. They decide whether a specified index would be the first failure **given a good prefix**. They do not prove that the required scarcity of primes is impossible.

The executable uses proved primality tests from FLINT and stops a uniqueness search as soon as a second witness or a disqualifying first witness is found. Direct recurrence comparison through 100,000 matched the first-four lists for all 9,588 prime labels from 11 through 100,000 (6,776, 1,590 and 1,222 in the respective rows), and all 30 cube/cofactor indices in range. These checks cover no positive example of a first composite. [Executable tests](CheckA135508CubeAndFourth.py) · [FLINT primality guarantees](https://flintlib.org/doc/guide/correctness/guarantees.html)
