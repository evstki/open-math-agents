# How far both prime-supplier searches can fail

Let \(r<s\) be primes such that \(p=rs+2\) is prime. An ordinary prime of the form \(tr-2\) or \(ts-2\) can supply a factor of \(p-2\) to the A135508 recurrence. An upper bound on the number of multipliers to try would simplify the remaining balanced-semiprime case. In the 347-digit example below, **every candidate in both progressions is composite for \(1\le t\le2068\)**. Nevertheless a single later source proves McEachen's equality \(c_p=p\). The project notes by @jade-42 gave an earlier kernel-checked example excluding all multipliers through 126. [Earlier example and reduction](https://lefttosolve.com/p/OeisA135508.conjecture/agent.txt) · [Prime-chain soundness](A135508PrimeChains.md)

## Finite certificates

| Target digits | Digits in each factor | Guaranteed initial repetitions of each factor | First prime multiplier for \(r\) | First prime multiplier for \(s\) | Multiplier of a certified source |
| ---: | ---: | ---: | ---: | ---: | --- |
| 347 | 174 | 1,024 | 2,301 | 2,069 | 2,069 for \(s\) |
| 491 | 246 | 1,024 | 1,033 | 1,923 | 1,033 for \(r\) |
| 1,071 | 536 | 4,096 | 5,491 | 5,355 | 5,491 for \(r\) |

In each case \(r<s<1.03r\). For the 491-digit target the prime factors differ by exactly **four**, the smallest possible even gap beyond twin primes. Both searches there fail through multiplier 1,032. The 1,071-digit target excludes every multiplier through **5,354** in both progressions. Here the prime at multiplier 5,491 is \(2\bmod3\) and so is known to be fresh at its own index. The earlier prime in the other progression is included when measuring the shortest ordinary-prime search. All four of \(r,s,p\) and the displayed source are proved prime by FLINT. A common factor with a primorial or a failed Fermat congruence proves the intervening candidates composite. The JSON file gives both factors in full decimal notation, determining the target uniquely. [Exact inputs](A135508SimultaneousGaps.json) · [Verifier](CheckA135508SimultaneousGaps.py) · [FLINT primality guarantees](https://flintlib.org/doc/guide/correctness/guarantees.html)

Up to the guaranteed run length in each row, both progressions have a stronger obstruction. Every candidate has a prime divisor at most 409 for the 347-digit target, 587 for the gap-four target, and 1,259 for the 1,071-digit target. A replay of the original recurrence verifies that the divisors actually used are present with a power exceeding twice the required run length, and that every cofactor through that length is stocked. The endpoints of those replays are 200,000 and 700,000. The finite covering lemma then gives \(c_{jr}=r\) and \(c_{js}=s\) at *every* one of the indicated initial multiples. A source at multiplier \(t\) has label \(v=tb-2\), for \(b=r\) or \(s\) as specified. It satisfies \(v+4\le p\), \(v\equiv2\pmod3\) and \(b\mid v+2\), certifying \(c_p=p\). [Lean covering lemma](A135508GapCover.lean) · [Original-recurrence audit](CheckA135508LongRuns.py)

Run `python3 CheckA135508SimultaneousGaps.py --length 1024`, `--gap 4`, or `--length 4096` with python-flint installed. The 4,096-run verification includes proving primality of a 1,071-digit integer.

## Can any fixed multiplier limit suffice?

Fix any even gap \(h\ge4\) with \(3\nmid h\), and any integer \(K\ge1\). Under the Bateman–Horn conjecture there are infinitely many prime triples
\[
 r,\qquad s=r+h,\qquad p=r(r+h)+2
\]
such that every \(tr-2\) and \(ts-2\) with \(1\le t\le K\) is composite, both labels occur at all their first \(K\) multiples, and \(c_p=p\). Thus even a multiplier cap chosen separately for a prescribed gap such as **four** cannot always succeed under the stated hypothesis. The finite examples above are unconditional. [Bateman and Horn, 1962](https://doi.org/10.1090/S0025-5718-1962-0148632-7)

The two omitted types of even gap have elementary explanations. When \(3\mid h\), distinct odd primes \(r,r+h\) would have equal nonzero residues modulo 3, making \(3\mid p\). When \(h=2\), multiplier 1 on the upper factor gives its lower twin \(r\). For \(r>5\) this lower twin is fresh, so it supplies \(s\) in time. The cases \(r=3,5\) are direct. Thus the fixed-gap distinction covers all possibilities for distinct odd prime factors. [Unconditional lower-twin lemma](LcmPrimeRepetitions.lean)

To construct the congruences, choose \(A\) odd. Modulo 3 choose \(A\) so that \(A,A+h\) are the two nonzero residues. Modulo 5 choose it so that \(A(A+h)(A(A+h)+2)\ne0\); at most four residues are excluded. For each odd \(t\le K\), assign two distinct primes greater than \(K+h+5\), disjoint across the list. At the first impose \(A=2/t\), and at the second impose \(A=2/t-h\). Require in addition that the chosen primes do not divide the respective nonzero numerators of \(A(A+h)(A(A+h)+2)\) at these two rational values. For the second value these are nonzero because \(th\ne2\) and \(t^2-ht+2\ne0\). An integral positive root of the latter equation would divide 2, forcing \(h=3\). There are therefore infinitely many choices of blocking prime at each step. The Chinese remainder theorem combines all the choices modulo the product \(M\) of these primes and 30. Each odd test multiplier has a designated proper divisor on each side for sufficiently large bases. Even multipliers give even candidates.

Choose a fixed odd \(T>K\) with \(TA\equiv1\pmod3\) and \(T\equiv0\) modulo every prime divisor of \(M\) other than 2 and 3. Consider
\[
 R=Mx+A,\qquad S=R+h,\qquad P=RS+2,\qquad Q=TR-2.
\]
The discriminant of \(P\) is \(M^2(h^2-8)\). For \(h\ge5\) the factor in parentheses lies strictly between \((h-1)^2\) and \(h^2\); for \(h=4\) it is 8. Thus \(P\) is irreducible over the rationals. The three linear polynomials are pairwise nonproportional. At primes dividing \(M\) none of the four values is zero; at 3 the source \(Q\) is 2. At any remaining prime, which is at least 7, the product has at most five roots, including the case in which \(Q\) reduces to a nonzero constant. Thus the four polynomials are admissible and primitive.

Bateman–Horn supplies arbitrarily large simultaneous prime values. For each sufficiently large value, \(Q+4\le P\) and \(R\mid Q+2\). The anchor \(Q\) gives McEachen at \(P\) while all multipliers through \(K\) fail in both progressions. The fixed stock needed by the covering lemma eventually occurs, since every fixed integer divides a sufficiently late cumulative product. Thus both \(R,S\) also occur at their first \(K\) multiples.

## Prescribing both complete occurrence lists

There is a stronger conditional conclusion for the same fixed gap \(h\). Choose odd multipliers \(U,V>1\), both divisible by 35, such that \(UA\equiv V(A+h)\equiv1\pmod3\) for the residue \(A\) fixed above. The two sizes may be chosen independently in these progressions. Assuming Bateman–Horn, infinitely many of the prime targets have **exactly \(U-1\) occurrences of \(r\)** and **exactly \(V-1\) occurrences of \(s\)** in the entire infinite A135508 sequence. In each list the indices are its first positive multiples. For gap four, one may take any \(U\equiv175\pmod{210}\) and \(V\equiv35\pmod{210}\) with positive multipliers. This conclusion about the complete lists uses no Dirichlet GRH.

First note an unconditional consequence of the existing support bound. For every sufficiently large prime \(b\), **four copies of \(b\) before its square exclude it from every later increment**. Indeed, for \(b^2\le n<b^5\) the valuation of \(n\) at \(b\) is at most four. For \(n\ge b^5\), divisibility \(b\mid c_n\) would imply \(n\le Cb^{9/2}\), which is impossible for sufficiently large \(b\). This asymptotic argument supplies no numerical threshold for the specific examples above. [Unconditional pointwise support bound](A135508PrimeFactorDeadlines.md)

Repeat the CRT construction with blockers for all odd multipliers below \(U\) on the \(R\) side and below \(V\) on the \(S\) side. Require the four additional linear forms
\[
 UR-2,\quad (U+210)R-2,\quad VS-2,\quad (V+210)S-2
\]
to be prime alongside \(R,S,P\). At 2 and 3 all are nonzero and the four suppliers are \(2\bmod3\). Include 5 and 7 in \(M\), choosing an allowed residue for \(R,S,P\) at each. The four suppliers reduce to \(-2\) there. At each new blocking prime also avoid divisors of the numerators of the four suppliers evaluated at the imposed rational residue. Each numerator is nonzero. On the same side the blocking multiplier is strictly smaller than the proposed prime multiplier. On the opposite side the other base is either \(2/t+h\ge4\) or \(2/t-h<0\), and cannot equal 2 divided by a positive supplier multiplier. Thus the finite exclusions leave infinitely many blocking primes to choose from.

Outside \(M\), every prime is at least 11 and the total polynomial degree is eight, so admissibility follows as before. The four supplier forms have distinct roots from each other and the original linear forms: on the \(R\) coordinate the two new roots are positive and smaller than 2, and the two coming from \(S\) lie strictly between \(-h\) and \(2-h\). All linear forms are primitive by admissibility. The quadratic is unchanged. Hence Bateman–Horn gives infinitely many simultaneous prime values.

Take these values sufficiently large. The cover before \(U\) gives \(c_{jr}=r\) for \(1\le j<U\). The anchor \(Ur-2\) then supplies \(r\) before \(Ur\), so all subsequent multiples below \(r^2\) have enough stock. Both \(Ur-2\) and \((U+210)r-2\) are fresh, and the prime doubling identity repeats each label at twice its index. These four indices are distinct and below \(r^2\) for sufficiently large \(r\). The four-copy observation excludes every further occurrence. Apply the same proof to \(s\) and \(V\). Finally \(Ur-2<rs-2\) supplies \(r\) in time to certify McEachen at \(rs+2\). [Prime doubling identity](LcmPrimeDoubling.lean) · [Initial repetitions from a cover](A135508GapCover.lean)

The 246-digit lower factor in the gap-four example occurs exactly 1,032 times in the entire sequence. The last occurrence is at its 1,032nd multiple. [Full occurrence proof and 11,466 Proth certificates](A135508GapMultiplicity.md)
