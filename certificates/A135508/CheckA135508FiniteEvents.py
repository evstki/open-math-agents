"""Reconstruct a finite A135508 prefix using its exact stock at a chosen cutoff."""
from argparse import ArgumentParser
from bisect import bisect_left
from math import isqrt

from CheckA135508SparseStocks import factors, smallest_factors


def exponent_cap(prime, horizon):
    copies, power = 0, prime
    while power <= horizon:
        copies += 1
        power *= prime
    return copies


def read_label(n, arrivals, table):
    if n == 3:
        return 3
    if n & (n-1) == 0:
        return 2 if n.bit_length() % 2 == 0 else 1
    value = 1
    for p, exponent in factors(n, table):
        if p >= 7:
            before = bisect_left(arrivals.get(p, ()), n)
            value *= p ** max(0, exponent-before)
    return value


def store(n, value, arrivals, caps, table):
    for p, copies in factors(value+2, table):
        if p in caps:
            times = arrivals.setdefault(p, [])
            times.extend([n]*min(copies, caps[p]-len(times)))


def reconstruct(horizon, cutoff, table):
    primes = [p for p in range(7, horizon+1, 2) if table[p] == p]
    caps = {p: exponent_cap(p, horizon) for p in primes}
    arrivals = {}
    for n in range(2, cutoff+1):
        store(n, read_label(n, arrivals, table), arrivals, caps, table)

    root = isqrt(horizon)
    bad = {p for p in primes if p <= root and len(arrivals.get(p, ())) < caps[p]}
    marks = bytearray(horizon+1)

    def visit_multiples(p):
        start = (cutoff//p+1)*p
        if start <= horizon:
            marks[start::p] = bytes([1])*((horizon-start)//p+1)

    for q in bad:
        visit_multiples(q)
    for p in primes:
        if p > root and any(q in bad for q, _ in factors(p+2, table)):
            visit_multiples(p)

    prime_updates = 0
    adaptive_updates = 0
    for n in range(cutoff+1, horizon+1):
        if table[n] == n and n >= 7:
            if n > cutoff+2 and n != 7 and all(q not in bad for q, _ in factors(n-2, table)):
                if table[n-2] != n-2:
                    store(n, n, arrivals, caps, table)
                    prime_updates += 1
                continue
            marks[n] = 1
        if marks[n]:
            store(n, read_label(n, arrivals, table), arrivals, caps, table)
            adaptive_updates += 1
    return arrivals, caps, len(bad), prime_updates, adaptive_updates


def verify(horizon, cutoff):
    if not 4 <= cutoff <= horizon <= 2**32-3:
        raise ValueError("the cutoff must be between 4 and the sieve horizon")
    table = smallest_factors(horizon+2)
    arrivals, caps, bad, prime_updates, adaptive_updates = reconstruct(horizon, cutoff, table)
    stock, reference = {}, {}
    for n in range(2, horizon+1):
        value = 1
        for p, e in factors(n, table):
            value *= p ** max(0, e-stock.get(p, 0))
        assert value == read_label(n, arrivals, table), n
        for p, e in factors(value+2, table):
            before = stock.get(p, 0)
            stock[p] = before+e
            if p in caps and before < caps[p]:
                reference.setdefault(p, []).extend([n]*min(e, caps[p]-before))
    assert arrivals == reference
    print(f"horizon={horizon} cutoff={cutoff} deficient_primes={bad} "
          f"ordinary_prime_updates={prime_updates} adaptive_updates={adaptive_updates} arrival_times={sum(map(len, arrivals.values()))}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O to enable verification")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("horizon", nargs="?", type=int, default=1000000)
    parser.add_argument("--cutoff", type=int, default=20000)
    args = parser.parse_args()
    verify(args.horizon, args.cutoff)
