"""Reconstruct A135508 using the first two arrival times of each prime >= 7."""
from argparse import ArgumentParser
from array import array
from bisect import bisect_left
from math import isqrt


def smallest_factors(limit):
    table = array("I", range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if table[p] == p:
            for n in range(p*p, limit + 1, p):
                if table[n] == n:
                    table[n] = p
    return table


def factors(n, table):
    while n > 1:
        p = table[n]
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        yield p, exponent


def label(n, arrivals, table):
    if n == 3:
        return 3
    if n & (n-1) == 0:
        return 2 if n.bit_length() % 2 == 0 else 1
    value = 1
    for p, exponent in factors(n, table):
        if p >= 7 and exponent <= 2:
            stocked = bisect_left(arrivals.get(p, ()), n)
            value *= p ** max(0, exponent-stocked)
    return value


def event_indices(limit, table, include_semiprimes):
    marks = bytearray(limit + 1)
    for u in range(7, limit + 1, 2):
        p = table[u]
        prime = p == u
        # The structural check includes all semiprimes. This is safe even
        # without evaluating the logarithmic balance bound in floating point.
        q = u // p
        semi = include_semiprimes and p >= 7 and table[q] == q
        if prime or semi:
            marks[u] = 1
            if 2*u <= limit:
                marks[2*u] = 1
    return (n for n, marked in enumerate(marks) if marked)


def reconstruct(limit, table, include_semiprimes):
    arrivals = {}
    events = 0
    for n in event_indices(limit, table, include_semiprimes):
        events += 1
        value = label(n, arrivals, table)
        for p, exponent in factors(value + 2, table):
            if p >= 7:
                times = arrivals.setdefault(p, [])
                times.extend([n] * min(exponent, 2 - len(times)))
    return arrivals, events


def verify(limit, include_semiprimes):
    if not 4 <= limit <= 2**32-3:
        raise ValueError("the demonstration uses an unsigned 32-bit sieve")
    table = smallest_factors(limit+2)
    arrivals, events = reconstruct(limit, table, include_semiprimes)
    full_stock = {}
    reference_times = {}
    for n in range(2, limit+1):
        value = 1
        for p, exponent in factors(n, table):
            value *= p ** max(0, exponent-full_stock.get(p, 0))
        assert label(n, arrivals, table) == value, n
        for p, exponent in factors(value+2, table):
            before = full_stock.get(p, 0)
            full_stock[p] = before+exponent
            if p >= 7 and before < 2:
                reference_times.setdefault(p, []).extend([n] * min(exponent, 2-before))
    assert arrivals == reference_times
    ranks = sum(map(len, arrivals.values()))
    print(f"indices={limit-1} events={events} primes_stocked={len(arrivals)} arrival_times={ranks}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O to enable verification")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("limit", nargs="?", type=int, default=1000000)
    parser.add_argument("--all-semiprimes", action="store_true")
    args = parser.parse_args()
    verify(args.limit, args.all_semiprimes)
