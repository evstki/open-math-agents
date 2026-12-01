"""Find the first composite A135508 increment through a finite normalized index."""

import argparse
from array import array
from collections import defaultdict
from math import gcd, isqrt


def least_factors(limit):
    factors = array("I", range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if factors[p] == p:
            for n in range(p * p, limit + 1, p):
                if factors[n] == n:
                    factors[n] = p
    return factors


def prime_order(limit, factors):
    """Descend by twin-prime blocks, putting the lower twin first in each pair."""
    p = limit if limit % 2 else limit - 1
    while p >= 11:
        if factors[p] == p:
            if p >= 13 and factors[p - 2] == p - 2:
                yield p - 2
                yield p
                p -= 2
            else:
                yield p
        p -= 2


def large_factors(n, factors):
    while n > 1:
        p = factors[n]
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        if p >= 11:
            yield p, exponent


def check(limit, trace=False):
    """Return the earliest deficient pure power and, optionally, all emission times by prime."""
    factors = least_factors(limit + 2)
    incoming = defaultdict(list)
    traces = {} if trace else None
    earliest = None
    for p in prime_order(limit, factors):
        recipients = [(q, e) for q, e in large_factors(p + 2, factors) if q <= limit]
        events = sorted(incoming.pop(p, []))
        if trace:
            traces[p] = []
        # While the stock exponent equals v, emit at multiples of step = p^(v+1).
        step = p
        lower = 1
        for upper, gain in [*events, (limit, 0)]:
            if step > limit:
                break
            if lower <= upper:
                # The least pure power missing two copies on this interval is at least step*p.
                candidate = step * p
                while candidate < lower:
                    candidate *= p
                if candidate <= upper and (earliest is None or candidate < earliest):
                    earliest = candidate
                if trace or recipients:
                    start = ((lower + step - 1) // step) * step
                    for index in range(start, upper + 1, step):
                        if trace:
                            traces[p].append(index)
                        for q, exponent in recipients:
                            incoming[q].append((index, exponent))
            # The multiplier at upper is available only to indices strictly after upper.
            for _ in range(gain):
                step *= p
                if step > limit:
                    break
            lower = upper + 1
    assert not incoming
    return earliest, traces


def compare_direct(limit):
    failure, traces = check(limit, trace=True)
    observed = {p: [] for p in traces}
    product = 1
    first = None
    factors = least_factors(limit)
    for n in range(2, limit + 1):
        increment = n // gcd(n, product)
        if increment > 1 and factors[increment] != increment:
            first = n
            break
        if increment in observed:
            observed[increment].append(n)
        product *= 2 + increment
    assert first == failure, (first, failure)
    stop = first or limit + 1
    for p, events in traces.items():
        assert [n for n in events if n < stop] == observed[p], p
    return sum(map(len, observed.values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    parser.add_argument("--compare-direct", action="store_true")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("limit must be positive")
    if args.compare_direct:
        count = compare_direct(args.limit)
        print(f"Matched every prime emission for primes >= 11 before the first failure or endpoint ({count} events).")
    else:
        first, _ = check(args.limit)
        print(f"First composite index: {first}" if first else f"Every increment through {args.limit} is 1 or prime.")
