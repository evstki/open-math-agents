"""Scan the McEachen prime-support sieve. --audit compares every stock arrival."""
import argparse
from array import array
from math import gcd, isqrt


def smallest_factors(limit):
    factors = array("I", [0]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if not factors[p]:
            for multiple in range(p * p, limit + 1, p):
                if not factors[multiple]:
                    factors[multiple] = p
    return factors


def divisors_of(n, factors):
    while n > 1:
        p = factors[n] or n
        yield p
        while n % p == 0:
            n //= p


def scan(limit, audit):
    factors = smallest_factors(limit + 2)
    excluded = bytearray(limit + 1)
    active = {2, 3, 5}
    for p in active:
        excluded[p::p] = bytes([1]) * (limit // p)

    # In the independent recurrence, store x modulo lcm(1,...,audit).
    # All tested gcds, including at the upper endpoint, are then exact.
    modulus = 1
    for p in range(2, audit + 1):
        if factors[p] == 0:
            power = p
            while power <= audit // p:
                power *= p
            modulus *= power
    residue = 60 % modulus
    audited_stock = {2, 3, 5}

    accepted = 0
    first_composite = None
    first_failure = None
    for n in range(5, limit + 1):
        additions = set()
        if not excluded[n]:
            accepted += 1
            if factors[n] and first_composite is None:
                first_composite = n
            additions = set(divisors_of(n + 2, factors)) - active
            for p in additions:
                start = (n // p + 1) * p
                if start <= limit:
                    excluded[start::p] = bytes([1]) * ((limit - start) // p + 1)
            active.update(additions)
        elif not factors[n] and factors[n-2] and first_failure is None:
            first_failure = n

        if n <= audit:
            increment = n // gcd(n, residue)
            actual = set(divisors_of(increment + 2, factors)) - audited_stock
            if actual != additions or (increment == n) != (not excluded[n]):
                raise ValueError(f"Original recurrence and sieve disagree at index {n}")
            audited_stock.update(actual)
            residue = residue * (increment + 2) % modulus
    print(f"limit={limit} accepted={accepted} distinct_stock_primes={len(active)} "
          f"first_accepted_composite={first_composite} first_omitted_eligible_prime={first_failure} "
          f"original_recurrence_checked_through={audit}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    parser.add_argument("--audit", type=int, default=0, help="check the original recurrence up to this index")
    args = parser.parse_args()
    if args.limit < 4 or not 0 <= args.audit <= args.limit:
        parser.error("require limit >= 4 and 0 <= audit <= limit")
    scan(args.limit, args.audit)
