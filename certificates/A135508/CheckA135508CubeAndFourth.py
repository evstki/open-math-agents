"""Evaluate the ordinary-prime tests assuming a good prefix. Requires python-flint."""

from argparse import ArgumentParser
from functools import lru_cache

from flint import fmpz


def prime(n):
    return bool(fmpz(n).is_prime())


def ordinary(r):
    return prime(r) and not prime(r - 2)


def suppliers(p, end):
    """Primes r < end whose multiplier r+2 is divisible by p."""
    for r in range(p - 2, end, 2 * p):
        if prime(r):
            yield r


def unique_witness(q, end):
    """Find the unique ordinary supplier required by E, with early exits."""
    witness = None
    for r in suppliers(q, end):
        if prime(r - 2):
            continue
        if witness is not None or r >= q*q or (r + 2) % (q*q) == 0:
            return None
        if not ordinary(3*r - 2):
            return None
        witness = r
    return witness


@lru_cache(maxsize=256)
def cube_emission(q, h=1):
    if not 1 <= h <= 4:
        raise ValueError("the cube test supports cofactors 1 through 4")
    if unique_witness(q, h*q**3) is None:
        return False
    return not prime(q - 2) or unique_witness(q - 2, (q - 2)**3) is None


def first_four(r, limit):
    """Return up to four emission indices within a good prefix ending below r^4."""
    if limit >= r**4:
        raise ValueError("the endpoint must be strictly below r^4")
    if prime(r - 2):
        initial, cubic_slots = [], 4
    elif ordinary(3*r - 2):
        initial, cubic_slots = [r, 2*r], 2
    else:
        initial, cubic_slots = [r, 2*r, 3*r, 4*r], 0
    events = [i for i in initial if i <= limit]
    for h in range(1, cubic_slots + 1):
        index = h*r**3
        if index > limit or not cube_emission(r, h):
            break
        events.append(index)
    return events


def four_copies_before_fourth(s):
    """For a lower twin s, test whether at least four copies arrive before s^4."""
    total = 0
    for r in suppliers(s, s**4):
        if r <= s:
            raise ValueError("this stock test requires composite s-2")
        value, weight = r + 2, 0
        while value % s == 0:
            value //= s
            weight += 1
        total += weight * len(first_four(r, s**4 - 1))
        if total >= 4:
            return True
    return False


def fourth_failure(p):
    """Whether p^4 is the first composite index, provided every earlier index is good."""
    end = p**4
    s = unique_witness(p, end)
    if s is None:
        return False
    if s**3 < end and cube_emission(s):
        return False
    if s < p and not four_copies_before_fourth(s):
        return False
    for r in suppliers(p, end):
        if r**3 >= end:
            break
        if r > p and prime(r - 2) and cube_emission(r):
            return False
    return True


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("prime", type=int)
    args = parser.parse_args()
    p = args.prime
    if p < 11 or not prime(p):
        parser.error("the base must be a prime at least 11")
    print(f"Cube increment assuming a good prefix: {p if cube_emission(p) else 1}")
    print(f"Fourth power can be the first failure: {fourth_failure(p)}")
