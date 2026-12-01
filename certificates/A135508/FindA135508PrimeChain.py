"""Find an unconditional one-edge McEachen certificate. Requires python-flint."""
from argparse import ArgumentParser
from math import gcd

from flint import fmpz


def source(target, factor):
    if target < 11 or not fmpz(target).is_prime():
        raise ValueError("the target must be a prime at least 11")
    predecessor = target - 2
    if not (2 <= factor < predecessor and predecessor % factor == 0
            and fmpz(factor).is_prime()):
        raise ValueError("supply a proper prime factor of the target minus two")
    if factor == 3:
        candidates = (7,)
    elif factor == 5:
        candidates = (3,)
    else:
        first = (1 if factor % 3 == 1 else 5) * factor - 2
        candidates = range(first, target - 3, 6 * factor)
    for q in candidates:
        if q + 4 > target or q == 5 or not fmpz(q).is_prime():
            continue
        if not (q in (3, 7) or q % 3 == 2) or gcd(q+2, predecessor) <= 1:
            raise ArithmeticError("invalid anchor or invalid edge")
        return q
    return None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("target", type=int)
    parser.add_argument("factor", type=int, help="a known proper prime divisor of target minus two")
    args = parser.parse_args()
    q = source(args.target, args.factor)
    if q is None:
        print("No anchor found for this factor in the tested progression.")
    else:
        print(f"anchor={q} target={args.target} shared_divisor={gcd(q+2,args.target-2)}")
