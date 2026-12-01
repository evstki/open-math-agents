"""Evaluate the normalized A135508 increment c_n = a(n-1). Requires python-flint."""

from argparse import ArgumentParser

from flint import fmpz


def increment(n):
    if not 2 <= n <= 10**20:
        raise ValueError("the certified normalized index range is 2 through 10^20")
    if n & (n - 1) == 0:
        return 2 if (n.bit_length() - 1) % 2 else 1
    if n == 3:
        return 3
    p = max(int(factor) for factor, _ in fmpz(n).factor())
    if p < 7 or p * p <= n:
        return 1
    for t in range(1, n // p + 1, 2):
        s = t * p - 2
        if fmpz(s).is_prime() and not fmpz(s - 2).is_prime():
            return 1
    return p


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("index", type=int, nargs="+", help="normalized index n")
    for n in parser.parse_args().index:
        print(n, increment(n))
