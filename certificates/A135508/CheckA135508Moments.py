"""Compute the first two power sums exactly by prime columns. Uses standard Python."""
from argparse import ArgumentParser
from math import isqrt


def sums(limit):
    if not 2 <= limit <= 10**20:
        raise ValueError("the certified prefix begins at 2 and ends at 10^20")
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((limit - p*p) // p + 1)

    # Start with c_n = 1 for 2 <= n <= limit.
    total = squares = limit - 1
    residues = [(limit - r) // 4 - (1 - r) // 4 for r in range(4)]

    def add_column(p, length):
        nonlocal total, squares
        total += (p - 1) * length
        squares += (p*p - 1) * length
        for k in range(1, 5):
            residues[k*p % 4] += (p - 1) * ((length + 4 - k) // 4)

    index = 2
    while index <= limit:
        total += 1
        squares += 3
        residues[index % 4] += 1
        index *= 4
    if limit >= 3:
        add_column(3, 1)
    for p in range(7, limit + 1, 2):
        if not prime[p]:
            continue
        length = min(p - 1, limit // p)
        for t in range(1, length + 1, 2):
            supplier = t*p - 2
            if prime[supplier] and not prime[supplier-2]:
                length = t - 1
                break
        add_column(p, length)
    return total, squares, *residues


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("limits", nargs="+", type=int)
    for limit in parser.parse_args().limits:
        print(limit, *sums(limit))
