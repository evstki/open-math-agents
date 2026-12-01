"""Finite cube and higher deadlines for the Dirichlet-GRH argument. Standard Python."""

from math import isqrt


def prime(n):
    return n >= 2 and (n == 2 or (n % 2 == 1 and
                        all(n % d for d in range(3, isqrt(n) + 1, 2))))


def first_companions(p, count):
    if p == 3:
        r, step = 7, 15
    else:
        r, step = (1 if p % 3 == 1 else 5) * p - 2, 6 * p
    result = []
    while len(result) < count:
        if r > 5 and prime(r):
            result.append(r)
        r += step
    return result


def verify():
    checked = 0
    witnesses = 0
    largest = 0
    for p in range(3, 4096, 2):
        if not prime(p):
            continue
        last_power = 12 if p == 3 else 7
        suppliers = first_companions(p, (last_power + 1) // 2)
        arrivals = []
        for r in suppliers:
            assert r % 15 == 7 if p == 3 else r % 3 == 2
            multiplier = r + 2
            assert multiplier % p == 0
            while multiplier % p == 0:
                arrivals.extend((r, 2 * r))
                multiplier //= p
        for k in range(2 if p == 3 else 3, last_power + 1):
            if sum(i < p**k for i in arrivals) < k:
                raise ArithmeticError(f"insufficient stock for {p}^{k}")
            checked += 1
        witnesses += len(suppliers)
        largest = max(largest, suppliers[-1])
    return checked, witnesses, largest


if __name__ == "__main__":
    checks, count, largest = verify()
    print(f"{checks} deadlines, {count} prime witnesses, largest witness {largest}")
