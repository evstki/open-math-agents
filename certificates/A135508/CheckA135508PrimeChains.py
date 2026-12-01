"""Verify the balanced-semiprime McEachen certificates using the Python standard library."""
from argparse import ArgumentParser
from json import loads
from math import gcd, isqrt, prod
from pathlib import Path


def lucas_v(parameter, exponent, modulus):
    """Return V_exponent for the Lucas recurrence V_0=2, V_1=P, Q=1."""
    current, following = 2, parameter
    for bit in bin(exponent)[2:]:
        middle = (current * following - parameter) % modulus
        if bit == "0":
            current, following = (current * current - 2) % modulus, middle
        else:
            current, following = middle, (following * following - 2) % modulus
    return current


def require(condition, label):
    if not condition:
        raise ValueError(f"failed check: {label}")


def small_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def pocklington(n, known, bases):
    require(len(known) == len(bases), "one witness for each prime")
    require(all(small_prime(p) and e >= 1 for p, e in known), "prime factors")
    require(len({p for p, _ in known}) == len(known), "distinct factors")
    factor = prod(p**e for p, e in known)
    require((n - 1) % factor == 0 and factor**2 > n, "known part of n-1")
    for (p, _), base in zip(known, bases):
        require(pow(base, n-1, n) == 1, "Fermat congruence")
        require(gcd(pow(base, (n-1)//p, n) - 1, n) == 1, "Pocklington gcd")


def verify(row):
    h, u, a = (row[k] for k in ("h", "u", "a"))
    require(h >= 3 and 0 < u < h and a > 0 and a % 2, "construction parameters")
    r = (a << h) - 1
    s = ((a + 2**u) << h) + 1
    p = r*s + 2
    require((2**h-1)**2 > r, "Lucas divisor bound")
    require(lucas_v(row["lucas_parameter"], (r+1)//4, r) == 0, "Lucas congruence")
    pocklington(s, [(2,h)], [row["s_base"]])
    pocklington(p, [(2,h+u)], [row["p_base"]])
    ell, d = row["ell"], row["d"]
    q = ((d << h) - 3)*r - 2
    pocklington(q, [(2,h),(ell,1)], row["q_bases"])

    require(r < s < 4*r and p == r*s+2, "balanced factorization")
    v = row["r_minus_two_divisor"]
    require(1 < v < r-2 and (r-2) % v == 0, "composite r-2")
    require(s > 5 and (s-2) % 3 == 0, "composite s-2")
    require(all(gcd(r*s, k+2) == 1 for k in (r,s,r*r)), "local coprimality tests")
    require(q > 5 and q % 3 == 2, "fresh source prime")
    require(q+4 <= p and gcd(q+2,p-2) > 1, "certificate edge")
    return p, r, s, q


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("certificates", nargs="?", type=Path,
                        default=Path(__file__).with_name("A135508PrimeChains.json"))
    for data in loads(parser.parse_args().certificates.read_text()):
        p, r, s, q = verify(data)
        print(f"verified {len(str(p))}-digit prime p, c_p=p; "
              f"factor digits={len(str(r))},{len(str(s))}; source digits={len(str(q))}")
