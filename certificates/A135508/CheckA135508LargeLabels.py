"""Verify two complete A135508 occurrence lists. --audit-primes checks Pocklington certificates."""
from argparse import ArgumentParser
from functools import lru_cache
from math import gcd, lcm, prod

from flint import fmpz

from CheckA135508LabelSupport import companions, required_exponent


EXAMPLES = (
    (2**127 - 1, 116, 5000),
    (170141183460469231731687303715885507303, 1340, 50000),
)


@lru_cache(maxsize=None)
def pocklington(n):
    if n == 2:
        return
    assert n > 2 and n % 2 == 1
    # Factoring and primality software may propose data. These arithmetic checks certify it.
    factors = [(int(q), e) for q, e in fmpz(n-1).factor()]
    assert all(2 <= q < n and e >= 1 for q, e in factors)
    assert prod(q**e for q, e in factors) == n-1
    for q, _ in factors:
        pocklington(q)
        for base in range(2, n):
            if pow(base, n-1, n) == 1 and gcd(pow(base, (n-1)//q, n)-1, n) == 1:
                break
        else:
            raise AssertionError(f"no Pocklington witness for {n} at factor {q}")


def flint_prime(n):
    assert fmpz(n).is_prime(), n


def stock_power(ell, power, before, check_prime):
    """Certify a power using distinct prime-index contributions strictly before the endpoint."""
    assert ell >= 5
    stock = 1
    previous = 0
    for r in companions(ell):
        check_prime(r)
        assert previous < r < before and r > 5 and r % 3 == 2 and (r+2) % ell == 0
        stock *= ell
        if stock >= power:
            return
        previous = r


def verify(p, count, small_end, check_prime):
    entry = (count+1)*p-2
    assert entry < p*p and small_end < p-3
    check_prime(p)
    check_prime(entry)
    small_stock = 1
    for i in range(2, small_end+1):
        small_stock *= 2 + i//gcd(i, small_stock)

    def block(value, bound):
        assert value > small_end+1
        # The gcd contains only primes dividing value. If value were the increment,
        # their full stocked powers would all have to fit in the index cofactor.
        if gcd(value**bound.bit_length(), small_stock) > bound:
            return
        if fmpz(value).is_prime():
            check_prime(value)
            check_prime(value-2)
            assert value-2 > 5 and value > bound
            return  # the lower twin supplies value at its own index
        ell = int(fmpz(value).factor()[0][0])
        check_prime(ell)
        assert ell < value and value % ell == 0
        power = ell
        while power <= bound:
            power *= ell
        stock_power(ell, power, value, check_prime)

    # A common divisor of entry-2 and x(entry-3) forces freshness at the prime entry.
    block(entry-2, 1)
    for t in range(1, count+1):
        value = t*p-2
        block(value, (entry-1)//value)

    common = lcm(*range(1, count+1))
    missing = common//gcd(common, small_stock)
    factors = [(int(q), e) for q, e in fmpz(missing).factor()]
    assert prod(q**e for q, e in factors) == missing
    for q, _ in factors:
        check_prime(q)
        power = q
        while common % (power*q) == 0:
            power *= q
        stock_power(q, power, p, check_prime)

    exponent = required_exponent(p)
    need = (exponent+1)//2
    stream = companions(p)
    previous = 0
    for _ in range(need):
        r = next(stream)
        check_prime(r)
        assert previous < r and r > 5 and r % 3 == 2 and (r+2) % p == 0 and 2*r < p*p
        previous = r
    print(f"p={p} count={count} last_index={count*p} entry={entry} "
          f"exponent={exponent} witnesses={need} last_witness={previous}", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--audit-primes", action="store_true")
    args = parser.parse_args()
    for example in EXAMPLES:
        verify(*example, pocklington if args.audit_primes else flint_prime)
    if args.audit_primes:
        print(f"Verified {pocklington.cache_info().currsize} distinct primality nodes.")
