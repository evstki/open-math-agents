"""Finite companion-prime checks for the McEachen and upper-twin statements."""
from math import gcd, isqrt

PREDECESSOR_LIMIT = 10_000_000
SINGLE_CLASS_LIMIT = 33_333
TWIN_LIMIT = 100_000
OCCURRENCE_LIMIT = 1_000_000_000


def primes_through(limit):
    prime = bytearray(b'\x01')*(limit+1)
    prime[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit)+1):
        if prime[p]:
            prime[p*p::p] = bytes((limit-p*p)//p+1)
    return prime


small = primes_through(PREDECESSOR_LIMIT)
divisors = [p for p in range(2, len(small)) if small[p]]


def prime(n):
    if n < len(small):
        return bool(small[n])
    assert n < PREDECESSOR_LIMIT**2
    for p in divisors:
        if p*p > n:
            return True
        if n % p == 0:
            return False
    raise AssertionError(n)


def companions(p):
    # For p > 3 choose odd t with t*p = 1 (mod 3).
    t = 1 if p % 3 == 1 else 5
    while True:
        r = t*p-2
        if r != 5 and prime(r):
            yield r
        t += 6


def occurrence_count(p):
    """Count appearances through 10^25, and at all indices if p <= TWIN_LIMIT."""
    if not (5 <= p <= OCCURRENCE_LIMIT and prime(p)):
        raise ValueError('expected a prime from 5 through one billion')
    for t in range(1, p+2, 2):
        r = t*p-2
        if prime(r) and not prime(r-2):
            assert r < p*p
            return t-1
    raise AssertionError(p)


def check_companion_supply(p):
    # Above this threshold the residue-class estimates supply every deadline.
    wheel = 3*5*7*11
    bits = max(40, (p-1+31)//32, 10*(wheel*p-1).bit_length())
    threshold = 1 << bits
    exponent, power = 0, 1
    while power*p <= threshold:
        exponent += 1
        power *= p

    # Every witness r supplies two factors by 2r. The ordinary finite checks
    # cover earlier powers through 10^14. One stock count covers the gap.
    stream = companions(p)
    for _ in range((exponent+1)//2):
        last = next(stream)
    assert 2*last < PREDECESSOR_LIMIT**2, (p, last)
    return last


def check():
    # For 3 use x(4)=60, x(7)/x(6)=9, and the primes 7 modulo 15 above 7.
    threes = [4, 7, 7] + [r for r in range(22, 1000, 15) if prime(r)]
    exponent = 2
    while 3**exponent <= (1 << 34):
        assert sum(r < 3**exponent for r in threes) >= exponent
        exponent += 1
    x = 1
    for n in range(2, 54):
        x *= 2 + n//gcd(n, x)
    assert x % 1155 == 0
    count = 0
    twin_count = 0
    largest_witness = 0
    largest_twin_witness = 0
    largest_supply_witness = 0
    for p in divisors:
        if p <= 3:
            continue
        stream = companions(p)
        first = next(stream)
        if p == 5:
            # 5 divides x(3) = 20.
            entry = 3
        else:
            entry = first
        assert entry < p*p, (p, entry)
        count += 1
        largest_witness = max(largest_witness, entry)
        # At time p^k we verify k copies for all k >= 2. At k=1 a
        # permanent upper-twin exclusion additionally uses the initial hit.
        infinite = p <= TWIN_LIMIT
        twin = infinite and p != 7 and bool(small[p-2])
        phi = 2*(p-1)
        threshold = PREDECESSOR_LIMIT**2
        if p <= SINGLE_CLASS_LIMIT:
            threshold = max(threshold, 1 << max(34, (phi+39)//40))
        if twin and p != 5:
            assert first == p-2
        # A fresh companion r repeats at index 2r. Each hit supplies the
        # full exponent of p in r+2. Odd and even witness indices are disjoint.
        witnesses = []
        power, required = p*p, 2
        while power <= threshold:
            stock = int(p == 5) + sum(mult*((r < power)+(2*r < power))
                                      for r,mult in witnesses)
            while stock < required:
                r = first if not witnesses else next(stream)
                assert r < power, (p,required,r)
                mult, cofactor = 0,r+2
                while cofactor % p == 0:
                    mult += 1
                    cofactor //= p
                assert mult >= 1
                witnesses.append((r,mult))
                stock += mult*(1+(2*r < power))
                if twin:
                    largest_twin_witness = max(largest_twin_witness,r)
            power *= p
            required += 1
        if SINGLE_CLASS_LIMIT < p <= TWIN_LIMIT:
            largest_supply_witness = max(largest_supply_witness, check_companion_supply(p))
        twin_count += twin
    counts = [(occurrence_count(p),p) for p in divisors if 5 <= p <= TWIN_LIMIT]
    assert len(counts) == 9590 and twin_count == 1223
    assert sum(k == 0 for k,_ in counts) == twin_count
    assert max(counts) == (104, 61729)
    print(len(counts), "permanent labels; maximum multiplicity and label", max(counts))
    print("Largest companion used for the extended range:", largest_supply_witness)
    print(f'{count} primes from 5 through {PREDECESSOR_LIMIT}; largest first witness {largest_witness}.')
    print(f'{twin_count} eligible upper twin primes through {TWIN_LIMIT}; largest ordinary twin deadline witness {largest_twin_witness}.')


if __name__ == '__main__':
    check()
