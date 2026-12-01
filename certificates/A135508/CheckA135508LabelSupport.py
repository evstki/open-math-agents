"""Certify a finite search bound for any prime label p >= 5. Requires python-flint."""
from argparse import ArgumentParser
from math import gcd, isqrt

from flint import fmpz


def ceiling_quotient(n, d):
    return (n+d-1)//d


def required_exponent(p):
    """Integer upper bound for log_p(T) in the explicit progression estimate."""
    modulus = 3*p
    phi = 2*(p-1)
    log_bits = (modulus-1).bit_length()
    root = isqrt(modulus-1)+1
    bits = max(40, 4*log_bits, ceiling_quotient(phi, 50),
               ceiling_quotient(root*log_bits**3, 66))
    if modulus >= 100_000:
        # A lower bound sufficient for counting primes already holds at exp(40 log² q).
        bits = min(bits, 28*log_bits**2)
    return ceiling_quotient(bits, p.bit_length()-1)


def companions(p):
    """Distinct primes r = 2 mod 3 and r = -2 mod p, in increasing order."""
    multiplier = 1 if p % 3 == 1 else 5
    start, stride = multiplier*p-2, 6*p
    block_size = 32768
    filters = [(q, pow(stride, -1, q)) for q in range(5, 400)
               if q != p and fmpz(q).is_prime()]
    while True:
        candidates = bytearray(b'\x01')*block_size
        for q, inverse in filters:
            offset = (-start*inverse) % q
            if start+offset*stride == q:
                offset += q
            candidates[offset::q] = bytes(ceiling_quotient(block_size-offset, q))
        for index, keep in enumerate(candidates):
            if keep:
                r = start+index*stride
                if r > 5 and fmpz(r).is_prime():
                    yield r
        start += stride*block_size


def support_bound(p):
    """Return a certified last possible index for divisibility by p."""
    if p < 5 or not fmpz(p).is_prime():
        raise ValueError('the label must be a prime at least 5')
    exponent = required_exponent(p)
    witnesses = []
    stream = companions(p)
    for _ in range(ceiling_quotient(exponent, 2)):
        witnesses.append(next(stream))

    # For exact index valuation j, copies from the first ceil(j/2)
    # companions have arrived by the time shown. For odd j the last
    # companion only needs its first visit.
    last_possible, power = 0, p
    for j in range(1, exponent+1):
        if power > 2*witnesses[-1]:
            break
        if j % 2 == 0:
            stock_time = 2*witnesses[j//2-1]
        else:
            i = j//2
            stock_time = max(witnesses[i], 2*witnesses[i-1] if i else 0)
        last_possible = max(last_possible, stock_time//power*power)
        power *= p
    return exponent, len(witnesses), witnesses[-1], last_possible


def complete_list_in_verified_range(p, bound):
    """The finite prime-only result identifies the first entry at small indices."""
    if bound > 10**20 and p > 10**7:
        # Higher powers of larger bases are certified up to the limits below.
        if p > 10**10:
            return None
        first_unchecked_power = 5 if p <= 10**9 else 3
        if bound >= p**first_unchecked_power:
            return None
    bound = min(bound, p*p-1)
    counts = bound//p
    for t in range(1, counts+2, 2):
        r = t*p-2
        if r > bound:
            break
        if fmpz(r).is_prime() and not fmpz(r-2).is_prime():
            return t-1
    return counts


def direct_occurrences(p, bound):
    """Enumerate the guaranteed finite prefix exactly if a shortcut is unavailable."""
    product = 1
    for n in range(2, bound+1):
        increment = n//gcd(product, n)
        if increment == p:
            yield n
        product *= increment+2


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('p', nargs='+', type=int)
    parser.add_argument('--enumerate', action='store_true',
                        help='iterate the full recurrence if the finite-range shortcut is unavailable')
    args = parser.parse_args()
    for p in args.p:
        exponent, count, last, bound = support_bound(p)
        print(f'p={p} exponent={exponent} companions={count} last_companion={last} '
              f'last_possible_divisibility={bound}')
        total = complete_list_in_verified_range(p, bound)
        if total is not None:
            print(f'  Complete list: {total} occurrences at the first {total} positive multiples of {p}.')
        elif args.enumerate:
            for index in direct_occurrences(p, bound):
                print(f'  c({index}) = {p}')
