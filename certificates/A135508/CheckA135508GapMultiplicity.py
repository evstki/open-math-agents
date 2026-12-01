"""Verify the complete occurrence list of the lower factor of the gap-four example."""
from argparse import ArgumentParser
from json import loads
from math import gcd
from pathlib import Path

from flint import fmpz
from CheckA135508LabelSupport import required_exponent
from CheckA135508LongRuns import stock_mask


def lower_factor(directory):
    rows = loads((directory / "A135508SimultaneousGaps.json").read_text())
    row, = [item for item in rows if item.get("gap") == 4]
    r = int(row["r"])
    assert int(row["s"]) == r + 4 and fmpz(r).is_prime()
    return r


def verify_initial_list(r):
    count = 1032
    mask = stock_mask(count, 587, 200000)
    for t, factor, anchor in ((1027, 1726939, 1726937),
                              (1029, 71355147388423, 4352663990693801)):
        assert (t*r-2) % factor == 0 and factor > 2*count and fmpz(factor).is_prime()
        assert anchor > 5 and anchor % 3 == 2 and fmpz(anchor).is_prime()
        assert (anchor+2) % factor == 0 and anchor+4 <= r
        mask *= factor
    assert all(gcd(t*r-2, mask) > 1 for t in range(1, count+1))
    first = (count+1)*r-2
    assert first % 3 == 2 and fmpz(first).is_prime() and 2*first < r*r
    return first


def verify_higher_powers(r, first, path, python_pow):
    threshold = required_exponent(r)
    e = r.bit_length() + 32
    power = 2**e
    a = (-3 * pow(power,-1,r)) % r
    while a % 2 == 0 or a*power % 3 != 1:
        a += r
    previous = -1
    copies = 2
    for line in path.read_text().splitlines():
        index, base = map(int, line.split())
        assert previous < index and base >= 2
        coefficient = a + 6*r*index
        candidate = coefficient*power + 1
        assert coefficient % 2 and 0 < coefficient < power
        assert 2*first < r*r < candidate and 2*candidate < r**3
        assert candidate % 3 == 2 and (candidate+2) % r == 0
        # The multiplicative order at every prime divisor has full 2-part 2^e.
        modulus = candidate if python_pow else fmpz(candidate)
        witness = base if python_pow else fmpz(base)
        assert pow(witness,(candidate-1)//2,modulus) == candidate-1
        previous = index
        copies += 2
    assert copies >= threshold
    return threshold, copies


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O to retain the arithmetic checks")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--python-pow", action="store_true", help="use Python integers for all Proth powers")
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    r = lower_factor(directory)
    first = verify_initial_list(r)
    threshold, copies = verify_higher_powers(r, first, directory / "A135508GapProth.tsv", args.python_pow)
    print(f"label={r}\ncount=1032\nlast_index={1032*r}\n"
          f"required_exponent={threshold} certified_copies_before_cube={copies}")
