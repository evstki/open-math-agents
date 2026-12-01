"""Verify simultaneous supplier gaps for balanced semiprime predecessors. Requires python-flint."""
from argparse import ArgumentParser
from functools import cache
from json import loads
from math import gcd, prod
from pathlib import Path

from flint import fmpz
from CheckA135508LongRuns import audit_stock, prime


@cache
def proved_prime(value):
    return bool(fmpz(value).is_prime())


def check(row):
    if not __debug__:
        raise RuntimeError("run without -O so the imported recurrence audit uses its assertions")
    r, s = int(row["r"]), int(row["s"])
    target = r*s + 2
    length, cutoff, endpoint = row["K"], row["largest_blocker"], row["stock_endpoint"]
    primorial = prod(ell for ell in range(2, cutoff+1) if prime(ell))
    assert 5 < r < s and 100*s < 103*r and endpoint + 4 < r
    if "gap" in row:
        assert s-r == row["gap"]
    assert all(proved_prime(value) for value in (r,s,target))
    assert gcd(r*s, (r+2)*(s+2)*(r*r+2)) == 1

    first = []
    for name, value in (("r",r),("s",s)):
        assert all(gcd(t*value-2, primorial)>1 for t in range(1,length+1))
        audit_stock(length,cutoff,value,endpoint)
        rank = row["first_" + name]
        assert rank > length and rank % 2 and proved_prime(rank*value-2)
        # A nontrivial gcd or a failed Fermat congruence proves compositeness.
        # For even t parity suffices. For t<=length the cover already proves it.
        for t in range(length+1+(length%2),rank,2):
            candidate = t*value-2
            if gcd(candidate,primorial)==1:
                assert any(pow(base,candidate-1,candidate)!=1 for base in (2,3,5,7,11,13))
        first.append(rank)

    source_base = {"r": r, "s": s}[row["source_base"]]
    source = row["t"]*source_base - 2
    assert proved_prime(source) and source%3 == 2 and source+4 <= target
    assert gcd(source+2,target-2)>1
    print(f"{len(str(target))}-digit prime target, first prime multipliers={first}, "
          f"initial repetitions per factor>={length}, source multiplier={row['t']}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--length", type=int, help="verify the example with this many initial repetitions")
    parser.add_argument("--gap", type=int, help="select an example with this exact difference s-r")
    args = parser.parse_args()
    rows = loads(Path(__file__).with_name("A135508SimultaneousGaps.json").read_text())
    selected = [row for row in rows if (args.length is None or row["K"]==args.length)
                and (args.gap is None or int(row["s"])-int(row["r"])==args.gap)]
    if not selected:
        parser.error("unknown example")
    for row in selected:
        check(row)
