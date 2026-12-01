"""Verify explicit long initial runs of A135508. Uses only the Python standard library."""

from math import isqrt


def prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def verify(length, largest_blocker, exponent, k, base):
    q = (k << exponent) + 1
    assert 0 < k < 2**exponent and k % 2 == 1
    assert pow(base, (q - 1) // 2, q) == q - 1

    # For even t, the power of 2 in the stock blocks tq-2. Mark the other t
    # by proving tq = 2 modulo an odd prime whose stocked power exceeds 2K.
    covered = bytearray(length + 1)
    covered[::2] = bytes([1]) * (length // 2 + 1)
    stock_time = 1
    witness_count = 0
    for ell in range(2, length + 1):
        if not prime(ell):
            continue
        required = 1
        while required * ell <= length:
            required *= ell
        if ell <= largest_blocker:
            while required <= 2 * length:
                required *= ell
            if ell != 2:
                start = 2 * pow(q % ell, -1, ell) % ell
                covered[start::ell] = bytes([1]) * ((length - start) // ell + 1)

        if ell == 2:
            # 2^h divides x at index 2^h, by induction on h.
            stock_time = max(stock_time, required)
            continue
        if ell == 3:
            r, step = 7, 15
        else:
            r = (1 if ell % 3 == 1 else 5) * ell - 2
            step = 6 * ell
        obtained = 1
        while obtained < required:
            if r > 5 and prime(r):
                assert (r + 2) % ell == 0
                multiplier = r + 2
                while multiplier % ell == 0:
                    obtained *= ell
                    multiplier //= ell
                stock_time = max(stock_time, r)
                witness_count += 1
            r += step
    assert all(covered) and stock_time + 4 <= q
    return q.bit_length(), stock_time, witness_count


def stock_mask(length, largest_blocker, endpoint):
    """Replay the original recurrence, storing the prime exponents of its product."""
    from array import array
    from math import prod

    limit = endpoint + 2
    divisor = array("I", range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if divisor[p] == p:
            for j in range(p * p, limit + 1, p):
                if divisor[j] == j:
                    divisor[j] = p

    def factors(value):
        while value > 1:
            p = divisor[value]
            e = 0
            while value % p == 0:
                value //= p
                e += 1
            yield p, e

    stock = {}
    for n in range(2, endpoint + 1):
        increment = 1
        for p, power in factors(n):
            deficit = power - stock.get(p, 0)
            if deficit > 0:
                increment *= p**deficit
        for p, power in factors(2 + increment):
            stock[p] = stock.get(p, 0) + power

    for k in range(1, length + 1):
        assert all(stock.get(p, 0) >= e for p, e in factors(k))
    # Cap exponents to avoid forming the enormous powers of 2 or 3 in the stock.
    mask = prod(p for p, e in stock.items() if p <= largest_blocker and
                p**min(e, (2 * length).bit_length()) > 2 * length)
    return mask


def audit_stock(length, largest_blocker, q, endpoint):
    from math import gcd

    mask = stock_mask(length, largest_blocker, endpoint)
    residue = q % mask
    assert all(gcd(t * residue - 2, mask) > 1 for t in range(1, length + 1))


EXAMPLES = (
    (4096, 1151, 1625, int(
        "26907352779122609869492512641757346825329283761712342231714687374352322030797232687221551"
        "70978288522116864592099136768814810514297266072161465719058267146897680260270193480482969"
        "86595415556864588992685840109578819043162335960902079101337129890115353727779591831681137"
        "85453530839755580852114066000187041834314072724948848650344405725554362123486859068928612"
        "50882580419242279255844600269169760829502800754555651086656065957752224109351631264657447"
        "163523973832956009594873159280773794953"
    ), 3),
    (16384, 3793, 5393, int(
        "40347917487788178361118578084920319558777900179838104875503256770044408430297250375215538"
        "79954963517145190293814169339518826304029369379588498661507204059697140169801057347314578"
        "70663522245453478827863719671063699265951346268235756740769977288716971048408760142170444"
        "74838521394741953026208064577245748308468560782034072877108151343949453921165800479849325"
        "53971000473154149171373846018995979463426458172593675390447768477188459768176607408897634"
        "03120882899009447518737499578504482297809683666999751527411994335745045133061501232152597"
        "63095960836391148588438339167526620191072325817032088518983235219827261988183921286232547"
        "94181108297575500504219594183140814519218587277870108767366008285151699267170883838287909"
        "46283948365638451249693299621228565018430712940602129942416888291145424650617237844351204"
        "74947066505423837197439913433324368889580353929813744382120393703317627711765123943156470"
        "78077936766259781661384727737703888078901919190963593104818397148394033509825315031354519"
        "69401115590779249633423708140022659521585581152380856847541159240465817754490446481668090"
        "57318996362476457375720164998223576716401500218939625699622124751778528985140134039085974"
        "34255375936675341151567335194125926881190213721207911472344654983218516864162797946900091"
        "60828213831851557769188280395514042754578414312980881501904506471678223187750486266780741"
        "05141177505364329234446938038784082729824104151745543457147234606299286636270010065850434"
        "64758968960916101337169596804085756407739346041312068347374057836891690233742930053829852"
        "18979447868938991041868750220350576392744590358568631739290515243162926286040962059846359"
        "26257303305049469"
    ), 3),
)


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--show-prime", action="store_true", help="also print each prime in decimal")
    parser.add_argument("--audit-stock", action="store_true", help="independently replay the finite stock")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("run without -O so the certificate checks are enabled")
    for record in EXAMPLES:
        bits, time, witnesses = verify(*record)
        length, _, exponent, k, _ = record
        q = (k << exponent) + 1
        print(f"{length} initial occurrences; {bits} bits; {len(str(q))} digits; "
              f"stock ready by {time}; {witnesses} companion witnesses")
        if args.audit_stock:
            audit_stock(length, record[1], q, time)
            print(f"Literal recurrence and gcd cover confirmed through {time}.")
        if args.show_prime:
            print(q)
