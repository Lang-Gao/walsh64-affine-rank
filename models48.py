"""Six explicit odd-frequency candidates at length 48 and affine dimension 13.

The three eight-variable indicator polynomials come from Nezami and Haah,
Table II, rows 12--14. The completeness count is external (Wills et al.).
The remaining calculations below use only the Python standard library.
"""
from collections import Counter
from itertools import combinations


def rank(values):
    pivots = {}
    for x in values:
        while x:
            i = x.bit_length()-1
            if i in pivots:
                x ^= pivots[i]
            else:
                pivots[i] = x
                break
    return len(pivots)


def indicator_support(variables, terms):
    masks = [sum(1 << (int(c)-1) for c in term) for term in terms.split()]
    return [x for x in range(1 << variables)
            if sum((x & m)==m for m in masks)%2]


def join(first, second, first_dim):
    return [x<<1 for x in first] + [1 | (y<<(1+first_dim)) for y in second]


def quotient_three(relation):
    points = [x for x in range(16)] + [(1<<12)|(x<<4) for x in range(16)] + [
        (1<<13)|(x<<8) for x in range(16)]
    bit = relation.bit_length()-1
    mask = (1<<bit)-1
    reduced=[]
    for x in points:
        if x>>bit & 1:
            x ^= relation
        reduced.append((x & mask)|((x>>(bit+1))<<bit))
    return reduced


def models():
    full = list(range(16))
    a24 = indicator_support(6,"12 34")
    yield "24+24", join(a24,a24,6)
    forms32 = ["1234 123 1256 3456", "1234 2345 1567", "1235 3457 1246 126"]
    for index,terms in enumerate(forms32,12):
        yield f"16+32 (Table II, row {index})",join(full,indicator_support(8,terms),4)
    # Even direction in each block, or odd points in the first two and a
    # nonzero direction in the third (tag difference 00 xor 01 = 01).
    yield "three flats EEE",quotient_three(1|16|256)
    yield "three flats OOE",quotient_three((1<<12)|256)


def verify_indicator_degree(points, dimension):
    """Compare the actual indicator polynomial with RM(dimension-4, dimension)."""
    coefficients = bytearray(1 << dimension)
    for point in points:
        coefficients[point] = 1
    for axis in range(dimension):
        step = 1 << axis
        for start in range(0, len(coefficients), 2 * step):
            for mask in range(start, start + step):
                coefficients[mask + step] ^= coefficients[mask]
    assert all(mask.bit_count() <= dimension - 4 for mask, bit in enumerate(coefficients) if bit)


def audit():
    signatures = set()
    for name,P in models():
        assert len(set(P))==len(P)==48 and rank(x^P[0] for x in P)==13
        verify_indicator_degree(P, 13)
        for k in range(4):
            for group in combinations(range(13),k):
                mask = sum(1<<i for i in group)
                assert sum((x & mask)==mask for x in P)%2==0
        multiplicities=Counter(a^b for a,b in combinations(P,2))
        histogram=tuple(sorted(Counter(multiplicities.values()).items()))
        # A pointwise difference profile is a finer affine invariant.
        local = tuple(sorted(tuple(sorted(multiplicities[x^y] for y in P if y!=x)) for x in P))
        signature = (histogram,local)
        assert signature not in signatures
        signatures.add(signature)
        a = min(d for d,v in multiplicities.items() if v==1)
        assert sum((x^a) in P for x in P)==2
        print(name,dict(histogram),"unique-pair direction",a)
    assert len(signatures)==6


if __name__=="__main__":
    audit()
