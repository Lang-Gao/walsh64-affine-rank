"""Exact Walsh certificate checker and recursive reference examples (Python 3.10+)."""
import argparse
import json
from collections import Counter
from itertools import combinations
from pathlib import Path


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            bit = row.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = row
                break
            row ^= pivots[bit]
    return len(pivots)


def affine_rank(points):
    return rank(point ^ points[0] for point in points)


def walsh(values):
    result = list(values)
    step = 1
    while step < len(result):
        for start in range(0, len(result), 2 * step):
            for i in range(start, start + step):
                left, right = result[i], result[i + step]
                result[i], result[i + step] = left + right, left - right
        step *= 2
    return result


def seed(level=3):
    points, signs, dim = [0], [1], 0
    for _ in range(level):
        # x, y, u, t occupy consecutive low-to-high blocks. A selector
        # t gives the left branch for t=0, and (-1)^u times the right for t=1.
        u_bit, t_bit = 1 << (2 * dim), 1 << (2 * dim + 1)
        left = [(p, s) for p, s in zip(points, signs)]
        right = [((p << dim) | u_bit, s) for p, s in zip(points, signs)]
        pairs = left + [(p | t_bit, s) for p, s in left]
        pairs += right + [(p | t_bit, -s) for p, s in right]
        points, signs = map(list, zip(*sorted(pairs)))
        dim = 2 * dim + 2
    return {"dimension": dim, "points": points, "signs": signs}


def certify(data, expected_rank, weight=64, amplitude=8):
    dim, points, signs = (data[key] for key in ("dimension", "points", "signs"))
    if type(dim) is not int or not 0 <= dim <= 15:
        raise ValueError("This verifier accepts ambient dimensions 0 through 15")
    if not isinstance(points, list) or not isinstance(signs, list):
        raise ValueError("points and signs must be lists")
    if len(points) != weight or len(signs) != weight:
        raise ValueError("Incorrect number of points or signs")
    if any(type(p) is not int or not 0 <= p < 2**dim for p in points):
        raise ValueError("Point outside the ambient binary space")
    if len(set(points)) != weight:
        raise ValueError("Repeated point")
    if any(type(s) is not int or s not in (-1, 1) for s in signs):
        raise ValueError("Each sign must be -1 or +1")
    r = affine_rank(points)
    if r != expected_rank:
        raise ValueError(f"Expected affine rank {expected_rank}, found {r}")
    coefficients = [0] * (1 << dim)
    for p, s in zip(points, signs):
        coefficients[p] = s
    transformed = walsh(coefficients)
    if any(abs(x) != amplitude for x in transformed):
        raise ValueError("A Walsh sum has the wrong amplitude")
    # Independent quadratic check via cancellation in each XOR-difference bucket.
    correlation = Counter()
    for i, j in combinations(range(weight), 2):
        correlation[points[i] ^ points[j]] += signs[i] * signs[j]
    if any(correlation.values()):
        raise ValueError("A signed difference bucket does not cancel")
    return {"ambient": dim, "affine_rank": r, "weight": weight,
            "walsh_values": sorted(set(transformed)), "directions": len(correlation)}


def baseline():
    reference = seed()
    print("Reference examples")
    for level, dimension in enumerate([0, 2, 6, 14]):
        print(certify(seed(level), dimension, 4**level, 2**level))
    damaged = {**reference, "signs": list(reference["signs"])}
    damaged["signs"][0] *= -1
    repeated = {**reference, "points": list(reference["points"])}
    repeated["points"][0] = repeated["points"][1]
    padded = {**reference, "dimension": 15, "points": [p | (1 << 14) for p in reference["points"]]}
    for data, dimension in [(damaged, 14), (repeated, 14), (padded, 15)]:
        try:
            certify(data, dimension)
        except ValueError as exc:
            print("Rejected negative control:", exc)
        else:
            raise RuntimeError("Failed to reject a negative control")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?")
    args = parser.parse_args()
    if args.certificate:
        try:
            data = json.loads(args.certificate.read_text(encoding="utf-8"))
            print(certify(data, 15))
        except (ValueError, KeyError, TypeError, OSError) as exc:
            parser.exit(1, f"Invalid certificate: {exc}\n")
    else:
        baseline()
